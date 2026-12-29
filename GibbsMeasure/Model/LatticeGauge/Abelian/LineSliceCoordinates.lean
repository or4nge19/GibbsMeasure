/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSlice

/-!
# Slice coordinates of one straight-line block step

On the torus `(ℤ/L N)^ι` blocked to `(ℤ/N)^ι` with blocks of odd side `L`, with the straight-line
average `Q = torusLineAverage L N` and the averaged axial gauge `τ = torusAxialAverage L N`, the
slice `{Z | Q Z = 0, τ Z = 0}` is parametrised by `W = {w | Π_c w = 0, τ w = 0}`, the fields
vanishing on the central links `b_c = centralLink L N c`. Everything is in matrix form, without a
basis of `W`; all constants depend on `d = #ι` and `L` only, not on `N`.

* **`τ` sees no central link** (`torusAxialAverage_single_centralLink`): every link of an axial
  path from a block centre is `⟨c(z) + m, μ⟩` with `m` in the box and `m_μ + 1 ≤ ⌊L/2⌋`
  (`exists_mem_blockOffsets_of_mem_pathLinks_axialWord`), while `b_c` has `m_μ = ⌊L/2⌋`.
  Axial and straight paths traverse distinct links (`nodup_pathLinks_axialWord`,
  `nodup_pathLinks_replicate`), so their coefficients are at most `1`
  (`abs_pathSum_single_le_one_of_nodup`).
* `centralLinks`, `centralProjection` (`Π_c`), and the lift `centralLift` (`δ_c ↦ δ_{b_c}`):
  `L_c L_cᵀ = Π_c`, `L_cᵀ L_c = 1`, `Q L_c = L^{1-d}`
  (`toMatrix'_torusLineAverage_mul_centralLift`).
* **The reduced axial matrix** `axialMatrix` (rows: the sites off the block centres):
  `τ Z = 0 ↔ axialMatrix Z = 0` (`torusAxialAverage_eq_zero_iff`),
  `(axialMatrix ∇ f)(x) = f x - f (c(z))` (`axialMatrix_mulVec_gradient`), entries at most `1`,
  range `d L`, `axialMatrix Π_c = 0`. Its Gram matrix `axialGram` is coercive,
  `‖v‖² ≤ 4 d ⟨v, τ τᵀ v⟩` (`dotProduct_le_mul_dotProduct_axialGram_mulVec`), positive definite,
  and its inverse decays exponentially uniformly in `N` (`exists_abs_inv_axialGram_apply_le`,
  Combes–Thomas).
* **The slice coordinate** `sliceCoordinate`
  `C = (1 - Π_c) - L^{d-1} L_c Q (1 - Π_c) = 1 - L^{d-1} L_c Q` (`sliceCoordinate_eq`):
  `Q C = 0`, `τ C = τ`, `C Π_c = 0`, `C w = w` off the central links, `C Z = Z` on `ker Q`;
  for `Π_c w = 0`, `‖w‖² ≤ ‖C w‖² ≤ (1 + L^d) ‖w‖²`; `C` is local
  (`isExpLocal_sliceCoordinate`). It maps `W` onto the slice
  (`sliceCoordinate_mulVec_mem_slice`, `sliceCoordinate_one_sub_centralProjection_mulVec`).
* **The orthogonal projection onto `W`** `sliceProjection` `P = (1 - Π_c) - τᵀ (τ τᵀ)⁻¹ τ`:
  `Pᵀ = P`, `P² = P`, `Π_c P = 0`, `τ P = 0`, `P w = w ↔ Π_c w = 0 ∧ τ w = 0`, and `P` is
  exponentially local uniformly in `N` (`exists_isExpLocal_sliceProjection`).

## References

* MBM1 (QED3, Maxwell block analysis), the slice coordinates `V_k`, `C : V_k → slice`.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The links of axial paths -/

section AxialPaths

variable {M : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- The links of a path point in the directions of its steps. -/
theorem dir_mem_of_mem_pathLinks {X : Type*} [AddGroup X] {e : ι → X} {x : X}
    {w : List (ι × Bool)} {l : LatticeLink X ι} (hl : l ∈ pathLinks e x w) :
    l.dir ∈ w.map Prod.fst := by
  induction w generalizing x with
  | nil => simp at hl
  | cons s w ih =>
    rw [pathLinks_cons, List.mem_cons] at hl
    rw [List.map_cons]
    rcases hl with rfl | hl
    · have : (stepLink e x s).dir = s.1 := by unfold stepLink; split_ifs <;> rfl
      rw [this]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hl)

omit [Fintype ι] [LinearOrder ι] in
theorem fst_mem_of_mem_axialWord {o : List ι} {n : ι → ℤ} {s : ι × Bool}
    (hs : s ∈ axialWord o n) : s.1 ∈ o := by
  simp only [axialWord, List.mem_flatMap, List.mem_replicate] at hs
  obtain ⟨μ, hμ, -, rfl⟩ := hs
  exact hμ

omit [Fintype ι] [LinearOrder ι] in
theorem nsmul_single_one_ne_zero [DecidableEq ι] {j : ℕ} (hj0 : 0 < j) (hj : j < M) (μ : ι) :
    j • (Pi.single μ 1 : ι → ZMod M) ≠ 0 := by
  intro h
  have := congr_fun h μ
  simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply] at this
  rw [ZMod.natCast_eq_zero_iff] at this
  exact Nat.not_dvd_of_pos_of_lt hj0 hj this

omit [Fintype ι] [LinearOrder ι] in
/-- A straight path of at most `M` steps on `(ℤ/M)^ι` traverses distinct links. -/
theorem nodup_pathLinks_replicate [DecidableEq ι] (x : ι → ZMod M) (μ : ι) (b : Bool) {k : ℕ}
    (hk : k ≤ M) : (pathLinks (Pi.single · 1) x (List.replicate k (μ, b))).Nodup := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, pathLinks_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih _ (by omega)⟩
    cases b with
    | false =>
      rw [mem_pathLinks_replicate_false] at hmem
      obtain ⟨i, hi, he⟩ := hmem
      have hs := congrArg LatticeLink.site he
      simp only [stepLink, stepTarget, Bool.false_eq_true, ↓reduceIte] at hs
      have h0 : (i + 1) • (Pi.single μ 1 : ι → ZMod M) = 0 := sub_eq_self.1 hs.symm
      exact nsmul_single_one_ne_zero (by omega) (by omega) μ h0
    | true =>
      rw [mem_pathLinks_replicate_true] at hmem
      obtain ⟨i, hi, he⟩ := hmem
      have hs := congrArg LatticeLink.site he
      simp only [stepLink, stepTarget, ↓reduceIte] at hs
      have h0 : (i + 1) • (Pi.single μ 1 : ι → ZMod M) = 0 := by
        rw [succ_nsmul']
        have := congrArg (· - x) hs
        simpa [add_assoc] using this.symm
      exact nsmul_single_one_ne_zero (by omega) (by omega) μ h0

omit [Fintype ι] [LinearOrder ι] in
/-- An axial path with offsets of at most `M` steps on `(ℤ/M)^ι` traverses distinct links. -/
theorem nodup_pathLinks_axialWord [DecidableEq ι] {o : List ι} (ho : o.Nodup) {n : ι → ℤ}
    (hn : ∀ μ, (n μ).natAbs ≤ M) (x : ι → ZMod M) :
    (pathLinks (Pi.single · 1) x (axialWord o n)).Nodup := by
  induction o generalizing x with
  | nil => simp [axialWord]
  | cons μ o ih =>
    rw [axialWord, List.flatMap_cons, ← axialWord, pathLinks_append, List.nodup_append]
    refine ⟨nodup_pathLinks_replicate _ _ _ (hn μ), ih ho.of_cons _, fun a ha b hb hab ↦ ?_⟩
    have h1 := dir_mem_of_mem_pathLinks ha
    have h2 := dir_mem_of_mem_pathLinks hb
    rw [List.map_replicate, List.mem_replicate] at h1
    obtain ⟨s, hs, hsb⟩ := List.mem_map.1 h2
    have := fst_mem_of_mem_axialWord hs
    rw [hsb, ← hab, h1.2] at this
    exact (List.nodup_cons.1 ho).1 this

omit [LinearOrder ι] in
/-- **A path traversing distinct links sees a link at most once**: `|∑_w δ_ℓ| ≤ 1`. -/
theorem abs_pathSum_single_le_one_of_nodup [DecidableEq ι] (ℓ : LatticeLink (ι → ZMod M) ι)
    (x : ι → ZMod M) {w : List (ι × Bool)} (hw : (pathLinks (Pi.single · 1) x w).Nodup) :
    |pathSum (Pi.single · 1) (Pi.single ℓ (1 : ℝ)) x w| ≤ 1 := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathLinks_cons, List.nodup_cons] at hw
    rw [pathSum_cons]
    by_cases hs : stepLink (Pi.single · 1) x s = ℓ
    · have h0 : pathSum (Pi.single · 1) (Pi.single ℓ (1 : ℝ))
          (stepTarget (Pi.single · 1) x s) w = 0 := by
        rw [← pathSum_zero (e := fun ν : ι ↦ (Pi.single ν 1 : ι → ZMod M))
          (stepTarget (Pi.single · 1) x s) w]
        refine pathSum_congr fun l hl ↦ ?_
        rw [Pi.single_eq_of_ne, Pi.zero_apply]
        rintro rfl
        exact hw.1 (hs ▸ hl)
      rw [h0, add_zero]
      obtain ⟨μ, _ | _⟩ := s <;> simp only [stepLink, Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;>
        subst hs <;> simp
    · obtain ⟨μ, b⟩ := s
      have h0 : (if (μ, b).2 then (Pi.single ℓ 1 : LatticeLink (ι → ZMod M) ι → ℝ) ⟨x, μ⟩ else
          -(Pi.single ℓ 1 : LatticeLink (ι → ZMod M) ι → ℝ) ⟨x - Pi.single μ 1, μ⟩) = 0 := by
        cases b <;> simp only [stepLink, Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;>
          simp [Ne.symm hs]
      rw [h0, zero_add]
      exact ih _ hw.2

end AxialPaths

/-! ### The central links -/

section Central

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The links of an axial path from a block centre**: every link of
`axialWord o n` from `c(z)`, `n` in the box, is `⟨c(z) + m, μ⟩` with `m` in the box and
`m_μ + 1 ≤ ⌊L/2⌋`. -/
theorem exists_mem_blockOffsets_of_mem_pathLinks_axialWord (hL : Odd L) {o : List ι}
    (ho : o.Nodup) (z : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L)
    {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N z) (axialWord o n)) :
    ∃ m ∈ blockOffsets L, m l.dir + 1 ≤ (L / 2 : ℕ) ∧
      l.site = torusBlockCenter L N z + fun ν ↦ (m ν : ZMod (L * N)) := by
  have hl' : l ∈ pathLinks (Pi.single · 1)
      (torusBlockCenter L N z + ∑ κ, (0 : ι → ℤ) κ • Pi.single κ 1) (axialWord o n) := by
    simpa using hl
  obtain ⟨q, hq, hqd, hqs⟩ := exists_eq_of_mem_pathLinks_axialWord ho (n := n) (p := 0)
    (fun κ ↦ by simp) (fun κ _ ↦ rfl) hl'
  have hb := (mem_blockOffsets_iff_of_odd hL).1 hn
  refine ⟨q, (mem_blockOffsets_iff_of_odd hL).2 fun ν ↦ ?_, ?_, ?_⟩
  · have h1 := hq ν
    have h2 := hb ν
    omega
  · have h2 := hb l.dir
    omega
  · rw [hqs, sum_zsmul_single_one]

/-- An axial path from a block centre does not traverse a central link. -/
theorem ne_centralLink_of_mem_pathLinks_axialWord (hL : Odd L) {o : List ι} (ho : o.Nodup)
    (z : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L) {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N z) (axialWord o n))
    (c : LatticeLink (ι → ZMod N) ι) : l ≠ centralLink L N c := by
  obtain ⟨m, hm, hmd, hs⟩ := exists_mem_blockOffsets_of_mem_pathLinks_axialWord hL ho z hn hl
  intro h
  have hd : l.dir = c.dir := congrArg LatticeLink.dir h
  have hsite := congrArg LatticeLink.site h
  rw [hs] at hsite
  simp only [centralLink] at hsite
  have hmem := single_mem_blockOffsets (ι := ι) hL c.dir (t := ((L / 2 : ℕ) : ℤ))
    ⟨by omega, le_rfl⟩
  obtain ⟨-, hmeq⟩ := eq_and_eq_of_torusBlockCenter_add_eq hm hmem hsite
  rw [hmeq, hd, Pi.single_eq_same] at hmd
  omega

/-- **The averaged axial gauge does not see the central links**: `τ δ_{b_c} = 0`. -/
theorem torusAxialAverage_single_centralLink (hL : Odd L) (c : LatticeLink (ι → ZMod N) ι) :
    torusAxialAverage L N (Pi.single (centralLink L N c) 1) = 0 := by
  ext ⟨z, n⟩
  simp only [torusAxialAverage, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  refine sum_eq_zero fun π _ ↦ ?_
  rw [pathSum_congr (B := 0) fun l hl ↦ ?_, pathSum_zero, mul_zero]
  rw [Pi.single_eq_of_ne (ne_centralLink_of_mem_pathLinks_axialWord hL (nodup_map_toList π)
    z n.2 hl c), Pi.zero_apply]

variable (ι L N) in
/-- **The central links** `b_c` of the faces of the coarse links. -/
noncomputable def centralLinks : Finset (LatticeLink (ι → ZMod (L * N)) ι) :=
  univ.image (centralLink L N)

variable (ι L N) in
/-- **The projection onto the central links** `Π_c`. -/
noncomputable def centralProjection :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  diagonal fun l ↦ if l ∈ centralLinks ι L N then 1 else 0

omit [NeZero L] in
theorem centralLink_mem_centralLinks (c : LatticeLink (ι → ZMod N) ι) :
    centralLink L N c ∈ centralLinks ι L N :=
  mem_image_of_mem _ (mem_univ c)

end Central

/-! ### The reduced axial matrix -/

section Axial

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- The index `(z, n)` of `τ` at the site `c(z) + n`: its block and its offset. -/
def torusAxialIndex (x : ι → ZMod (L * N)) :
    (ι → ZMod N) × (blockOffsets L : Finset (ι → ℤ)) :=
  (torusBlockIndex L N x, ⟨torusBlockOffset L N x, mem_blockOffsets.2 (torusBlockOffset_mem_box x)⟩)

variable (ι L N) in
/-- **The reduced axial matrix**: `τ` at the sites off the block centres, the row of the site
`x = c(z) + n` being `τ (·) (z, n)`. The rows `n = 0` of `τ` vanish
(`torusAxialAverage_zero_offset`). -/
noncomputable def axialMatrix :
    Matrix (NonCentre ι L N) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℝ ℝ (fun x : NonCentre ι L N ↦ torusAxialIndex L N x.1) ∘ₗ
    torusAxialAverage L N)

theorem axialMatrix_mulVec (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    axialMatrix ι L N *ᵥ A = fun x ↦ torusAxialAverage L N A (torusAxialIndex L N x.1) := by
  rw [axialMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem axialMatrix_apply (x : NonCentre ι L N) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    axialMatrix ι L N x l =
      torusAxialAverage L N (Pi.single l 1) (torusAxialIndex L N x.1) := by
  rw [axialMatrix, LinearMap.toMatrix'_apply]
  rfl

theorem torusAxialIndex_torusBlockCenter_add (z : ι → ZMod N) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) :
    torusAxialIndex L N (torusBlockCenter L N z + fun ν ↦ (n ν : ZMod (L * N))) = (z, ⟨n, hn⟩) := by
  obtain ⟨h1, h2⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add z (mem_blockOffsets.1 hn)
  exact Prod.ext h1 (Subtype.ext h2)

/-- A site `c(z) + n` with `n ≠ 0` in the box is not a block centre. -/
theorem torusBlockCenter_add_notMem_centres (z : ι → ZMod N) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) (h0 : n ≠ 0) :
    torusBlockCenter L N z + (fun ν ↦ (n ν : ZMod (L * N))) ∉ centres ι L N := by
  intro h
  obtain ⟨z', -, hz'⟩ := mem_image.1 h
  have h0' : (0 : ι → ℤ) ∈ blockOffsets L := zero_mem_blockOffsets (NeZero.ne L)
  refine h0 (eq_and_eq_of_torusBlockCenter_add_eq (z := z) (z' := z') hn h0' ?_).2
  rw [← hz']
  ext ν
  simp

/-- **`τ A = 0` iff the reduced axial matrix kills `A`.** -/
theorem torusAxialAverage_eq_zero_iff (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusAxialAverage L N A = 0 ↔ axialMatrix ι L N *ᵥ A = 0 := by
  constructor
  · intro h
    rw [axialMatrix_mulVec, h]
    rfl
  · intro h
    ext ⟨z, n⟩
    by_cases h0 : (n : ι → ℤ) = 0
    · have : n = ⟨0, zero_mem_blockOffsets (NeZero.ne L)⟩ := Subtype.ext h0
      subst this
      exact torusAxialAverage_zero_offset A z _
    · have hx := torusBlockCenter_add_notMem_centres (ι := ι) (N := N) z n.2 h0
      have := congr_fun h ⟨_, hx⟩
      rw [axialMatrix_mulVec] at this
      dsimp only at this
      rw [torusAxialIndex_torusBlockCenter_add z n.2] at this
      exact this

/-- **The reduced axial matrix on gradients**: `(τ ∇ f)(x) = f x - f (c(block of x))`. -/
theorem axialMatrix_mulVec_gradient (f : (ι → ZMod (L * N)) → ℝ) (x : NonCentre ι L N) :
    (axialMatrix ι L N *ᵥ gradient (Pi.single · 1) f) x =
      f x.1 - f (torusBlockCenter L N (torusBlockIndex L N x.1)) := by
  rw [axialMatrix_mulVec]
  dsimp only
  rw [torusAxialAverage_gradient]
  simp only [torusAxialIndex]
  rw [torusBlockCenter_torusBlockIndex_add_torusBlockOffset]

/-- **The entries of the reduced axial matrix are at most `1`**: an axial path traverses a link
at most once. -/
theorem abs_axialMatrix_apply_le (x : NonCentre ι L N) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    |axialMatrix ι L N x l| ≤ 1 := by
  rw [axialMatrix_apply]
  simp only [torusAxialAverage, LinearMap.coe_mk, AddHom.coe_mk]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun π _ ↦ ?_).trans (le_of_eq (sum_inv_card_perm_mul 1))
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine abs_pathSum_single_le_one_of_nodup _ _
    (nodup_pathLinks_axialWord (nodup_map_toList π) (fun μ ↦ ?_) _)
  exact (natAbs_le_of_mem_box (torusBlockOffset_mem_box x.1) μ).trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos N))

/-- **The reduced axial matrix has range `d L`**: a nonzero entry has its link within `d L` of its
site. -/
theorem torusDist_le_of_axialMatrix_apply_ne_zero {x : NonCentre ι L N}
    {l : LatticeLink (ι → ZMod (L * N)) ι} (h : axialMatrix ι L N x l ≠ 0) :
    torusDist x.1 l.site ≤ Fintype.card ι * L := by
  rw [axialMatrix_apply] at h
  simp only [torusAxialAverage, LinearMap.coe_mk, AddHom.coe_mk, torusAxialIndex] at h
  obtain ⟨π, -, hπ⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := torusDist_le_of_pathSum_single_ne_zero (right_ne_zero_of_mul hπ)
  set m := torusBlockOffset L N x.1
  set c := torusBlockCenter L N (torusBlockIndex L N x.1)
  have hlen : (axialWord ((univ : Finset ι).toList.map π) m).length = ∑ μ, (m μ).natAbs := by
    rw [length_axialWord, List.map_map, Finset.sum_map_toList]
    exact Equiv.sum_comp π (fun μ ↦ (m μ).natAbs)
  rw [hlen] at h1
  push_cast at h1
  have h2 := torusDist_add_intCast_le c m
  rw [torusBlockCenter_torusBlockIndex_add_torusBlockOffset] at h2
  have hb : ∀ μ, -((L / 2 : ℕ) : ℤ) ≤ m μ ∧ m μ < L - (L / 2 : ℕ) :=
    torusBlockOffset_mem_box x.1
  have hm : ∀ μ, ((m μ).natAbs : ℝ) * 2 ≤ L := fun μ ↦ by
    have := hb μ
    have : (m μ).natAbs * 2 ≤ L := by omega
    exact_mod_cast this
  have hsum : ∑ μ, ((m μ).natAbs : ℝ) * 2 ≤ Fintype.card ι * L := by
    calc ∑ μ, ((m μ).natAbs : ℝ) * 2 ≤ ∑ _μ : ι, (L : ℝ) := sum_le_sum fun μ _ ↦ hm μ
      _ = Fintype.card ι * L := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc torusDist x.1 l.site ≤ torusDist x.1 c + torusDist c l.site := torusDist_triangle _ _ _
    _ ≤ ∑ μ, ((m μ).natAbs : ℝ) + ∑ μ, ((m μ).natAbs : ℝ) := by
        refine add_le_add h2 ?_
        rw [torusDist_comm]
        exact h1
    _ ≤ Fintype.card ι * L := by
        rw [← sum_add_distrib]
        simpa [mul_two] using hsum

/-- **`τ` does not see the central links**: `τ Π_c = 0`. -/
theorem axialMatrix_mul_centralProjection (hL : Odd L) :
    axialMatrix ι L N * centralProjection ι L N = 0 := by
  ext x l
  rw [centralProjection, mul_diagonal, Matrix.zero_apply]
  split_ifs with hl
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hl
    rw [axialMatrix_apply, torusAxialAverage_single_centralLink hL, Pi.zero_apply, mul_one]
  · rw [mul_zero]

end Axial

/-! ### The axial Gram matrix -/

section Gram

omit [LinearOrder ι] in
/-- `‖∇ f‖² ≤ 4 d ‖f‖²` on the torus. -/
theorem sum_sq_gradient_le {M : ℕ} [NeZero M] [DecidableEq ι] (f : (ι → ZMod M) → ℝ) :
    ∑ l, gradient (Pi.single · 1) f l ^ 2 ≤ 4 * Fintype.card ι * ∑ x, f x ^ 2 := by
  rw [sum_latticeLink_eq]
  have hshift : ∀ μ, ∑ x, f (x + Pi.single μ 1) ^ 2 = ∑ x, f x ^ 2 := fun μ ↦
    Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun x ↦ rfl
  calc ∑ μ, ∑ x, gradient (Pi.single · 1) f ⟨x, μ⟩ ^ 2
      ≤ ∑ μ, ∑ x, (2 * f (x + Pi.single μ 1) ^ 2 + 2 * f x ^ 2) := by
        refine sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ ?_
        rw [gradient_apply]
        change (f (x + Pi.single μ 1) - f x) ^ 2 ≤ _
        nlinarith [sq_nonneg (f (x + Pi.single μ 1) + f x)]
    _ = ∑ _μ : ι, 4 * ∑ x, f x ^ 2 := by
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hshift]
        ring
    _ = 4 * Fintype.card ι * ∑ x, f x ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (ι L N) in
/-- **The axial Gram matrix** `τ τᵀ` on the sites off the block centres. -/
noncomputable def axialGram : Matrix (NonCentre ι L N) (NonCentre ι L N) ℝ :=
  axialMatrix ι L N * (axialMatrix ι L N)ᵀ

theorem dotProduct_axialGram_mulVec (v : NonCentre ι L N → ℝ) :
    v ⬝ᵥ (axialGram ι L N *ᵥ v) =
      ((axialMatrix ι L N)ᵀ *ᵥ v) ⬝ᵥ ((axialMatrix ι L N)ᵀ *ᵥ v) := by
  rw [axialGram, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- **The axial Gram matrix is coercive, uniformly in the torus**: `‖v‖² ≤ 4 d ⟨v, τ τᵀ v⟩`.
With `f` the potential equal to `v` off the block centres and `0` at them, `τ ∇ f = v`, so
`‖v‖² = ⟨τᵀ v, ∇ f⟩ ≤ ‖τᵀ v‖ ‖∇ f‖` and `‖∇ f‖² ≤ 4 d ‖v‖²`. -/
theorem dotProduct_le_mul_dotProduct_axialGram_mulVec (v : NonCentre ι L N → ℝ) :
    v ⬝ᵥ v ≤ 4 * Fintype.card ι * (v ⬝ᵥ (axialGram ι L N *ᵥ v)) := by
  set f := siteExtend ι L N v with hf
  set g := gradient (Pi.single · 1) f with hg
  set u := (axialMatrix ι L N)ᵀ *ᵥ v with hu
  have hMg : axialMatrix ι L N *ᵥ g = v := by
    funext x
    rw [hg, axialMatrix_mulVec_gradient, hf, siteExtend_torusBlockCenter, sub_zero]
    simp [siteExtend, x.2]
  have hvv : v ⬝ᵥ v = u ⬝ᵥ g := by
    have : v ⬝ᵥ (axialMatrix ι L N *ᵥ g) = u ⬝ᵥ g := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    rwa [hMg] at this
  have hww : v ⬝ᵥ v = ∑ x, f x ^ 2 := by
    have e : ∑ a : NonCentre ι L N, v a * v a = ∑ a : NonCentre ι L N, f a.1 ^ 2 :=
      sum_congr rfl fun a _ ↦ by simp [hf, siteExtend, a.2, sq]
    rw [dotProduct, e, ← sum_subtype (univ.filter fun x ↦ x ∉ centres ι L N) (by simp)
      (fun x ↦ f x ^ 2)]
    refine sum_filter_of_ne fun x _ hx ↦ ?_
    by_contra h
    exact hx (by simp [hf, siteExtend, h])
  have hgg : g ⬝ᵥ g ≤ 4 * Fintype.card ι * (v ⬝ᵥ v) := by
    rw [hww]
    simpa only [dotProduct, sq] using sum_sq_gradient_le f
  have hcs : (u ⬝ᵥ g) ^ 2 ≤ (u ⬝ᵥ u) * (g ⬝ᵥ g) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq univ u g
  have hu0 : 0 ≤ u ⬝ᵥ u := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hv0 : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hd : (0 : ℝ) ≤ 4 * Fintype.card ι := by positivity
  rw [dotProduct_axialGram_mulVec]
  rcases hv0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hd hu0
  · have h1 : (v ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (4 * Fintype.card ι * (v ⬝ᵥ v)) := by
      rw [sq, hvv] at ⊢
      calc u ⬝ᵥ g * (u ⬝ᵥ g) = (u ⬝ᵥ g) ^ 2 := by ring
        _ ≤ (u ⬝ᵥ u) * (g ⬝ᵥ g) := hcs
        _ ≤ (u ⬝ᵥ u) * (4 * Fintype.card ι * (u ⬝ᵥ g)) := by
            rw [← hvv]; exact mul_le_mul_of_nonneg_left hgg hu0
    nlinarith

/-- `((4 d + 1)⁻¹ ‖v‖² ≤ ⟨v, τ τᵀ v⟩`. -/
theorem inv_mul_dotProduct_le_dotProduct_axialGram_mulVec (v : NonCentre ι L N → ℝ) :
    (4 * Fintype.card ι + 1 : ℝ)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (axialGram ι L N *ᵥ v) := by
  have h1 := dotProduct_le_mul_dotProduct_axialGram_mulVec v
  have h2 : 0 ≤ v ⬝ᵥ (axialGram ι L N *ᵥ v) := by
    rw [dotProduct_axialGram_mulVec]
    exact sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem posDef_axialGram : (axialGram ι L N).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, axialGram, transpose_mul,
      transpose_transpose]
  · rw [star_trivial]
    have h1 := inv_mul_dotProduct_le_dotProduct_axialGram_mulVec v
    have h2 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      (Ne.symm (dotProduct_self_eq_zero.not.2 hv))
    have h3 : (0 : ℝ) < (4 * Fintype.card ι + 1 : ℝ)⁻¹ := by positivity
    exact lt_of_lt_of_le (mul_pos h3 h2) h1

theorem isExpLocal_axialMatrix :
    IsExpLocal (fun x : NonCentre ι L N ↦ x.1) (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (axialMatrix ι L N) (Real.exp (Fintype.card ι * L)) 1 := fun x l ↦ by
  have h := abs_apply_le_exp_of_finiteRange (fun x : NonCentre ι L N ↦ x.1)
    (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) zero_le_one zero_le_one
    abs_axialMatrix_apply_le (fun _ _ h ↦ torusDist_le_of_axialMatrix_apply_ne_zero h) x l
  simpa using h

theorem isExpLocal_axialGram :
    IsExpLocal (fun x : NonCentre ι L N ↦ x.1) (fun x : NonCentre ι L N ↦ x.1) (axialGram ι L N)
      (Real.exp (Fintype.card ι * L) * Real.exp (Fintype.card ι * L) *
        (Fintype.card ι * torusExpSum (Fintype.card ι) (1 / 2))) (1 / 2) := by
  have h := IsExpLocal.mul (isExpLocal_axialMatrix (ι := ι) (L := L) (N := N))
    (IsExpLocal.transpose (isExpLocal_axialMatrix (ι := ι) (L := L) (N := N)))
    (Real.exp_pos _).le (Real.exp_pos _).le zero_le_one zero_le_one
    (κ := Fintype.card ι * torusExpSum (Fintype.card ι) (1 / 2))
    (fun x ↦ by
      have := sum_exp_neg_mul_torusDist_link_le x.1 (show (0 : ℝ) < 1 / 2 by norm_num)
      simp only [torusExpSum]
      convert this using 3
      norm_num)
  have e : min (1 : ℝ) 1 / 2 = 1 / 2 := by norm_num
  rw [e] at h
  simpa [axialGram] using h

variable (ι) in
/-- **The inverse axial Gram matrix decays exponentially, uniformly in the torus size**
(Combes–Thomas with the coercivity `inv_mul_dotProduct_le_dotProduct_axialGram_mulVec`). -/
theorem exists_abs_inv_axialGram_apply_le (L : ℕ) [NeZero L] :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N] (x y : NonCentre ι L N),
      |(axialGram ι L N)⁻¹ x y| ≤ C * Real.exp (-(ε * torusDist x.1 y.1)) := by
  set γ : ℝ := (4 * Fintype.card ι + 1 : ℝ)⁻¹
  have hγ : 0 < γ := by positivity
  set δ : ℝ := 1 / 2
  set cC : ℝ := Real.exp (Fintype.card ι * L) * Real.exp (Fintype.card ι * L) *
    (Fintype.card ι * torusExpSum (Fintype.card ι) (1 / 2))
  have hcC : 0 ≤ cC := by
    have := torusExpSum_nonneg (Fintype.card ι) (show (0 : ℝ) < 1 / 2 by norm_num)
    positivity
  set κ := torusExpSum (Fintype.card ι) (δ / 4)
  have hκ0 : 0 ≤ κ := torusExpSum_nonneg _ (by norm_num)
  set ε : ℝ := min (δ / 2) (γ * δ / (8 * (cC * κ + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨2 * γ⁻¹, ε, by positivity, hε, fun N _ x y ↦ ?_⟩
  let _ := nonCentrePseudoMetricSpace (ι := ι) L N
  have hcoer : ∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (axialGram ι L N *ᵥ v) :=
    inv_mul_dotProduct_le_dotProduct_axialGram_mulVec
  have hA := posSemidef_add_conjTranspose_sub_of_mul_dotProduct_le hcoer
  have hAc : ∀ x y : NonCentre ι L N, ‖axialGram ι L N x y‖ ≤ cC * Real.exp (-(δ * dist x y)) :=
    fun x y ↦ by rw [Real.norm_eq_abs]; exact isExpLocal_axialGram x y
  have hκ : ∀ x : NonCentre ι L N, ∑ y, Real.exp (-(δ / 4 * dist x y)) ≤ κ := fun x ↦
    sum_exp_neg_mul_torusDist_nonCentre_le x.1 (by norm_num)
  have hεγ : 4 * ε * cC * κ / δ ≤ γ / 2 := by
    have h1 : ε ≤ γ * δ / (8 * (cC * κ + 1)) := min_le_right _ _
    have h2 : 0 ≤ cC * κ := by positivity
    have hδ : (0 : ℝ) < δ := by norm_num
    rw [div_le_iff₀ hδ]
    calc 4 * ε * cC * κ = 4 * (cC * κ) * ε := by ring
      _ ≤ 4 * (cC * κ) * (γ * δ / (8 * (cC * κ + 1))) := by gcongr
      _ ≤ γ / 2 * δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [mul_pos hγ hδ]
  have h := norm_inv_add_smul_one_apply_le_of_norm_apply_le (𝕜 := ℝ) hA hγ hcC (by norm_num)
    hAc hκ hε.le (min_le_left _ _) hεγ le_rfl x y
  simp only [RCLike.ofReal_zero, zero_smul, add_zero, Real.norm_eq_abs] at h
  exact h

end Gram

/-! ### The slice coordinate -/

section SliceCoordinate

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (ι L N) in
/-- **The lift of the coarse links to their central links**: the column `c` is `δ_{b_c}`. -/
noncomputable def centralLift :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod N) ι) ℝ :=
  fun l c ↦ if l = centralLink L N c then 1 else 0

variable (ι L N) in
/-- **The slice coordinate** `C = (1 - Π_c) - L^{d-1} ∑_c δ_{b_c} ⊗ (row c of Q) (1 - Π_c)`:
`(C w)(l) = w(l)` off the central links and `(C w)(b_c) = -L^{d-1} (Q (1 - Π_c) w)(c)`. -/
noncomputable def sliceCoordinate :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  (1 - centralProjection ι L N) - ((L : ℝ) ^ Fintype.card ι / L) •
    (centralLift ι L N * LinearMap.toMatrix' (torusLineAverage L N) *
      (1 - centralProjection ι L N))

theorem centralLift_apply_centralLink (hL : Odd L) (c c' : LatticeLink (ι → ZMod N) ι) :
    centralLift ι L N (centralLink L N c) c' = if c = c' then 1 else 0 := by
  simp only [centralLift, (centralLink_injective hL).eq_iff]

omit [NeZero L] in
theorem centralLift_apply_of_notMem {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∉ centralLinks ι L N) (c : LatticeLink (ι → ZMod N) ι) : centralLift ι L N l c = 0 := by
  simp only [centralLift, ite_eq_right_iff, one_ne_zero, imp_false]
  rintro rfl
  exact hl (centralLink_mem_centralLinks c)

/-- `Q δ_{b_c} = L^{1-d} δ_c`, in matrix form. -/
theorem toMatrix'_torusLineAverage_mul_centralLift (hL : Odd L) :
    LinearMap.toMatrix' (torusLineAverage L N) * centralLift ι L N =
      (((L : ℝ) ^ Fintype.card ι)⁻¹ * L) • (1 : Matrix _ _ ℝ) := by
  ext c' c
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [centralLift, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [LinearMap.toMatrix'_apply, torusLineAverage_single_centralLink hL]

/-- `∑_c δ_{b_c} ⊗ δ_{b_c} = Π_c`. -/
theorem centralLift_mul_transpose (hL : Odd L) :
    centralLift ι L N * (centralLift ι L N)ᵀ = centralProjection ι L N := by
  ext l l'
  rw [Matrix.mul_apply, centralProjection, diagonal_apply]
  simp only [transpose_apply]
  by_cases hl : l ∈ centralLinks ι L N
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hl
    simp only [centralLift_apply_centralLink hL, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ↓reduceIte, centralLink_mem_centralLinks]
    simp only [centralLift]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  · simp only [centralLift_apply_of_notMem hl, zero_mul, sum_const_zero, hl, ↓reduceIte, ite_self]

/-- The lift is an isometry: `∑_l δ_{b_c}(l) δ_{b_{c'}}(l) = δ_{c c'}`. -/
theorem transpose_centralLift_mul (hL : Odd L) :
    (centralLift ι L N)ᵀ * centralLift ι L N = 1 := by
  ext c c'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply, centralLift, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte, (centralLink_injective hL).eq_iff]

/-- `τ` does not see the central links: `τ L_c = 0`. -/
theorem axialMatrix_mul_centralLift (hL : Odd L) :
    axialMatrix ι L N * centralLift ι L N = 0 := by
  ext x c
  simp only [Matrix.mul_apply, centralLift, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, Matrix.zero_apply]
  rw [axialMatrix_apply, torusAxialAverage_single_centralLink hL, Pi.zero_apply]

theorem centralProjection_mul_self :
    centralProjection ι L N * centralProjection ι L N = centralProjection ι L N := by
  rw [centralProjection, diagonal_mul_diagonal]
  congr 1
  funext l
  split_ifs <;> norm_num

omit [NeZero L] in
theorem transpose_centralProjection :
    (centralProjection ι L N)ᵀ = centralProjection ι L N :=
  diagonal_transpose _

omit [LinearOrder ι] [NeZero N] in
theorem pow_div_mul_inv_pow_mul :
    (L : ℝ) ^ Fintype.card ι / L * (((L : ℝ) ^ Fintype.card ι)⁻¹ * L) = 1 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  field_simp

/-- **The slice coordinate is `1 - L^{d-1} L_c Q`**: the central components of `w` cancel
because `Q δ_{b_c} = L^{1-d} δ_c`. -/
theorem sliceCoordinate_eq (hL : Odd L) :
    sliceCoordinate ι L N = 1 - ((L : ℝ) ^ Fintype.card ι / L) •
      (centralLift ι L N * LinearMap.toMatrix' (torusLineAverage L N)) := by
  have hQP : centralLift ι L N * LinearMap.toMatrix' (torusLineAverage L N) *
      centralProjection ι L N =
      (((L : ℝ) ^ Fintype.card ι)⁻¹ * L) • centralProjection ι L N := by
    rw [← centralLift_mul_transpose hL, ← Matrix.mul_assoc,
      Matrix.mul_assoc (centralLift ι L N), toMatrix'_torusLineAverage_mul_centralLift hL,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [sliceCoordinate, Matrix.mul_sub, Matrix.mul_one, hQP, smul_sub, smul_smul,
    pow_div_mul_inv_pow_mul, one_smul]
  abel

/-- **`Q C = 0`**: the slice coordinate lands in `ker Q`. -/
theorem toMatrix'_torusLineAverage_mul_sliceCoordinate (hL : Odd L) :
    LinearMap.toMatrix' (torusLineAverage (ι := ι) L N) * sliceCoordinate ι L N = 0 := by
  rw [sliceCoordinate_eq hL, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
    toMatrix'_torusLineAverage_mul_centralLift hL, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    pow_div_mul_inv_pow_mul, one_smul, sub_self]

theorem torusLineAverage_sliceCoordinate_mulVec (hL : Odd L)
    (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusLineAverage L N (sliceCoordinate ι L N *ᵥ w) = 0 := by
  rw [← LinearMap.toMatrix'_mulVec, mulVec_mulVec,
    toMatrix'_torusLineAverage_mul_sliceCoordinate hL, zero_mulVec]

theorem sliceCoordinate_mulVec (hL : Odd L) (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceCoordinate ι L N *ᵥ w =
      w - ((L : ℝ) ^ Fintype.card ι / L) • (centralLift ι L N *ᵥ torusLineAverage L N w) := by
  rw [sliceCoordinate_eq hL, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec,
    LinearMap.toMatrix'_mulVec]

/-- **`C w = w` off the central links.** -/
theorem sliceCoordinate_mulVec_apply_of_notMem (hL : Odd L)
    (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∉ centralLinks ι L N) : (sliceCoordinate ι L N *ᵥ w) l = w l := by
  rw [sliceCoordinate_mulVec hL, Pi.sub_apply, Pi.smul_apply]
  have : (centralLift ι L N *ᵥ torusLineAverage L N w) l = 0 := by
    simp only [mulVec, dotProduct, centralLift_apply_of_notMem hl, zero_mul, sum_const_zero]
  rw [this, smul_zero, sub_zero]

/-- **`τ C = τ`.** -/
theorem axialMatrix_mul_sliceCoordinate (hL : Odd L) :
    axialMatrix ι L N * sliceCoordinate ι L N = axialMatrix ι L N := by
  rw [sliceCoordinate_eq hL, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
    axialMatrix_mul_centralLift hL, Matrix.zero_mul, smul_zero, sub_zero]

/-- **`C` is the identity on `ker Q`.** -/
theorem sliceCoordinate_mulVec_of_torusLineAverage_eq_zero (hL : Odd L)
    {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hZ : torusLineAverage L N Z = 0) :
    sliceCoordinate ι L N *ᵥ Z = Z := by
  rw [sliceCoordinate_mulVec hL, hZ, mulVec_zero, smul_zero, sub_zero]

/-- **`C Π_c = 0`**: the slice coordinate ignores the central components. -/
theorem sliceCoordinate_mul_centralProjection (hL : Odd L) :
    sliceCoordinate ι L N * centralProjection ι L N = 0 := by
  rw [sliceCoordinate_eq hL, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    ← centralLift_mul_transpose hL, ← Matrix.mul_assoc, Matrix.mul_assoc (centralLift ι L N),
    toMatrix'_torusLineAverage_mul_centralLift hL, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, smul_smul, pow_div_mul_inv_pow_mul, one_smul, sub_self]

/-- **The straight-line average is bounded**: `‖Q w‖² ≤ L^{2-d} ‖w‖²` (Cauchy–Schwarz over the
`L^{d+1}` links of each coarse link; every fine link lies on `L` straight paths). -/
theorem sum_sq_torusLineAverage_le (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    ∑ c, torusLineAverage L N w c ^ 2 ≤
      (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l, w l ^ 2 := by
  set d := Fintype.card ι
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  set g : ι → (ι → ZMod (L * N)) → ℕ → ℝ := fun μ x j ↦ w ⟨x + j • Pi.single μ 1, μ⟩ ^ 2 with hg
  have hpt : ∀ c : LatticeLink (ι → ZMod N) ι, torusLineAverage L N w c ^ 2 ≤
      (L : ℝ) * ((L : ℝ) ^ d)⁻¹ * ∑ n ∈ blockOffsets L, ∑ j ∈ range L,
        g c.dir (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1) j := by
    intro c
    rw [torusLineAverage_apply]
    simp only [pathSum_replicate, ← mul_sum]
    have hcs := sq_sum_le_card_mul_sum_sq (s := blockOffsets (ι := ι) L ×ˢ range L)
      (f := fun p : (ι → ℤ) × ℕ ↦ w ⟨torusBlockCenter L N c.site + ∑ ν, p.1 ν • Pi.single ν 1 +
        p.2 • Pi.single c.dir 1, c.dir⟩)
    simp only [sum_product, card_product, card_blockOffsets, card_range] at hcs
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans (le_of_eq ?_)
    rw [hg]
    push_cast
    field_simp
    ring
  have hμ : ∀ μ, ∑ z, ∑ n ∈ blockOffsets L, ∑ j ∈ range L,
      g μ (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1) j =
        L * ∑ x, w ⟨x, μ⟩ ^ 2 := by
    intro μ
    have e := sum_sum_blockOffsets_torusBlockCenter_add (L := L) (N := N)
      (fun x ↦ ∑ j ∈ range L, g μ x j)
    rw [e, Finset.sum_comm]
    have hshift : ∀ j : ℕ, ∑ x, g μ x j = ∑ x, w ⟨x, μ⟩ ^ 2 := fun j ↦
      Fintype.sum_equiv (Equiv.addRight (j • Pi.single μ 1)) _ _ fun x ↦ rfl
    rw [sum_congr rfl fun j _ ↦ hshift j, sum_const, card_range, nsmul_eq_mul]
  calc ∑ c, torusLineAverage L N w c ^ 2
      ≤ ∑ c : LatticeLink (ι → ZMod N) ι, (L : ℝ) * ((L : ℝ) ^ d)⁻¹ *
          ∑ n ∈ blockOffsets L, ∑ j ∈ range L,
            g c.dir (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1) j :=
        sum_le_sum fun c _ ↦ hpt c
    _ = (L : ℝ) * ((L : ℝ) ^ d)⁻¹ * ∑ μ, (L * ∑ x, w ⟨x, μ⟩ ^ 2) := by
        rw [← mul_sum, sum_latticeLink_eq]
        exact congrArg _ (sum_congr rfl fun μ _ ↦ hμ μ)
    _ = (L : ℝ) ^ 2 * ((L : ℝ) ^ d)⁻¹ * ∑ l, w l ^ 2 := by
        rw [sum_latticeLink_eq (f := fun l ↦ w l ^ 2), ← mul_sum]
        ring

/-- **The slice coordinate adds the central components**: for `Π_c w = 0`,
`‖C w‖² = ‖w‖² + L^{2d-2} ‖Q w‖²`. -/
theorem sum_sq_sliceCoordinate_mulVec (hL : Odd L) {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hw : centralProjection ι L N *ᵥ w = 0) :
    ∑ l, (sliceCoordinate ι L N *ᵥ w) l ^ 2 =
      ∑ l, w l ^ 2 + ((L : ℝ) ^ Fintype.card ι / L) ^ 2 * ∑ c, torusLineAverage L N w c ^ 2 := by
  set κ : ℝ := (L : ℝ) ^ Fintype.card ι / L
  set q := torusLineAverage L N w
  set v := centralLift ι L N *ᵥ q
  have hcentral : (centralLift ι L N)ᵀ *ᵥ w = 0 := by
    funext c
    have := congr_fun hw (centralLink L N c)
    simp only [centralProjection, mulVec_diagonal, centralLink_mem_centralLinks, ↓reduceIte,
      one_mul, Pi.zero_apply] at this
    simp only [mulVec, dotProduct, transpose_apply, centralLift, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte, Pi.zero_apply]
    exact this
  have hwv : w ⬝ᵥ v = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hcentral, zero_dotProduct]
  have hvv : v ⬝ᵥ v = q ⬝ᵥ q := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_centralLift_mul hL,
      one_mulVec, dotProduct_comm]
  have hsq : ∀ x : LatticeLink (ι → ZMod (L * N)) ι → ℝ, ∑ l, x l ^ 2 = x ⬝ᵥ x := fun x ↦ by
    simp [dotProduct, sq]
  have hsq' : ∑ c, q c ^ 2 = q ⬝ᵥ q := by simp [dotProduct, sq]
  rw [sliceCoordinate_mulVec hL, hsq, hsq w, hsq', sub_dotProduct, dotProduct_sub,
    dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_comm v w, hwv, hvv]
  simp only [smul_eq_mul]
  ring

/-- **`C` does not shrink `W`**: `‖w‖² ≤ ‖C w‖²` for `Π_c w = 0`. -/
theorem sum_sq_le_sum_sq_sliceCoordinate_mulVec (hL : Odd L)
    {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hw : centralProjection ι L N *ᵥ w = 0) :
    ∑ l, w l ^ 2 ≤ ∑ l, (sliceCoordinate ι L N *ᵥ w) l ^ 2 := by
  rw [sum_sq_sliceCoordinate_mulVec hL hw]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **`C` is bounded on `W`**: `‖C w‖² ≤ (1 + L^d) ‖w‖²` for `Π_c w = 0`. -/
theorem sum_sq_sliceCoordinate_mulVec_le (hL : Odd L)
    {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hw : centralProjection ι L N *ᵥ w = 0) :
    ∑ l, (sliceCoordinate ι L N *ᵥ w) l ^ 2 ≤ (1 + (L : ℝ) ^ Fintype.card ι) * ∑ l, w l ^ 2 := by
  rw [sum_sq_sliceCoordinate_mulVec hL hw]
  have h := sum_sq_torusLineAverage_le (L := L) (N := N) w
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hk : ((L : ℝ) ^ Fintype.card ι / L) ^ 2 *
      ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) = (L : ℝ) ^ Fintype.card ι := by
    field_simp
  calc ∑ l, w l ^ 2 + ((L : ℝ) ^ Fintype.card ι / L) ^ 2 * ∑ c, torusLineAverage L N w c ^ 2
      ≤ ∑ l, w l ^ 2 + ((L : ℝ) ^ Fintype.card ι / L) ^ 2 *
          ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l, w l ^ 2) := by gcongr
    _ = (1 + (L : ℝ) ^ Fintype.card ι) * ∑ l, w l ^ 2 := by
        rw [← mul_assoc, hk]
        ring

/-- The entries of the straight-line average are at most `1`. -/
theorem abs_toMatrix'_torusLineAverage_apply_le (c : LatticeLink (ι → ZMod N) ι)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    |LinearMap.toMatrix' (torusLineAverage L N) c l| ≤ 1 := by
  rw [LinearMap.toMatrix'_apply, torusLineAverage_apply]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun n _ ↦ ?_).trans (le_of_eq (sum_blockOffsets_inv_pow 1)))
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact abs_pathSum_single_le_one_of_nodup _ _
    (nodup_pathLinks_replicate _ _ _ (Nat.le_mul_of_pos_right _ (NeZero.pos N)))

/-- A nonzero entry of the straight-line average at `(c, l)` has `l` within `d L + L` of the
centre of the block of `c`. -/
theorem torusDist_le_of_toMatrix'_torusLineAverage_apply_ne_zero
    {c : LatticeLink (ι → ZMod N) ι} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (h : LinearMap.toMatrix' (torusLineAverage L N) c l ≠ 0) :
    torusDist (torusBlockCenter L N c.site) l.site ≤ Fintype.card ι * L + L := by
  rw [LinearMap.toMatrix'_apply, torusLineAverage_apply] at h
  obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := torusDist_le_of_pathSum_single_ne_zero (right_ne_zero_of_mul hne)
  rw [List.length_replicate, sum_zsmul_single_one] at h1
  have h2 := torusDist_add_intCast_le (torusBlockCenter L N c.site) n
  have h3 : ∑ ν, ((n ν).natAbs : ℝ) ≤ Fintype.card ι * L := by
    calc ∑ ν, ((n ν).natAbs : ℝ) ≤ ∑ _ν : ι, (L : ℝ) := sum_le_sum fun ν _ ↦ by
          exact_mod_cast natAbs_le_of_mem_box (mem_blockOffsets.1 hn) ν
      _ = Fintype.card ι * L := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc torusDist (torusBlockCenter L N c.site) l.site
      ≤ torusDist (torusBlockCenter L N c.site)
          (torusBlockCenter L N c.site + fun ν ↦ (n ν : ZMod (L * N))) +
        torusDist (torusBlockCenter L N c.site + fun ν ↦ (n ν : ZMod (L * N))) l.site :=
        torusDist_triangle _ _ _
    _ ≤ Fintype.card ι * L + L := by
        rw [torusDist_comm (torusBlockCenter L N c.site), torusDist_comm _ l.site]
        exact add_le_add (h2.trans h3) h1

theorem abs_centralLift_mul_apply_le (hL : Odd L) (l l' : LatticeLink (ι → ZMod (L * N)) ι) :
    |(centralLift ι L N * LinearMap.toMatrix' (torusLineAverage (ι := ι) L N)) l l'| ≤ 1 := by
  rw [Matrix.mul_apply]
  by_cases hl : l ∈ centralLinks ι L N
  · obtain ⟨c0, -, rfl⟩ := mem_image.1 hl
    simp only [centralLift_apply_centralLink hL, ite_mul, one_mul, zero_mul, sum_ite_eq,
      mem_univ, ↓reduceIte]
    exact abs_toMatrix'_torusLineAverage_apply_le c0 l'
  · simp only [centralLift_apply_of_notMem hl, zero_mul, sum_const_zero, abs_zero, zero_le_one]

/-- **The entries of the slice coordinate** are at most `1 + L^{d-1}`. -/
theorem abs_sliceCoordinate_apply_le (hL : Odd L) (l l' : LatticeLink (ι → ZMod (L * N)) ι) :
    |sliceCoordinate ι L N l l'| ≤ 1 + (L : ℝ) ^ Fintype.card ι / L := by
  rw [sliceCoordinate_eq hL, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.one_apply]
    split_ifs <;> norm_num
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_centralLift_mul_apply_le hL l l')

/-- **The slice coordinate has range `d L + 2 L`.** -/
theorem torusDist_le_of_sliceCoordinate_apply_ne_zero (hL : Odd L)
    {l l' : LatticeLink (ι → ZMod (L * N)) ι} (h : sliceCoordinate ι L N l l' ≠ 0) :
    torusDist l.site l'.site ≤ Fintype.card ι * L + 2 * L := by
  rw [sliceCoordinate_eq hL, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at h
  by_cases hll : l = l'
  · rw [hll, torusDist_self]
    positivity
  · simp only [hll, ↓reduceIte, zero_sub, neg_ne_zero, smul_eq_mul] at h
    have h' := right_ne_zero_of_mul h
    rw [Matrix.mul_apply] at h'
    by_cases hl : l ∈ centralLinks ι L N
    · obtain ⟨c0, -, rfl⟩ := mem_image.1 hl
      simp only [centralLift_apply_centralLink hL, ite_mul, one_mul, zero_mul, sum_ite_eq,
        mem_univ, ↓reduceIte] at h'
      have h1 := torusDist_le_of_toMatrix'_torusLineAverage_apply_ne_zero h'
      have h2 : torusDist (centralLink L N c0).site (torusBlockCenter L N c0.site) ≤ L := by
        change torusDist (torusBlockCenter L N c0.site + fun ν ↦
          ((Pi.single c0.dir ((L / 2 : ℕ) : ℤ) : ι → ℤ) ν : ZMod (L * N))) _ ≤ _
        refine (torusDist_add_intCast_le _ _).trans ?_
        rw [Fintype.sum_eq_single c0.dir fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]]
        simp only [Pi.single_eq_same, Int.natAbs_natCast]
        exact_mod_cast Nat.div_le_self L 2
      calc torusDist (centralLink L N c0).site l'.site
          ≤ torusDist (centralLink L N c0).site (torusBlockCenter L N c0.site) +
            torusDist (torusBlockCenter L N c0.site) l'.site := torusDist_triangle _ _ _
        _ ≤ L + (Fintype.card ι * L + L) := add_le_add h2 h1
        _ = Fintype.card ι * L + 2 * L := by ring
    · simp only [centralLift_apply_of_notMem hl, zero_mul, sum_const_zero, ne_eq,
        not_true_eq_false] at h'

/-- **The slice coordinate is local**: `|C(l, l')| ≤ (1 + L^{d-1}) e^{(d+2) L} e^{-d(l, l')}`. -/
theorem isExpLocal_sliceCoordinate (hL : Odd L) :
    IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) (sliceCoordinate ι L N)
      ((1 + (L : ℝ) ^ Fintype.card ι / L) * Real.exp (Fintype.card ι * L + 2 * L)) 1 :=
  fun l l' ↦ by
    have h := abs_apply_le_exp_of_finiteRange (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (a := 1 + (L : ℝ) ^ Fintype.card ι / L) (by positivity) zero_le_one
      (abs_sliceCoordinate_apply_le hL)
      (fun _ _ h ↦ torusDist_le_of_sliceCoordinate_apply_ne_zero hL h) l l'
    simpa using h

/-- **`C` maps `W = {Π_c w = 0, τ w = 0}` into the slice `{Q Z = 0, τ Z = 0}`.** -/
theorem sliceCoordinate_mulVec_mem_slice (hL : Odd L)
    {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hw : torusAxialAverage L N w = 0) :
    torusLineAverage L N (sliceCoordinate ι L N *ᵥ w) = 0 ∧
      torusAxialAverage L N (sliceCoordinate ι L N *ᵥ w) = 0 := by
  refine ⟨torusLineAverage_sliceCoordinate_mulVec hL w, ?_⟩
  rw [torusAxialAverage_eq_zero_iff] at hw ⊢
  rw [mulVec_mulVec, axialMatrix_mul_sliceCoordinate hL, hw]

/-- **`C` is onto the slice**: for `Z` in the slice, `(1 - Π_c) Z ∈ W` and
`C ((1 - Π_c) Z) = Z`. -/
theorem sliceCoordinate_one_sub_centralProjection_mulVec (hL : Odd L)
    {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hQ : torusLineAverage L N Z = 0)
    (hτ : torusAxialAverage L N Z = 0) :
    centralProjection ι L N *ᵥ ((1 - centralProjection ι L N) *ᵥ Z) = 0 ∧
      torusAxialAverage L N ((1 - centralProjection ι L N) *ᵥ Z) = 0 ∧
      sliceCoordinate ι L N *ᵥ ((1 - centralProjection ι L N) *ᵥ Z) = Z := by
  have hPP : centralProjection ι L N * (1 - centralProjection ι L N) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, centralProjection_mul_self, sub_self]
  refine ⟨by rw [mulVec_mulVec, hPP, zero_mulVec], ?_, ?_⟩
  · rw [torusAxialAverage_eq_zero_iff] at hτ ⊢
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, axialMatrix_mul_centralProjection hL,
      sub_zero, hτ]
  · rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, sliceCoordinate_mul_centralProjection hL,
      sub_zero, sliceCoordinate_mulVec_of_torusLineAverage_eq_zero hL hQ]

end SliceCoordinate

/-! ### The orthogonal projection onto `W` -/

section Projection

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (ι L N) in
/-- **The orthogonal projection onto `W = {Π_c w = 0, τ w = 0}`**:
`P = (1 - Π_c) - τᵀ (τ τᵀ)⁻¹ τ`. -/
noncomputable def sliceProjection :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
  (1 - centralProjection ι L N) -
    (axialMatrix ι L N)ᵀ * (axialGram ι L N)⁻¹ * axialMatrix ι L N

theorem axialGram_mul_inv : axialGram ι L N * (axialGram ι L N)⁻¹ = 1 :=
  mul_nonsing_inv _ posDef_axialGram.det_pos.ne'.isUnit

theorem transpose_inv_axialGram : ((axialGram ι L N)⁻¹)ᵀ = (axialGram ι L N)⁻¹ :=
  posDef_axialGram.isSymm_inv

theorem centralProjection_mul_transpose_axialMatrix (hL : Odd L) :
    centralProjection ι L N * (axialMatrix ι L N)ᵀ = 0 := by
  rw [← transpose_centralProjection, ← transpose_mul, axialMatrix_mul_centralProjection hL,
    transpose_zero]

/-- `P` is symmetric. -/
theorem transpose_sliceProjection : (sliceProjection ι L N)ᵀ = sliceProjection ι L N := by
  rw [sliceProjection, transpose_sub, transpose_sub, transpose_one, transpose_centralProjection,
    transpose_mul, transpose_mul, transpose_transpose, transpose_inv_axialGram, Matrix.mul_assoc]

/-- `P` is idempotent. -/
theorem sliceProjection_mul_self (hL : Odd L) :
    sliceProjection ι L N * sliceProjection ι L N = sliceProjection ι L N := by
  set M := axialMatrix ι L N
  set G := axialGram ι L N
  set Pc := centralProjection ι L N
  set A := Mᵀ * G⁻¹ * M with hA
  have hPP : (1 - Pc) * (1 - Pc) = 1 - Pc := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      centralProjection_mul_self, sub_self, sub_zero]
  have hA1 : (1 - Pc) * A = A := by
    rw [hA, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      centralProjection_mul_transpose_axialMatrix hL, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hA2 : A * (1 - Pc) = A := by
    rw [hA, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc _ M,
      axialMatrix_mul_centralProjection hL, Matrix.mul_zero, sub_zero]
  have hAA : A * A = A := by
    have key : M * Mᵀ * G⁻¹ = 1 := axialGram_mul_inv
    calc A * A = Mᵀ * G⁻¹ * (M * Mᵀ * G⁻¹) * M := by simp only [hA, Matrix.mul_assoc]
      _ = A := by rw [key, Matrix.mul_one]
  change ((1 - Pc) - A) * ((1 - Pc) - A) = (1 - Pc) - A
  rw [Matrix.sub_mul (1 - Pc) A, Matrix.mul_sub (1 - Pc) (1 - Pc) A, Matrix.mul_sub A (1 - Pc) A,
    hPP, hA1, hA2, hAA]
  abel

/-- `Π_c P = 0`. -/
theorem centralProjection_mul_sliceProjection (hL : Odd L) :
    centralProjection ι L N * sliceProjection ι L N = 0 := by
  rw [sliceProjection, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, centralProjection_mul_self,
    sub_self, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    centralProjection_mul_transpose_axialMatrix hL, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- `τ P = 0`. -/
theorem axialMatrix_mul_sliceProjection (hL : Odd L) :
    axialMatrix ι L N * sliceProjection ι L N = 0 := by
  have key : axialMatrix ι L N * (axialMatrix ι L N)ᵀ * (axialGram ι L N)⁻¹ = 1 :=
    axialGram_mul_inv
  rw [sliceProjection, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    axialMatrix_mul_centralProjection hL, sub_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, key,
    Matrix.one_mul, sub_self]

/-- **`P` fixes exactly `W`**: `P w = w ↔ Π_c w = 0 ∧ τ w = 0`. -/
theorem sliceProjection_mulVec_eq_self_iff (hL : Odd L)
    (w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    sliceProjection ι L N *ᵥ w = w ↔
      centralProjection ι L N *ᵥ w = 0 ∧ torusAxialAverage L N w = 0 := by
  rw [torusAxialAverage_eq_zero_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h, mulVec_mulVec, centralProjection_mul_sliceProjection hL, zero_mulVec]
    · rw [← h, mulVec_mulVec, axialMatrix_mul_sliceProjection hL, zero_mulVec]
  · rintro ⟨h1, h2⟩
    rw [sliceProjection, sub_mulVec, sub_mulVec, one_mulVec, h1, sub_zero, ← mulVec_mulVec, h2,
      mulVec_zero, sub_zero]

variable (ι) in
/-- **The projection onto `W` is exponentially local, uniformly in the torus size.** -/
theorem exists_isExpLocal_sliceProjection (L : ℕ) [NeZero L] :
    ∃ a α : ℝ, 0 < α ∧ ∀ (N : ℕ) [NeZero N],
      IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
        (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) (sliceProjection ι L N) a α := by
  obtain ⟨C, ε, hC, hε, hdecay⟩ := exists_abs_inv_axialGram_apply_le ι L
  set e : ℝ := Real.exp (Fintype.card ι * L)
  have he : 0 ≤ e := (Real.exp_pos _).le
  set r₁ : ℝ := min 1 ε / 2
  have hr₁ : 0 < r₁ := by positivity
  set r₂ : ℝ := min r₁ 1 / 2
  have hr₂ : 0 < r₂ := by positivity
  set κ₁ := torusExpSum (Fintype.card ι) r₁
  set κ₂ := torusExpSum (Fintype.card ι) r₂
  have hκ₁ : 0 ≤ κ₁ := torusExpSum_nonneg _ hr₁
  have hκ₂ : 0 ≤ κ₂ := torusExpSum_nonneg _ hr₂
  refine ⟨1 + e * C * κ₁ * e * κ₂, r₂, hr₂, fun N _ ↦ ?_⟩
  have hG : IsExpLocal (fun x : NonCentre ι L N ↦ x.1) (fun x : NonCentre ι L N ↦ x.1)
      (axialGram ι L N)⁻¹ C ε := fun x y ↦ hdecay N x y
  have h1 := IsExpLocal.mul (IsExpLocal.transpose (isExpLocal_axialMatrix (ι := ι) (L := L)
    (N := N))) hG he hC zero_le_one hε.le (κ := κ₁)
    (fun l ↦ sum_exp_neg_mul_torusDist_nonCentre_le l.site hr₁)
  have h2 := IsExpLocal.mul h1 (isExpLocal_axialMatrix (ι := ι) (L := L) (N := N))
    (by positivity) he hr₁.le zero_le_one (κ := κ₂)
    (fun l ↦ sum_exp_neg_mul_torusDist_nonCentre_le l.site hr₂)
  have hdiag : IsExpLocal (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site)
      (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ l.site) (1 - centralProjection ι L N) 1 r₂ :=
    fun l l' ↦ by
      rw [Matrix.sub_apply, Matrix.one_apply, centralProjection, diagonal_apply]
      by_cases h : l = l'
      · subst h
        simp only [↓reduceIte, torusDist_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
        split_ifs <;> norm_num
      · simp only [h, ↓reduceIte, sub_zero, abs_zero]
        positivity
  have h3 := IsExpLocal.sub hdiag h2 zero_le_one (by positivity)
  rw [min_self] at h3
  exact h3

end Projection

end LatticeGauge.Abelian
