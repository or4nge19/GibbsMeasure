/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Cluster
public import GibbsMeasure.Model.ChamberDirac.ReflectionPositivity

/-!
# Chamber mirrors from a height function

A `ChamberMirror` bundles a split of the chamber sites (`ChamberSplit`) with a split reflection
of the photon cochains along the same lattice reflection, a background link field (`seam`) and a
gauge carrying it to the adapted twist of the split, and the incidence of the bonds of type `n + 1`
with the photon cells: bonds inside the upper half lie over closed-upper links, crossing ones over
cut links. It is the input of the reflection positivity of the photon–chamber-fermion law.

A `MirrorHeight` is the combinatorial data from which a chamber mirror is built uniformly: an
integer normal `m` of the mirror, the half period `h` of the slabs, and the height
`φ = (2 / ‖m‖²) ⟨m, x⟩ - c mod 2h` of the photon sites, with the reflection
`θ x = x - φ(x) m` ([M] Definition 2.2, Definition 4.2, Lemma 4.3). The chamber site `(k, r)`
(the fermion site `k + r v₀`) has the height `φ(k)` and the side
`sign ⟨m, r v₀⟩ = leadSign (r⁻¹ m)` (`leadSign`: the sign of the first nonzero coordinate, since
`v₀` is strictly decreasing and positive); it is upper if `0 < φ(k) < h`, or `φ(k) = 0` on the
positive side, or `φ(k) = h` on the negative side. The seam is `-1` on the photon links crossing the
level `h + 1/2`, and the gauge `-1` on the chamber sites at height `h` on the positive side: it
moves the seam onto the bonds crossing the upper mirror, which is the adapted character
`χ(g₀) = -1` ([M] Definition 4.2).

## References

* [M] the QED₃ manuscript, Definition 2.2, Lemma 2.5, Definition 4.2, Lemma 4.3, Lemma 4.5.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell Finset

namespace AffineSignedPerm

/-! ### Leading signs -/

/-- The **leading sign** of an integer vector: its first nonzero coordinate (`0` for `0`). For the
vectors `r⁻¹ m` of a mirror normal `m` it is the sign of `⟨m, r v₀⟩` for every point `v₀` of the
fundamental chamber. -/
def leadSign {m : ℕ} (w : Fin m → ℤ) : ℤ :=
  if h : (univ.filter fun j ↦ w j ≠ 0).Nonempty then w ((univ.filter fun j ↦ w j ≠ 0).min' h)
  else 0

theorem leadSign_eq_of {m : ℕ} {w : Fin m → ℤ} {j : Fin m} (hj : w j ≠ 0)
    (hlt : ∀ k < j, w k = 0) : leadSign w = w j := by
  have hmem : j ∈ univ.filter fun j ↦ w j ≠ 0 := mem_filter.2 ⟨mem_univ j, hj⟩
  rw [leadSign, dite_eq_left ⟨j, hmem⟩]
  congr 1
  refine le_antisymm (min'_le _ _ hmem) (le_min' _ _ _ fun k hk ↦ ?_)
  exact not_lt.1 fun hkj ↦ (mem_filter.1 hk).2 (hlt k hkj)

theorem leadSign_neg {m : ℕ} (w : Fin m → ℤ) : leadSign (-w) = -leadSign w := by
  simp only [leadSign, Pi.neg_apply, ne_eq, neg_eq_zero]
  split_ifs <;> simp

/-- A nonzero vector has a first nonzero coordinate, its leading sign. -/
theorem exists_leadSign_eq {m : ℕ} {w : Fin m → ℤ} (hw : w ≠ 0) :
    ∃ j, w j ≠ 0 ∧ (∀ k < j, w k = 0) ∧ leadSign w = w j := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hne : (univ.filter fun j ↦ w j ≠ 0).Nonempty := ⟨j₀, mem_filter.2 ⟨mem_univ _, hj₀⟩⟩
  have hj : w ((univ.filter fun j ↦ w j ≠ 0).min' hne) ≠ 0 := (mem_filter.1 (min'_mem _ hne)).2
  have hlt : ∀ k < (univ.filter fun j ↦ w j ≠ 0).min' hne, w k = 0 := fun k hk ↦ by
    by_contra h
    exact absurd (min'_le _ k (mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 hk)
  exact ⟨_, hj, hlt, leadSign_eq_of hj hlt⟩

/-- The leading sign of `± w` is `± leadSign w`. -/
theorem leadSign_units_smul {m : ℕ} (σ : ℤˣ) (w : Fin m → ℤ) :
    leadSign ((σ : ℤ) • w) = σ * leadSign w := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · simp [leadSign_neg]

/-- The coordinates of an integer vector of squared length `1` or `2` are `0` or `± 1`. -/
theorem coord_eq_of_dotProduct_self_dvd {m : ℕ} {w : Fin m → ℤ} (hw : w ⬝ᵥ w ∣ 2)
    (j : Fin m) : w j = 0 ∨ w j = 1 ∨ w j = -1 := by
  have h2 := Int.le_of_dvd two_pos hw
  have hle : w j * w j ≤ w ⬝ᵥ w :=
    single_le_sum (fun k _ ↦ mul_self_nonneg (w k)) (mem_univ j)
  have : -1 ≤ w j := by nlinarith
  have : w j ≤ 1 := by nlinarith
  omega

/-- The leading sign of an integer vector of squared length `1` or `2` is `± 1`. -/
theorem leadSign_eq_one_or {m : ℕ} {w : Fin m → ℤ} (hw : w ⬝ᵥ w ∣ 2) :
    leadSign w = 1 ∨ leadSign w = -1 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨j, hj, -, hl⟩ := exists_leadSign_eq hw0
  rw [hl]
  rcases coord_eq_of_dotProduct_self_dvd hw j with h | h | h
  · exact absurd h hj
  · exact .inl h
  · exact .inr h

/-- Three distinct coordinates of an integer vector of squared length `1` or `2`: if two of them
are nonzero, the third vanishes. -/
theorem eq_zero_of_dotProduct_self_dvd {m : ℕ} {w : Fin m → ℤ} (hw : w ⬝ᵥ w ∣ 2) {a b k : Fin m}
    (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b) (ha : w a ≠ 0) (hb : w b ≠ 0) : w k = 0 := by
  have h2 := Int.le_of_dvd two_pos hw
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ ({a, b, k} : Finset (Fin m)))
    fun j _ _ ↦ mul_self_nonneg (w j)
  rw [sum_insert (by simp [hab, hka.symm]), sum_insert (by simp [hkb.symm]), sum_singleton]
    at hle
  change _ ≤ w ⬝ᵥ w at hle
  have h1 : 1 ≤ w a * w a := by
    rcases coord_eq_of_dotProduct_self_dvd hw a with h | h | h <;> simp_all
  have h1' : 1 ≤ w b * w b := by
    rcases coord_eq_of_dotProduct_self_dvd hw b with h | h | h <;> simp_all
  have hk : w k * w k ≤ 0 := by linarith
  exact mul_self_eq_zero.1 (le_antisymm hk (mul_self_nonneg _))

/-- The inward wall normals other than `-e₀` have leading sign `1`. -/
theorem leadSign_wallNormal {n : ℕ} {i : Fin (n + 2)} (hi : i ≠ Fin.last (n + 1)) :
    leadSign (wallNormal i) = 1 := by
  induction i using wall_induction with
  | zero =>
    rw [wallNormal_zero, leadSign_eq_of (j := Fin.last n) (by simp) fun k hk ↦ ?_]
    · simp
    · simp [hk.ne]
  | mid c =>
    have hab := castSucc_rev_ne_succ_rev c
    have hlt : c.rev.castSucc < c.rev.succ := Fin.castSucc_lt_succ
    rw [wallNormal_succ_castSucc,
      leadSign_eq_of (j := c.rev.castSucc) (by simp [hab]) fun k hk ↦ ?_]
    · simp [hab]
    · simp [hk.ne, (hk.trans hlt).ne]
  | last => exact absurd rfl hi

/-- **The side changes across a wall only on its normal**: if the reflection in a wall `i ≠ n + 1`
changes the leading sign of an integer vector `w` of squared length `1` or `2`, then
`w = ± wallNormal i`. -/
theorem eq_leadSign_smul_wallNormal {n : ℕ} {w : Fin (n + 1) → ℤ} (hw : w ⬝ᵥ w ∣ 2)
    {i : Fin (n + 2)} (hi : i ≠ Fin.last (n + 1))
    (h : leadSign ((wallReflection i).right • w) ≠ leadSign w) :
    w = leadSign w • wallNormal i := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact h (by rw [smul_zero])
  obtain ⟨j, hj, hlt, hl⟩ := exists_leadSign_eq hw0
  rw [hl] at h ⊢
  induction i using wall_induction with
  | zero =>
    have hs : ∀ k, ((wallReflection (0 : Fin (n + 2))).right • w) k =
        if k = Fin.last n then -w k else w k := fun k ↦ by
      simp only [wallReflection_zero, SemidirectProduct.right_inr, SignedPerm.inl_smul,
        Pi.mulSingle_apply]
      split_ifs <;> simp
    by_cases hjn : j = Fin.last n
    · subst hjn
      ext k
      rcases eq_or_ne k (Fin.last n) with rfl | hk
      · simp
      · simp [hk, hlt k (lt_of_le_of_ne (Fin.le_last k) hk)]
    · refine absurd ?_ h
      have hsj : ((wallReflection (0 : Fin (n + 2))).right • w) j = w j := by
        rw [hs, ite_eq_right hjn]
      rw [leadSign_eq_of (j := j) (by rwa [hsj]) fun k hk ↦ ?_, hsj]
      rw [hs, ite_eq_right (fun (h' : k = Fin.last n) ↦ (Fin.le_last j).not_gt (h' ▸ hk)),
        hlt k hk]
  | mid c =>
    have hab : c.rev.castSucc ≠ c.rev.succ := castSucc_rev_ne_succ_rev c
    have hb : (c.rev.succ : ℕ) = c.rev.castSucc + 1 := by simp
    have hs : ∀ k, ((wallReflection c.castSucc.succ).right • w) k =
        w (Equiv.swap c.rev.castSucc c.rev.succ k) := fun k ↦ by
      simp [SignedPerm.inr_smul, Equiv.swap_inv]
    set a := c.rev.castSucc
    set b := c.rev.succ
    by_cases hja : j = a
    · subst hja
      by_cases hwb : w b = 0
      · refine absurd ?_ h
        rw [leadSign_eq_of (j := b) (by rwa [hs, Equiv.swap_apply_right]) fun k hk ↦ ?_, hs,
          Equiv.swap_apply_right]
        rw [hs]
        rcases eq_or_ne k a with rfl | hkj
        · rwa [Equiv.swap_apply_left]
        · have hkj' : k < a := by
            rw [Fin.lt_def] at hk ⊢
            rw [Ne, Fin.ext_iff] at hkj
            omega
          rw [Equiv.swap_apply_of_ne_of_ne hkj hk.ne, hlt k hkj']
      · have hsa : leadSign ((wallReflection c.castSucc.succ).right • w) = w b := by
          rw [leadSign_eq_of (j := a) (by rwa [hs, Equiv.swap_apply_left]) fun k hk ↦ ?_, hs,
            Equiv.swap_apply_left]
          rw [hs, Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans (Fin.castSucc_lt_succ)).ne,
            hlt k hk]
        rw [hsa] at h
        have hneg : w b = -w a := by
          rcases coord_eq_of_dotProduct_self_dvd hw a with h1 | h1 | h1 <;>
            rcases coord_eq_of_dotProduct_self_dvd hw b with h2 | h2 | h2 <;> simp_all
        rw [show wallNormal c.castSucc.succ = Pi.single a 1 + Pi.single b (-1) from
          wallNormal_succ_castSucc c]
        ext k
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        rcases eq_or_ne k a with rfl | hkj
        · simp [hab]
        rcases eq_or_ne k b with rfl | hkb
        · simp [hkj, hneg]
        · simp [hkj, hkb, eq_zero_of_dotProduct_self_dvd hw hab hkj hkb hj hwb]
    · refine absurd ?_ h
      by_cases hjb : j = b
      · subst hjb
        have hwa : w a = 0 := hlt a Fin.castSucc_lt_succ
        rw [leadSign_eq_of (j := a) (by rwa [hs, Equiv.swap_apply_left]) fun k hk ↦ ?_, hs,
          Equiv.swap_apply_left]
        rw [hs, Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans Fin.castSucc_lt_succ).ne,
          hlt k (hk.trans Fin.castSucc_lt_succ)]
      · rw [leadSign_eq_of (j := j) (by rwa [hs, Equiv.swap_apply_of_ne_of_ne hja hjb])
          fun k hk ↦ ?_, hs, Equiv.swap_apply_of_ne_of_ne hja hjb]
        rw [hs]
        rcases eq_or_ne k a with rfl | hka
        · rw [Equiv.swap_apply_left]
          refine hlt _ ?_
          rw [Fin.lt_def] at hk ⊢
          rw [Fin.ext_iff] at hjb
          omega
        rcases eq_or_ne k b with rfl | hkb
        · rw [Equiv.swap_apply_right]
          exact hlt _ (Fin.castSucc_lt_succ.trans hk)
        · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, hlt k hk]
  | last => exact absurd rfl hi

/-! ### Bonds along a normal -/

section Normal

variable {n : ℕ}

/-- The rotated vectors along a bond: `(r sᵢ)⁻¹ v = sᵢ (r⁻¹ v)`. -/
theorem inv_mul_wallReflection_right_smul (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2))
    (v : Fin (n + 1) → ℤ) :
    (r * (wallReflection i).right)⁻¹ • v = (wallReflection i).right • (r⁻¹ • v) := by
  rw [_root_.mul_inv_rev, mul_smul,
    inv_eq_of_mul_eq_one_right (wallReflection_right_mul_self i)]

/-- `⟨m, r e₀⟩ = (r⁻¹ m) 0`. -/
theorem dotProduct_smul_single_zero (m : Fin (n + 1) → ℤ) (r : SignedPerm (Fin (n + 1))) :
    m ⬝ᵥ (r • Pi.single 0 1) = (r⁻¹ • m) 0 := by
  rw [dotProduct_comm, SignedPerm.smul_dotProduct_eq_dotProduct_inv_smul, single_dotProduct,
    one_mul]

/-- **A bond along the normal is reflected by the mirror**: if `r⁻¹ m = ± nᵢ`, then
`r_m r = r sᵢ`. -/
theorem reflection_mul_eq_mul_wallReflection_right {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    {r : SignedPerm (Fin (n + 1))} {i : Fin (n + 2)} {σ : ℤˣ}
    (h : r⁻¹ • m = (σ : ℤ) • wallNormal i) :
    SignedPerm.reflection m hm * r = r * (wallReflection i).right := by
  have hs : (wallReflection i).right =
      SignedPerm.reflection (wallNormal i) (wallNormal_dotProduct_self_dvd i) := by
    rw [wallReflection_eq_mirrorReflection]
    rfl
  have hσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hm' : m = (σ : ℤ) • (r • wallNormal i) := by
    rw [smul_comm, ← h, smul_inv_smul]
  have hmm : m ⬝ᵥ m = wallNormal i ⬝ᵥ wallNormal i := by
    rw [hm', smul_dotProduct, dotProduct_smul, SignedPerm.dotProduct_smul_smul, smul_smul,
      smul_eq_mul, hσ, one_mul]
  refine SignedPerm.smul_injective fun v ↦ ?_
  rw [mul_smul, mul_smul, hs, SignedPerm.reflection_smul (R := ℤ),
    SignedPerm.reflection_smul (R := ℤ)]
  simp only [Int.cast_id]
  rw [hmm, smul_sub, smul_comm r, hm', smul_dotProduct, SignedPerm.dotProduct_smul_smul,
    smul_smul, smul_eq_mul]
  congr 2
  linear_combination (2 / (wallNormal i ⬝ᵥ wallNormal i) * (wallNormal i ⬝ᵥ v)) * hσ

/-- **The direction of a bond along the normal**: if `r⁻¹ m = σ nᵢ`, the bond of type `i` at `r`
has direction `-σ m̂`. -/
theorem bondDirection_eq_of_inv_smul_eq {m : Fin (n + 1) → ℤ} {r : SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)} {σ : ℤˣ} (h : r⁻¹ • m = (σ : ℤ) • wallNormal i) :
    bondDirection r i = -(((σ : ℤ) : ℝ) • unitNormal m) := by
  have hσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hn : wallNormal i = (σ : ℤ) • (r⁻¹ • m) := by rw [h, smul_smul, hσ, one_smul]
  have hmm : wallNormal i ⬝ᵥ wallNormal i = m ⬝ᵥ m := by
    rw [hn, smul_dotProduct, dotProduct_smul, SignedPerm.dotProduct_smul_smul, smul_smul,
      smul_eq_mul, hσ, one_mul]
  have hv : (r • fun μ ↦ (wallNormal i μ : ℝ)) = ((σ : ℤ) : ℝ) • fun μ ↦ (m μ : ℝ) := by
    rw [← intCast_smul, hn, smul_comm, smul_inv_smul]
    ext μ
    simp
  rw [bondDirection, unitNormal, hmm, hv, smul_comm]

end Normal

/-! ### The links of the bonds of type `n + 1` -/

section BondLink

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The link under a bond of type `n + 1`**: from `k` to `k + e ν` if the bond at `(k, r)` moves
along `+e ν` (`ν = r 0`), from `k - e ν` to `k` if it moves along `-e ν`. -/
noncomputable def bondLink (x : X × SignedPerm (Fin (n + 1))) : CubicalCell X (Fin (n + 1)) 1 :=
  if x.2.left (x.2.right 0) = 1 then linkEquiv (x.1, x.2.right 0)
  else linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0)

/-- The link under a bond is the cell of its coordinates `bondLinkCoord`
(`Model/ChamberDirac/Cluster`). -/
theorem bondLink_eq_linkEquiv_bondLinkCoord (x : X × SignedPerm (Fin (n + 1))) :
    bondLink p x = linkEquiv (bondLinkCoord p x) := by
  unfold bondLink bondLinkCoord
  split_ifs <;> rfl

theorem bondPhase_last_eq_zpow (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) :
    bondPhase p u x (Fin.last (n + 1)) =
      u (bondLink p x) ^ ((x.2.left (x.2.right 0) : ℤˣ) : ℤ) := by
  rw [bondPhase_last, bondLink]
  rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;> rw [h]
  · simp
  · simp [show (-1 : ℤˣ) ≠ 1 by decide]

/-- Along a bond of type `n + 1` the rotated vectors change sign in their coordinate `0`. -/
theorem inv_smul_chamberNeighbor_last_apply (x : X × SignedPerm (Fin (n + 1)))
    (v : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    ((chamberNeighbor p x (Fin.last (n + 1))).2⁻¹ • v) k =
      if k = 0 then -(x.2⁻¹ • v) k else (x.2⁻¹ • v) k := by
  rw [chamberNeighbor_snd, inv_mul_wallReflection_right_smul, wallReflection_last]
  simp only [SignedPerm.inl_smul, Pi.mulSingle_apply]
  split_ifs <;> simp

/-- A bond of type `n + 1` moves the photon site by `r e₀`. -/
theorem chamberNeighbor_last_fst_eq (x : X × SignedPerm (Fin (n + 1))) :
    (chamberNeighbor p x (Fin.last (n + 1))).1 = x.1 + p (x.2 • Pi.single 0 1) := by
  simp only [chamberNeighbor, chamberAct, translationPart_wallReflection, ↓reduceIte]

/-- `(r⁻¹ v) 0 = s v ν` with `ν = r 0` and `s = r.left ν` (so `r e₀ = s e ν`). -/
theorem inv_smul_apply_zero (r : SignedPerm (Fin (n + 1))) (v : Fin (n + 1) → ℤ) :
    (r⁻¹ • v) 0 = (r.left (r.right 0) : ℤ) * v (r.right 0) := by
  rw [SignedPerm.smul_apply, SignedPerm.inv_left_apply, SemidirectProduct.inv_right, inv_inv,
    Units.smul_def, smul_eq_mul]

/-- **The link under a bond of type `n + 1` starts at the photon site of its lower end.** -/
theorem bondLink_eq_linkEquiv (x : X × SignedPerm (Fin (n + 1))) :
    ∃ b : X, bondLink p x = linkEquiv (b, x.2.right 0) ∧
      (((x.2.left (x.2.right 0) : ℤˣ) : ℤ) = 1 ∧ b = x.1 ∨
        ((x.2.left (x.2.right 0) : ℤˣ) : ℤ) = -1 ∧
          b = (chamberNeighbor p x (Fin.last (n + 1))).1) := by
  rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h
  · exact ⟨x.1, by rw [bondLink, ite_eq_left h], .inl ⟨by rw [h]; rfl, rfl⟩⟩
  · refine ⟨(chamberNeighbor p x (Fin.last (n + 1))).1, ?_, .inr ⟨by rw [h]; rfl, rfl⟩⟩
    rw [bondLink, ite_eq_right (by rw [h]; decide), chamberNeighbor_last_fst, h]
    simp [sub_eq_add_neg]

end BondLink

/-- The value of a shifted residue: `(z + d).val = z.val + d mod N` for `-N ≤ d < N`. -/
theorem intCast_val_add_intCast {N : ℕ} [NeZero N] (z : ZMod N) {d : ℤ} (h₁ : -(N : ℤ) ≤ d)
    (h₂ : d < N) :
    ((z + (d : ZMod N)).val : ℤ) =
      if (z.val : ℤ) + d < 0 then z.val + d + N
      else if (N : ℤ) ≤ z.val + d then z.val + d - N else z.val + d := by
  have hz := z.val_lt
  have hcast : z + (d : ZMod N) = (((z.val : ℤ) + d : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_intCast]
  split_ifs with h₃ h₄
  · rw [← Int.add_emod_right _ (N : ℤ)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · have h₅ := Int.add_emod_right ((z.val : ℤ) + d - N) N
    rw [sub_add_cancel] at h₅
    rw [h₅]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ### The arithmetic of a bond of type `n + 1`

A bond of type `n + 1` joins a chamber site at height `a` and side `s` to one at height `a'` and
side `s'`, with `a' = a + E mod 2h`, `E = c w`, `c = 2 / ‖m‖² ∈ {1, 2}` and `w = (r⁻¹ m) 0`; the
link under it is at height `A ∈ {a, a'}` and moves the height by `D = ± E`. A site is upper iff
`0 < 2a + s < 2h` (`MirrorHeight.mem_upper_iff`). -/

/-- **The bonds of type `n + 1` inside the upper half lie over upper or boundary links.** -/
theorem lastBond_upper_arith {h a a' A : ℕ} {c D E w s s' : ℤ}
    (hc : c = 1 ∨ c = 2) (hch : c ≤ h) (ha : a < 2 * h)
    (hw : (w = 0 ∧ E = 0) ∨ (w = 1 ∧ E = c) ∨ (w = -1 ∧ E = -c))
    (ha' : (a' : ℤ) = if a + E < 0 then a + E + 2 * h
      else if 2 * (h : ℤ) ≤ a + E then a + E - 2 * h else a + E)
    (hs : (s' = s ∧ w = 0) ∨ (w ≠ 0 ∧ s = w ∧ s' = -w)) (hs1 : s = 1 ∨ s = -1)
    (hA : (A = a ∧ D = E) ∨ (A = a' ∧ D = -E))
    (hx : 0 < 2 * a + s ∧ 2 * a + s < 2 * h) (hy : 0 < 2 * a' + s' ∧ 2 * a' + s' < 2 * h) :
    (A : ℤ) ≤ h ∧ 0 ≤ (A : ℤ) + D ∧ (A : ℤ) + D ≤ h := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc with rfl | rfl <;> split_ifs at ha' <;> omega

/-- **The bonds of type `n + 1` leaving the upper half lie over cut links.** -/
theorem lastBond_cut_arith {h a a' A : ℕ} {c D E w s s' : ℤ}
    (hc : c = 1 ∨ c = 2) (hch : c ≤ h) (ha : a < 2 * h)
    (hw : (w = 0 ∧ E = 0) ∨ (w = 1 ∧ E = c) ∨ (w = -1 ∧ E = -c))
    (ha' : (a' : ℤ) = if a + E < 0 then a + E + 2 * h
      else if 2 * (h : ℤ) ≤ a + E then a + E - 2 * h else a + E)
    (hs : (s' = s ∧ w = 0) ∨ (w ≠ 0 ∧ s = w ∧ s' = -w))
    (hA : (A = a ∧ D = E) ∨ (A = a' ∧ D = -E))
    (hx : 0 < 2 * a + s ∧ 2 * a + s < 2 * h) (hy : ¬(0 < 2 * a' + s' ∧ 2 * a' + s' < 2 * h)) :
    ((A : ℤ) + D < 0 ∧ 0 < A) ∨ ((A : ℤ) < h ∧ (h : ℤ) < A + D) ∨
      ((A : ℤ) + D < h ∧ (h : ℤ) < A) ∨ (2 * (h : ℤ) < A + D) := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc with rfl | rfl <;> split_ifs at ha' <;> omega

/-- **The gauge carries the seam of a bond of type `n + 1` to its twist**: the product of the
gauges at its ends and of the seam over it is `t`, `-w` if it leaves the upper half, `w` if it
enters it and `1` otherwise. -/
theorem lastBond_gauge_arith {h a a' A : ℕ} {c D E w s s' t : ℤ}
    (hc : c = 1 ∨ c = 2) (hch : c ≤ h) (ha : a < 2 * h)
    (hw : (w = 0 ∧ E = 0) ∨ (w = 1 ∧ E = c) ∨ (w = -1 ∧ E = -c))
    (ha' : (a' : ℤ) = if a + E < 0 then a + E + 2 * h
      else if 2 * (h : ℤ) ≤ a + E then a + E - 2 * h else a + E)
    (hs : (s' = s ∧ w = 0) ∨ (w ≠ 0 ∧ s = w ∧ s' = -w))
    (hA : (A = a ∧ D = E) ∨ (A = a' ∧ D = -E))
    (htx : (0 < 2 * a + s ∧ 2 * a + s < 2 * h) →
      ¬(0 < 2 * a' + s' ∧ 2 * a' + s' < 2 * h) → t = -w)
    (hty : ¬(0 < 2 * a + s ∧ 2 * a + s < 2 * h) →
      (0 < 2 * a' + s' ∧ 2 * a' + s' < 2 * h) → t = w)
    (hteq : ((0 < 2 * a + s ∧ 2 * a + s < 2 * h) ↔
      (0 < 2 * a' + s' ∧ 2 * a' + s' < 2 * h)) → t = 1) :
    (if a = h ∧ s = 1 then -1 else 1) *
      (if ((A : ℤ) ≤ h ∧ (h : ℤ) < A + D) ∨ ((A : ℤ) + D ≤ h ∧ (h : ℤ) < A) ∨
          ((A : ℤ) + D ≤ -(h : ℤ) ∧ -(h : ℤ) < A) then -1 else 1) *
      (if a' = h ∧ s' = 1 then -1 else 1) = t := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : a' = a := by clear htx hty hteq; split_ifs at ha' <;> omega
    obtain rfl : s' = s := by clear htx hty hteq; omega
    obtain ⟨rfl, rfl⟩ : A = a' ∧ D = 0 := by clear htx hty hteq; omega
    obtain rfl := hteq Iff.rfl
    clear htx hty hteq
    split_ifs <;> omega
  · obtain ⟨rfl, rfl⟩ : s = 1 ∧ s' = -1 := by clear htx hty hteq; omega
    rw [ite_eq_right (by omega : ¬(a' = h ∧ (-1 : ℤ) = 1)), mul_one]
    by_cases hUx : 0 < 2 * (a : ℤ) + 1 ∧ 2 * (a : ℤ) + 1 < 2 * h <;>
      by_cases hUy : 0 < 2 * (a' : ℤ) + -1 ∧ 2 * (a' : ℤ) + -1 < 2 * h <;>
      [obtain rfl := hteq (iff_of_true hUx hUy); obtain rfl := htx hUx hUy;
        obtain rfl := hty hUx hUy; obtain rfl := hteq (iff_of_false hUx hUy)] <;>
      clear hs htx hty hteq <;> rcases hc with rfl | rfl <;> split_ifs at ha' <;>
      split_ifs <;> omega
  · obtain ⟨rfl, rfl⟩ : s = -1 ∧ s' = 1 := by clear htx hty hteq; omega
    rw [ite_eq_right (by omega : ¬(a = h ∧ (-1 : ℤ) = 1)), one_mul]
    by_cases hUx : 0 < 2 * (a : ℤ) + -1 ∧ 2 * (a : ℤ) + -1 < 2 * h <;>
      by_cases hUy : 0 < 2 * (a' : ℤ) + 1 ∧ 2 * (a' : ℤ) + 1 < 2 * h <;>
      [obtain rfl := hteq (iff_of_true hUx hUy); obtain rfl := htx hUx hUy;
        obtain rfl := hty hUx hUy; obtain rfl := hteq (iff_of_false hUx hUy)] <;>
      clear hs htx hty hteq <;> rcases hc with rfl | rfl <;> split_ifs at ha' <;>
      split_ifs <;> omega

/-! ### Chamber mirrors -/

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X]

/-- **A chamber mirror**: a split of the chamber sites, a split reflection of the photon cochains
along the same lattice reflection, a background link field and a gauge carrying its bond phases
to the adapted twist of the split, and the incidence of the bonds of type `n + 1` with the photon
cells: inside the upper half they lie over upper or boundary links, across the mirror over cut
links. -/
structure ChamberMirror (p : (Fin (n + 1) → ℤ) →+ X) where
  /-- The split of the chamber sites. -/
  split : ChamberSplit p
  /-- The split reflection of the photon cochains. -/
  photon : SplitReflection fun μ ↦ p (Pi.single μ 1)
  photon_eq : photon.toLatticeReflection = split.refl
  /-- The background link field: the adapted boundary character. -/
  seam : CubicalCell X (Fin (n + 1)) 1 → Circle
  /-- The gauge carrying the background to the adapted twist. -/
  gauge : X × SignedPerm (Fin (n + 1)) → Circle
  gauge_spec (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ((gauge x : ℂ))⁻¹ * (bondPhase p seam x i : ℂ) * (gauge (chamberNeighbor p x i) : ℂ) =
      (((split.twist x i : ℤˣ) : ℤ) : ℂ)
  bondLink_mem_upper {x : X × SignedPerm (Fin (n + 1))} :
    x ∈ split.upper → chamberNeighbor p x (Fin.last (n + 1)) ∈ split.upper →
      bondLink p x ∈ photon.upper 1 ∪ photon.toLatticeReflection.boundary 1
  bondLink_mem_cut {x : X × SignedPerm (Fin (n + 1))} :
    x ∈ split.upper → chamberNeighbor p x (Fin.last (n + 1)) ∉ split.upper →
      bondLink p x ∈ photon.toLatticeReflection.cut 1

/-! ### Height data -/

/-- **The height data of a mirror** ([M] Definition 2.2, Definition 4.2): a split reflection of
the photon cochains whose linear part is the orthogonal reflection in an integer normal `m`, a half
period `h ≥ 2 / ‖m‖²` and a height `φ : X → ℤ/2h` of the photon sites, affine with slope
`(2 / ‖m‖²) m`, such that the reflection is `x ↦ x - φ(x) m` and `h m` is a period. The upper and
boundary links are those whose heights lie in `[0, h]`; the links crossing a level `0` or `h`
are cut. -/
structure MirrorHeight (p : (Fin (n + 1) → ℤ) →+ X) where
  /-- The split reflection of the photon cochains. -/
  photon : SplitReflection fun μ ↦ p (Pi.single μ 1)
  /-- An integer normal of the mirror. -/
  normal : Fin (n + 1) → ℤ
  normal_dvd : normal ⬝ᵥ normal ∣ 2
  signedPerm_eq : photon.toLatticeReflection.signedPerm = SignedPerm.reflection normal normal_dvd
  /-- The half period of the heights. -/
  period : ℕ
  period_pos : 0 < period
  /-- The height of the photon sites. -/
  height : X → ZMod (2 * period)
  height_add (x : X) (v : Fin (n + 1) → ℤ) :
    height (x + p v) = height x + ((2 / (normal ⬝ᵥ normal) * (normal ⬝ᵥ v) : ℤ) : ZMod _)
  toFun_eq (x : X) : photon.toFun x = x - ((height x).val : ℤ) • p normal
  period_smul : (period : ℤ) • p normal = 0
  two_div_le : 2 / (normal ⬝ᵥ normal) ≤ (period : ℤ)
  link_mem_upper (x : X) (μ : Fin (n + 1)) : ((height x).val : ℤ) ≤ period →
    0 ≤ ((height x).val : ℤ) + 2 / (normal ⬝ᵥ normal) * normal μ →
    ((height x).val : ℤ) + 2 / (normal ⬝ᵥ normal) * normal μ ≤ period →
      linkEquiv (x, μ) ∈ photon.upper 1 ∪ photon.toLatticeReflection.boundary 1
  link_mem_cut (x : X) (μ : Fin (n + 1)) :
    (((height x).val : ℤ) + 2 / (normal ⬝ᵥ normal) * normal μ < 0 ∧ 0 < (height x).val) ∨
      (((height x).val : ℤ) < period ∧
        (period : ℤ) < (height x).val + 2 / (normal ⬝ᵥ normal) * normal μ) ∨
      (((height x).val : ℤ) + 2 / (normal ⬝ᵥ normal) * normal μ < period ∧
        (period : ℤ) < (height x).val) ∨
      (2 * (period : ℤ) < (height x).val + 2 / (normal ⬝ᵥ normal) * normal μ) →
      linkEquiv (x, μ) ∈ photon.toLatticeReflection.cut 1

namespace MirrorHeight

variable {p : (Fin (n + 1) → ℤ) →+ X} (H : MirrorHeight p)

/-- The **side** of a chamber site `(k, r)`: the sign of `⟨m, r v₀⟩`, the leading sign of
`r⁻¹ m`. -/
def side (x : X × SignedPerm (Fin (n + 1))) : ℤ :=
  leadSign (x.2⁻¹ • H.normal)

/-- **The upper chamber sites**: at height in `(0, h)`, or at height `0` on the positive side, or
at height `h` on the negative side. -/
def upper : Set (X × SignedPerm (Fin (n + 1))) :=
  {x | (0 < (H.height x.1).val ∧ (H.height x.1).val < H.period) ∨
    ((H.height x.1).val = 0 ∧ H.side x = 1) ∨ ((H.height x.1).val = H.period ∧ H.side x = -1)}

/-- The period `2h` of the heights is positive. -/
theorem neZero_two_mul_period : NeZero (2 * H.period) :=
  ⟨by have := H.period_pos; omega⟩

/-- The slope `c = 2 / ‖m‖²` of the heights satisfies `c ‖m‖² = 2`. -/
theorem two_div_mul_dotProduct_self :
    2 / (H.normal ⬝ᵥ H.normal) * (H.normal ⬝ᵥ H.normal) = 2 :=
  Int.ediv_mul_cancel H.normal_dvd

/-- `‖m‖² = 1` and `c = 2`, or `‖m‖² = 2` and `c = 1`. -/
theorem two_div_eq_or : (H.normal ⬝ᵥ H.normal = 1 ∧ 2 / (H.normal ⬝ᵥ H.normal) = 2) ∨
    (H.normal ⬝ᵥ H.normal = 2 ∧ 2 / (H.normal ⬝ᵥ H.normal) = 1) := by
  rcases dotProduct_self_eq_one_or_two H.normal_dvd with h | h <;> simp [h]

/-- The rotated normals `r⁻¹ m` have the squared length of `m`. -/
theorem inv_smul_normal_dotProduct_self_dvd (r : SignedPerm (Fin (n + 1))) :
    (r⁻¹ • H.normal) ⬝ᵥ (r⁻¹ • H.normal) ∣ 2 := by
  rw [SignedPerm.dotProduct_smul_smul]
  exact H.normal_dvd

/-- The side of a chamber site is `± 1`. -/
theorem side_eq_one_or (x : X × SignedPerm (Fin (n + 1))) : H.side x = 1 ∨ H.side x = -1 :=
  leadSign_eq_one_or (H.inv_smul_normal_dotProduct_self_dvd x.2)

/-- **The upper sites in integer coordinates**: `0 < 2 φ(k) + side < 2h`. -/
theorem mem_upper_iff (x : X × SignedPerm (Fin (n + 1))) :
    x ∈ H.upper ↔ 0 < 2 * ((H.height x.1).val : ℤ) + H.side x ∧
      2 * ((H.height x.1).val : ℤ) + H.side x < 2 * H.period := by
  have := H.side_eq_one_or x
  have := H.period_pos
  simp only [upper, Set.mem_ofPred_eq]
  omega

/-- The slope `c = 2 / ‖m‖²` is `1` or `2`. -/
theorem two_div_eq_one_or_two :
    2 / (H.normal ⬝ᵥ H.normal) = 1 ∨ 2 / (H.normal ⬝ᵥ H.normal) = 2 := by
  rcases H.two_div_eq_or with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]

/-- The height step `c w₀` of a bond of type `n + 1`, `w₀ = (r⁻¹ m) 0 ∈ {0, ± 1}`. -/
theorem two_div_mul_cases (r : SignedPerm (Fin (n + 1))) :
    ((r⁻¹ • H.normal) 0 = 0 ∧ 2 / (H.normal ⬝ᵥ H.normal) * (r⁻¹ • H.normal) 0 = 0) ∨
      ((r⁻¹ • H.normal) 0 = 1 ∧
        2 / (H.normal ⬝ᵥ H.normal) * (r⁻¹ • H.normal) 0 = 2 / (H.normal ⬝ᵥ H.normal)) ∨
      ((r⁻¹ • H.normal) 0 = -1 ∧
        2 / (H.normal ⬝ᵥ H.normal) * (r⁻¹ • H.normal) 0 = -(2 / (H.normal ⬝ᵥ H.normal))) := by
  rcases coord_eq_of_dotProduct_self_dvd (H.inv_smul_normal_dotProduct_self_dvd r) 0 with
    h | h | h <;> simp [h]

/-- The reflection reverses the heights: `φ (θ k) = -φ k`. -/
theorem height_toFun (k : X) : H.height (H.photon.toFun k) = -H.height k := by
  have := H.neZero_two_mul_period
  have hc := H.two_div_mul_dotProduct_self
  rw [H.toFun_eq, sub_eq_add_neg, ← map_zsmul, ← map_neg, H.height_add, dotProduct_neg,
    dotProduct_smul, smul_eq_mul]
  have h : 2 / (H.normal ⬝ᵥ H.normal) * -(((H.height k).val : ℤ) * (H.normal ⬝ᵥ H.normal)) =
      -2 * ((H.height k).val : ℤ) := by
    linear_combination (-((H.height k).val : ℤ)) * hc
  rw [h]
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

/-- The reflection reverses the rotated normals. -/
theorem inv_smul_chamberReflect (x : X × SignedPerm (Fin (n + 1))) :
    (chamberReflect H.photon.toLatticeReflection x).2⁻¹ • H.normal = -(x.2⁻¹ • H.normal) := by
  have hR : H.photon.toLatticeReflection.signedPerm⁻¹ = H.photon.toLatticeReflection.signedPerm :=
    inv_eq_of_mul_eq_one_right (LatticeReflection.signedPerm_mul_self _)
  have hRm : H.photon.toLatticeReflection.signedPerm • H.normal = -H.normal := by
    rw [H.signedPerm_eq, SignedPerm.reflection_smul (R := ℤ)]
    simp only [Int.cast_id]
    rw [H.two_div_mul_dotProduct_self, two_smul]
    abel
  rw [chamberReflect_snd, _root_.mul_inv_rev, mul_smul, hR, hRm, smul_neg]

theorem chamberReflect_mem_upper_iff (x : X × SignedPerm (Fin (n + 1))) :
    chamberReflect H.photon.toLatticeReflection x ∈ H.upper ↔ x ∉ H.upper := by
  have := H.neZero_two_mul_period
  have hs : H.side (chamberReflect H.photon.toLatticeReflection x) = -H.side x := by
    rw [side, side, H.inv_smul_chamberReflect, leadSign_neg]
  have hv : (H.height (chamberReflect H.photon.toLatticeReflection x).1).val =
      if (H.height x.1).val = 0 then 0 else 2 * H.period - (H.height x.1).val := by
    rw [chamberReflect_fst, H.height_toFun, ZMod.neg_val]
    exact if_congr (ZMod.val_eq_zero _).symm rfl rfl
  have hlt := (H.height x.1).val_lt
  have hpos := H.period_pos
  have h1 := H.side_eq_one_or x
  simp only [upper, Set.mem_ofPred_eq, hs, hv]
  split_ifs <;> omega

/-- **The sides along a bond of type `n + 1`**: unchanged if `w₀ = (r⁻¹ m) 0` vanishes, and
`w₀`, `-w₀` at the two ends otherwise. -/
theorem side_chamberNeighbor_last (x : X × SignedPerm (Fin (n + 1))) :
    (H.side (chamberNeighbor p x (Fin.last (n + 1))) = H.side x ∧
        (x.2⁻¹ • H.normal) 0 = 0) ∨
      ((x.2⁻¹ • H.normal) 0 ≠ 0 ∧ H.side x = (x.2⁻¹ • H.normal) 0 ∧
        H.side (chamberNeighbor p x (Fin.last (n + 1))) = -(x.2⁻¹ • H.normal) 0) := by
  have happ := inv_smul_chamberNeighbor_last_apply p x H.normal
  by_cases h0 : (x.2⁻¹ • H.normal) 0 = 0
  · refine .inl ⟨?_, h0⟩
    rw [side, side]
    congr 1
    ext k
    rw [happ]
    split_ifs with hk
    · rw [hk, h0, neg_zero]
    · rfl
  · refine .inr ⟨h0, leadSign_eq_of h0 fun k hk ↦ absurd hk (Fin.not_lt_zero k), ?_⟩
    rw [side, leadSign_eq_of (j := 0) (by rw [happ, ite_eq_left rfl]; exact neg_ne_zero.2 h0)
      fun k hk ↦ absurd hk (Fin.not_lt_zero k), happ, ite_eq_left rfl]

/-- A bond of type `n + 1` moves the height by `c w₀`. -/
theorem height_chamberNeighbor_last (x : X × SignedPerm (Fin (n + 1))) :
    H.height (chamberNeighbor p x (Fin.last (n + 1))).1 =
      H.height x.1 + ((2 / (H.normal ⬝ᵥ H.normal) * (x.2⁻¹ • H.normal) 0 : ℤ) : ZMod _) := by
  rw [chamberNeighbor_last_fst_eq, H.height_add, dotProduct_smul_single_zero]

/-- `|c v| ≤ c` for `v ∈ {0, ± 1}`. -/
theorem two_div_mul_bounds {v : ℤ} (hv : v = 0 ∨ v = 1 ∨ v = -1) :
    -(2 / (H.normal ⬝ᵥ H.normal)) ≤ 2 / (H.normal ⬝ᵥ H.normal) * v ∧
      2 / (H.normal ⬝ᵥ H.normal) * v ≤ 2 / (H.normal ⬝ᵥ H.normal) := by
  rcases H.two_div_eq_or with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> omega

/-- **The heights along a bond of type `n + 1`**, in integer coordinates. -/
theorem val_height_chamberNeighbor_last (x : X × SignedPerm (Fin (n + 1))) :
    ((H.height (chamberNeighbor p x (Fin.last (n + 1))).1).val : ℤ) =
      if ((H.height x.1).val : ℤ) + 2 / (H.normal ⬝ᵥ H.normal) * (x.2⁻¹ • H.normal) 0 < 0 then
        (H.height x.1).val + 2 / (H.normal ⬝ᵥ H.normal) * (x.2⁻¹ • H.normal) 0 + 2 * H.period
      else if 2 * (H.period : ℤ) ≤
          (H.height x.1).val + 2 / (H.normal ⬝ᵥ H.normal) * (x.2⁻¹ • H.normal) 0 then
        (H.height x.1).val + 2 / (H.normal ⬝ᵥ H.normal) * (x.2⁻¹ • H.normal) 0 - 2 * H.period
      else (H.height x.1).val + 2 / (H.normal ⬝ᵥ H.normal) * (x.2⁻¹ • H.normal) 0 := by
  have := H.neZero_two_mul_period
  have hb := H.two_div_mul_bounds
    (coord_eq_of_dotProduct_self_dvd (H.inv_smul_normal_dotProduct_self_dvd x.2) 0)
  have hle := H.two_div_le
  have hpos := H.period_pos
  rw [H.height_chamberNeighbor_last, intCast_val_add_intCast _ (by push_cast; omega)
    (by push_cast; omega)]
  push_cast
  rfl

/-- **The link under a bond of type `n + 1`** starts at the height of the lower end and moves the
height by `(2 / ‖m‖²) m ν = ± (2 / ‖m‖²) w₀`. -/
theorem height_bondLink (x : X × SignedPerm (Fin (n + 1))) :
    ∃ b : X, bondLink p x = linkEquiv (b, x.2.right 0) ∧
      ((H.height b).val = (H.height x.1).val ∧
          2 / (H.normal ⬝ᵥ H.normal) * H.normal (x.2.right 0) =
            2 / (H.normal ⬝ᵥ H.normal) * (x.2⁻¹ • H.normal) 0 ∨
        (H.height b).val = (H.height (chamberNeighbor p x (Fin.last (n + 1))).1).val ∧
          2 / (H.normal ⬝ᵥ H.normal) * H.normal (x.2.right 0) =
            -(2 / (H.normal ⬝ᵥ H.normal) * (x.2⁻¹ • H.normal) 0)) := by
  obtain ⟨b, hbl, hb⟩ := bondLink_eq_linkEquiv p x
  refine ⟨b, hbl, ?_⟩
  rw [inv_smul_apply_zero]
  rcases hb with ⟨hε, rfl⟩ | ⟨hε, rfl⟩
  · exact .inl ⟨rfl, by rw [hε, one_mul]⟩
  · exact .inr ⟨rfl, by rw [hε]; ring⟩

/-- **The crossing bonds lie along the normal** ([M] Lemma 4.3): a bond of type `i` from an upper
site `(k, r)` to a site that is not upper has `r⁻¹ m = σ nᵢ`, `σ = ± 1`, and lies over the photon
link from `k` to `θ k`. -/
theorem exists_crossing {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∈ H.upper) (hi : chamberNeighbor p x i ∉ H.upper) :
    ∃ σ : ℤˣ, x.2⁻¹ • H.normal = (σ : ℤ) • wallNormal i ∧
      H.photon.toFun x.1 = (chamberNeighbor p x i).1 := by
  have := H.neZero_two_mul_period
  have hpos := H.period_pos
  have hw := H.inv_smul_normal_dotProduct_self_dvd x.2
  by_cases hil : i = Fin.last (n + 1)
  · subst hil
    have hsides := H.side_chamberNeighbor_last x
    have hval := H.val_height_chamberNeighbor_last x
    have hc := H.two_div_eq_or
    have hle := H.two_div_le
    have hlt := (H.height x.1).val_lt
    have h1 := H.side_eq_one_or x
    have h2 := H.side_eq_one_or (chamberNeighbor p x (Fin.last (n + 1)))
    have hw0 := coord_eq_of_dotProduct_self_dvd hw 0
    simp only [upper, Set.mem_ofPred_eq] at hx hi
    generalize hw0d : (x.2⁻¹ • H.normal) 0 = w0 at hsides hval hw0
    have key : H.normal ⬝ᵥ H.normal = 1 ∧ w0 ≠ 0 ∧
        (((H.height x.1).val : ℤ) + w0 = 0 ∨ ((H.height x.1).val : ℤ) + w0 = H.period) := by
      rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> rw [hc2] at hval hle <;>
        rcases hw0 with rfl | rfl | rfl <;> omega
    obtain ⟨hmm, hw0ne, hsum⟩ := key
    have hw1 : (x.2⁻¹ • H.normal) ⬝ᵥ (x.2⁻¹ • H.normal) = 1 := by
      rw [SignedPerm.dotProduct_smul_smul]
      exact hmm
    have hz := SignedPerm.mul_self_eq_one_and_eq_zero_of_dotProduct_self_eq_one hw1 (i := 0)
      (by rw [hw0d]; exact hw0ne)
    rw [hw0d] at hz
    have hweq : x.2⁻¹ • H.normal = w0 • Pi.single 0 1 := by
      ext k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [hw0d]
      · simp [hk, hz.2 k hk]
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (σ : ℤ) = -w0 := by
      rcases hw0 with h | h | h
      · exact absurd h hw0ne
      · exact ⟨-1, by rw [h]; rfl⟩
      · exact ⟨1, by rw [h]; rfl⟩
    refine ⟨σ, ?_, ?_⟩
    · rw [hweq, hσ, wallNormal_last]
      ext k
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · simp [hk]
    · have h3 : x.2 • (x.2⁻¹ • H.normal) = H.normal := smul_inv_smul _ _
      rw [hweq] at h3
      have hre : x.2 • (Pi.single 0 1 : Fin (n + 1) → ℤ) = w0 • H.normal := by
        rw [← h3, smul_comm x.2 w0, smul_smul, hz.1, one_smul]
      rw [H.toFun_eq, chamberNeighbor_last_fst_eq, hre, map_zsmul]
      have h4 : (((H.height x.1).val : ℤ) + w0) • p H.normal = 0 := by
        rcases hsum with h | h
        · rw [h, zero_smul]
        · rw [h]
          exact H.period_smul
      rw [add_smul] at h4
      rw [eq_neg_of_add_eq_zero_right h4, sub_eq_add_neg]
  · have hfst := chamberNeighbor_fst_of_ne p x hil
    have hsy : H.side (chamberNeighbor p x i) =
        leadSign ((wallReflection i).right • (x.2⁻¹ • H.normal)) := by
      rw [side, chamberNeighbor_snd, inv_mul_wallReflection_right_smul]
    have h1 := H.side_eq_one_or x
    have h2 := H.side_eq_one_or (chamberNeighbor p x i)
    simp only [upper, Set.mem_ofPred_eq, hfst] at hx hi
    have key : H.side (chamberNeighbor p x i) ≠ H.side x ∧
        ((H.height x.1).val = 0 ∨ (H.height x.1).val = H.period) := by
      omega
    have hw' := eq_leadSign_smul_wallNormal hw hil (by rw [← hsy]; exact key.1)
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (σ : ℤ) = H.side x := by
      rcases h1 with h | h
      · exact ⟨1, h.symm⟩
      · exact ⟨-1, h.symm⟩
    refine ⟨σ, by rw [hσ]; exact hw', ?_⟩
    rw [H.toFun_eq, hfst]
    rcases key.2 with h | h
    · rw [h]
      simp
    · rw [h, H.period_smul, sub_zero]

theorem chamberNeighbor_eq_chamberReflect {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∈ H.upper) (hi : chamberNeighbor p x i ∉ H.upper) :
    chamberNeighbor p x i = chamberReflect H.photon.toLatticeReflection x := by
  obtain ⟨σ, hσ, hk⟩ := H.exists_crossing hx hi
  refine Prod.ext hk.symm ?_
  rw [chamberNeighbor_snd, chamberReflect_snd, H.signedPerm_eq,
    reflection_mul_eq_mul_wallReflection_right H.normal_dvd hσ]

theorem bondDirection_crossing {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∈ H.upper) (hi : chamberNeighbor p x i ∉ H.upper) :
    bondDirection x.2 i = unitNormal H.normal ∨ bondDirection x.2 i = -unitNormal H.normal := by
  obtain ⟨σ, hσ, -⟩ := H.exists_crossing hx hi
  rw [bondDirection_eq_of_inv_smul_eq hσ]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact .inr (by simp)
  · exact .inl (by simp)

/-- **The chamber split of the height data.** -/
def toChamberSplit : ChamberSplit p where
  refl := H.photon.toLatticeReflection
  normal := H.normal
  normal_dvd := H.normal_dvd
  signedPerm_eq := H.signedPerm_eq
  upper := H.upper
  chamberReflect_mem_upper_iff := H.chamberReflect_mem_upper_iff
  chamberNeighbor_eq_chamberReflect := H.chamberNeighbor_eq_chamberReflect
  bondDirection_crossing := H.bondDirection_crossing

open Classical in
/-- **The seam**: `-1` on the photon links crossing the level `h + 1/2` of the heights. -/
noncomputable def seam (b : CubicalCell X (Fin (n + 1)) 1) : Circle :=
  if (((H.height b.site).val : ℤ) ≤ H.period ∧ (H.period : ℤ) < (H.height b.site).val +
        2 / (H.normal ⬝ᵥ H.normal) * H.normal (linkEquiv.symm b).2) ∨
      (((H.height b.site).val : ℤ) + 2 / (H.normal ⬝ᵥ H.normal) * H.normal (linkEquiv.symm b).2 ≤
        H.period ∧ (H.period : ℤ) < (H.height b.site).val) ∨
      (((H.height b.site).val : ℤ) + 2 / (H.normal ⬝ᵥ H.normal) * H.normal (linkEquiv.symm b).2 ≤
        -(H.period : ℤ) ∧ -(H.period : ℤ) < (H.height b.site).val)
  then -1 else 1

open Classical in
/-- **The gauge**: `-1` on the chamber sites at height `h` on the positive side. -/
noncomputable def gauge (x : X × SignedPerm (Fin (n + 1))) : Circle :=
  if (H.height x.1).val = H.period ∧ H.side x = 1 then -1 else 1

/-- The seam on the link `b → b + e μ`, from the heights. -/
theorem seam_linkEquiv (b : X) (μ : Fin (n + 1)) :
    (H.seam (linkEquiv (b, μ)) : ℂ) =
      ((if (((H.height b).val : ℤ) ≤ H.period ∧ (H.period : ℤ) < (H.height b).val +
            2 / (H.normal ⬝ᵥ H.normal) * H.normal μ) ∨
          (((H.height b).val : ℤ) + 2 / (H.normal ⬝ᵥ H.normal) * H.normal μ ≤ H.period ∧
            (H.period : ℤ) < (H.height b).val) ∨
          (((H.height b).val : ℤ) + 2 / (H.normal ⬝ᵥ H.normal) * H.normal μ ≤ -(H.period : ℤ) ∧
            -(H.period : ℤ) < (H.height b).val)
        then -1 else 1 : ℤ) : ℂ) := by
  have hs : (linkEquiv (b, μ) : CubicalCell X (Fin (n + 1)) 1).site = b := rfl
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs]
  split_ifs <;> simp

/-- The seam is `± 1`, so it is its own inverse. -/
theorem seam_zpow (c : CubicalCell X (Fin (n + 1)) 1) (ε : ℤˣ) :
    H.seam c ^ (ε : ℤ) = H.seam c := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · rw [seam]
    split_ifs <;> simp

/-- The gauge as an integer `± 1`. -/
theorem coe_gauge (x : X × SignedPerm (Fin (n + 1))) :
    (H.gauge x : ℂ) =
      ((if (H.height x.1).val = H.period ∧ H.side x = 1 then -1 else 1 : ℤ) : ℂ) := by
  rw [gauge]
  split_ifs <;> simp

/-- The gauge is `± 1`, so it is its own inverse. -/
theorem coe_gauge_inv (x : X × SignedPerm (Fin (n + 1))) :
    ((H.gauge x : ℂ))⁻¹ = (H.gauge x : ℂ) := by
  rw [gauge]
  split_ifs <;> simp

/-- The crossing sign of a bond along the normal, `r⁻¹ m = σ nᵢ`, is `σ`. -/
theorem crossSign_eq {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)} {σ : ℤˣ}
    (h : x.2⁻¹ • H.normal = (σ : ℤ) • wallNormal i) : H.toChamberSplit.crossSign x i = σ := by
  have hne : unitNormal H.normal ≠ -unitNormal H.normal := H.toChamberSplit.unitNormal_ne_neg
  rw [ChamberSplit.crossSign]
  change (if bondDirection x.2 i = unitNormal H.normal then -1 else 1) = σ
  rw [bondDirection_eq_of_inv_smul_eq h]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [ite_eq_right (by simpa using hne.symm)]
  · simp

/-- The twist of a bond leaving the upper half is its crossing sign `σ`, `r⁻¹ m = σ nᵢ`. -/
theorem twist_eq_of_mem_of_not_mem {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∈ H.upper) (hy : chamberNeighbor p x i ∉ H.upper) :
    ∃ σ : ℤˣ, x.2⁻¹ • H.normal = (σ : ℤ) • wallNormal i ∧ H.toChamberSplit.twist x i = σ := by
  obtain ⟨σ, hσ, -⟩ := H.exists_crossing hx hy
  exact ⟨σ, hσ, by rw [H.toChamberSplit.twist_of_mem_of_not_mem hx hy, H.crossSign_eq hσ]⟩

/-- The twist of a bond entering the upper half is the crossing sign `σ` of its upper end. -/
theorem twist_eq_of_not_mem_of_mem {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hx : x ∉ H.upper) (hy : chamberNeighbor p x i ∈ H.upper) :
    ∃ σ : ℤˣ, (chamberNeighbor p x i).2⁻¹ • H.normal = (σ : ℤ) • wallNormal i ∧
      H.toChamberSplit.twist x i = σ := by
  have hx' : chamberNeighbor p (chamberNeighbor p x i) i ∉ H.upper := by
    rwa [chamberNeighbor_chamberNeighbor]
  obtain ⟨σ, hσ, -⟩ := H.exists_crossing hy hx'
  exact ⟨σ, hσ, by rw [H.toChamberSplit.twist_of_not_mem_of_mem hx hy, H.crossSign_eq hσ]⟩

/-- The twist of a bond inside a half is `1`. -/
theorem twist_eq_one {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (h : x ∈ H.upper ↔ chamberNeighbor p x i ∈ H.upper) : H.toChamberSplit.twist x i = 1 := by
  by_cases hx : x ∈ H.upper
  · exact H.toChamberSplit.twist_of_mem_of_mem hx (h.1 hx)
  · exact H.toChamberSplit.twist_of_not_mem_of_not_mem hx (fun hy ↦ hx (h.2 hy))

/-- **The twist of a bond of type `≠ n + 1`**: the side of its upper end if it crosses. -/
theorem twist_spec_of_ne {x : X × SignedPerm (Fin (n + 1))} {i : Fin (n + 2)}
    (hi : i ≠ Fin.last (n + 1)) :
    (x ∈ H.upper → chamberNeighbor p x i ∉ H.upper →
        ((H.toChamberSplit.twist x i : ℤˣ) : ℤ) = H.side x) ∧
      (x ∉ H.upper → chamberNeighbor p x i ∈ H.upper →
        ((H.toChamberSplit.twist x i : ℤˣ) : ℤ) = H.side (chamberNeighbor p x i)) ∧
      ((x ∈ H.upper ↔ chamberNeighbor p x i ∈ H.upper) →
        ((H.toChamberSplit.twist x i : ℤˣ) : ℤ) = 1) := by
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun h ↦ by rw [H.twist_eq_one h]; rfl⟩
  · obtain ⟨σ, hσ, ht⟩ := H.twist_eq_of_mem_of_not_mem hx hy
    rw [ht, side, hσ, leadSign_units_smul, leadSign_wallNormal hi, mul_one]
  · obtain ⟨σ, hσ, ht⟩ := H.twist_eq_of_not_mem_of_mem hx hy
    rw [ht, side, hσ, leadSign_units_smul, leadSign_wallNormal hi, mul_one]

/-- **The twist of a bond of type `n + 1`**: `-w₀` if it leaves the upper half, `w₀` if it enters
it, `w₀ = (r⁻¹ m) 0`. -/
theorem twist_spec_last (x : X × SignedPerm (Fin (n + 1))) :
    (x ∈ H.upper → chamberNeighbor p x (Fin.last (n + 1)) ∉ H.upper →
        ((H.toChamberSplit.twist x (Fin.last (n + 1)) : ℤˣ) : ℤ) = -(x.2⁻¹ • H.normal) 0) ∧
      (x ∉ H.upper → chamberNeighbor p x (Fin.last (n + 1)) ∈ H.upper →
        ((H.toChamberSplit.twist x (Fin.last (n + 1)) : ℤˣ) : ℤ) = (x.2⁻¹ • H.normal) 0) ∧
      ((x ∈ H.upper ↔ chamberNeighbor p x (Fin.last (n + 1)) ∈ H.upper) →
        ((H.toChamberSplit.twist x (Fin.last (n + 1)) : ℤˣ) : ℤ) = 1) := by
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun h ↦ by rw [H.twist_eq_one h]; rfl⟩
  · obtain ⟨σ, hσ, ht⟩ := H.twist_eq_of_mem_of_not_mem hx hy
    rw [ht, hσ, wallNormal_last]
    simp
  · obtain ⟨σ, hσ, ht⟩ := H.twist_eq_of_not_mem_of_mem hx hy
    have h0 := congrFun hσ 0
    rw [inv_smul_chamberNeighbor_last_apply, ite_eq_left rfl, wallNormal_last] at h0
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_neg, mul_one] at h0
    rw [ht]
    linarith

/-- **The gauge carries the seam to the adapted twist** ([M] Definition 4.2, (4.1)). -/
theorem gauge_spec (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ((H.gauge x : ℂ))⁻¹ * (bondPhase p H.seam x i : ℂ) * (H.gauge (chamberNeighbor p x i) : ℂ) =
      (((H.toChamberSplit.twist x i : ℤˣ) : ℤ) : ℂ) := by
  have := H.neZero_two_mul_period
  have hpos := H.period_pos
  have h1 := H.side_eq_one_or x
  have h2 := H.side_eq_one_or (chamberNeighbor p x i)
  rw [coe_gauge_inv, coe_gauge, coe_gauge]
  by_cases hil : i = Fin.last (n + 1)
  · subst hil
    obtain ⟨htx, hty, hteq⟩ := H.twist_spec_last x
    obtain ⟨b, hbl, hb⟩ := H.height_bondLink x
    rw [bondPhase_last_eq_zpow, H.seam_zpow, hbl, H.seam_linkEquiv, ← Int.cast_mul,
      ← Int.cast_mul, Int.cast_inj]
    simp only [H.mem_upper_iff] at htx hty hteq
    exact lastBond_gauge_arith H.two_div_eq_one_or_two H.two_div_le (H.height x.1).val_lt
      (H.two_div_mul_cases x.2) (H.val_height_chamberNeighbor_last x)
      (H.side_chamberNeighbor_last x) hb htx hty hteq
  · have hfst := chamberNeighbor_fst_of_ne p x hil
    obtain ⟨htx, hty, hteq⟩ := H.twist_spec_of_ne (x := x) hil
    rw [show bondPhase p H.seam x i = 1 by simp [bondPhase, hil], Circle.coe_one, mul_one,
      ← Int.cast_mul, Int.cast_inj]
    simp only [upper, Set.mem_ofPred_eq, hfst] at htx hty hteq ⊢
    split_ifs <;> omega

theorem bondLink_mem_upper {x : X × SignedPerm (Fin (n + 1))} (hx : x ∈ H.upper)
    (hy : chamberNeighbor p x (Fin.last (n + 1)) ∈ H.upper) :
    bondLink p x ∈ H.photon.upper 1 ∪ H.photon.toLatticeReflection.boundary 1 := by
  have := H.neZero_two_mul_period
  obtain ⟨b, hbl, hb⟩ := H.height_bondLink x
  rw [H.mem_upper_iff] at hx hy
  obtain ⟨h₁, h₂, h₃⟩ := lastBond_upper_arith H.two_div_eq_one_or_two H.two_div_le
    (H.height x.1).val_lt (H.two_div_mul_cases x.2) (H.val_height_chamberNeighbor_last x)
    (H.side_chamberNeighbor_last x) (H.side_eq_one_or x) hb hx hy
  rw [hbl]
  exact H.link_mem_upper b _ h₁ h₂ h₃

theorem bondLink_mem_cut {x : X × SignedPerm (Fin (n + 1))} (hx : x ∈ H.upper)
    (hy : chamberNeighbor p x (Fin.last (n + 1)) ∉ H.upper) :
    bondLink p x ∈ H.photon.toLatticeReflection.cut 1 := by
  have := H.neZero_two_mul_period
  obtain ⟨b, hbl, hb⟩ := H.height_bondLink x
  rw [H.mem_upper_iff] at hx hy
  rw [hbl]
  exact H.link_mem_cut b _ (lastBond_cut_arith H.two_div_eq_one_or_two H.two_div_le
    (H.height x.1).val_lt (H.two_div_mul_cases x.2) (H.val_height_chamberNeighbor_last x)
    (H.side_chamberNeighbor_last x) hb hx hy)

/-- **The chamber mirror of the height data.** -/
noncomputable def toChamberMirror : ChamberMirror p where
  split := H.toChamberSplit
  photon := H.photon
  photon_eq := rfl
  seam := H.seam
  gauge := H.gauge
  gauge_spec := H.gauge_spec
  bondLink_mem_upper := H.bondLink_mem_upper
  bondLink_mem_cut := H.bondLink_mem_cut

@[simp]
theorem toChamberMirror_split : H.toChamberMirror.split = H.toChamberSplit :=
  rfl

@[simp]
theorem toChamberMirror_photon : H.toChamberMirror.photon = H.photon :=
  rfl

@[simp]
theorem toChamberMirror_seam : H.toChamberMirror.seam = H.seam :=
  rfl

@[simp]
theorem toChamberSplit_refl : H.toChamberSplit.refl = H.photon.toLatticeReflection :=
  rfl

end MirrorHeight

end AffineSignedPerm
