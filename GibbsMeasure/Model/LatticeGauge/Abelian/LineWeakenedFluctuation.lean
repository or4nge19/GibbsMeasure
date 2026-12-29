/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakened
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCovariance
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceBasis

/-!
# The weakened covariance root and the weakened fluctuation field

The second weakened family of MBM1 §5 and the fluctuation field of the domain theorem (MBM1
(photon-domain-preservation)), for one block step of odd side `L` on the unit torus `(ℤ/L N)^ι`,
with parameter cubes of half-side `L M` (unit lattice), corners `c ∈ (ℤ/K)^ι`, `N = M K`.

The root is indexed by the orthonormal basis `{Υ} = {e_i^y} ∪ {δ_b}` of `V_k` (`sliceBasis`, MBM1
§3.2), as in MBM1 (photon-weakened-definitions) and NLM1 eq:rgnl-weakened-photon.

* **The sites and points of a basis vector** `St(Υ)`, `Pt(Υ)` (`sliceBasisSites`,
  `sliceBasisPoints`): the `L`-block of `e_i^y` and its centre, the two ends of `δ_b`; the sites
  lie in a window of `L + 1` sites per direction (`exists_window_sliceBasisSites`), so within
  `d L` of each other, and a basis vector is supported on links with base site in `St(Υ)`
  (`site_mem_sliceBasisSites_of_ne_zero`). Rows and columns of the basis are summable
  (`sum_abs_sliceBasis_le`, `sum_abs_sliceBasis_apply_le`).
* **The parameters of a root entry** `P''(Υ, Υ') = Cub_{LM}(St Υ ∪ St Υ' ∪ ⋃ Pth(p, p'))`
  (`rootParams`): if the points are within `D` and `M ≥ 2`, there are at most
  `n_R (1 + D / (L M))` of them, `n_R = 3^d (4 d + 2)` (`card_rootParams_le`; a window of `L + 1`
  sites meets at most `3^d` cubes of half-side `L M`, `card_paramCubesMeeting_le_of_window`).
* **The weakened root** `C^{1/2}(s)(Υ, Υ') = C^{1/2}(Υ, Υ') ∏_{a ∈ P''(Υ, Υ')} s_a`
  (`weakenedSliceCovarianceRoot`), `C^{1/2}(Υ, Υ') = (Eᵀ C_k^{1/2} E)(Υ, Υ')`, which is MBM1's
  `C_k^{1/2}`: the positive square root of `C_k = Δ̃_k⁻¹`, `Δ̃_k = Eᵀ Δ̃ E` the form on the
  coordinates (`sliceCovarianceRoot_conj_sliceBasis_eq_sqrt_inv`, MBM1.tex:781–785). At `s = 1`
  the weakened root is the covariance root in the basis (`weakenedSliceCovarianceRoot_one`); on
  the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`, `n_R log R ≤ γ L M / 2`, it decays at half the rate in the
  distance of the sites with the loss `R^{n_R}`, uniformly in the level and the torus
  (`exists_norm_weakenedSliceCovarianceRoot_le`; MBM1 (photon-weakened-root-decay)), and maps
  bounded coordinates to coordinates of size `O(R^{n_R})`
  (`exists_norm_weakenedSliceCovarianceRoot_mulVec_le`).
* **Sup bounds** (the kernel sums of MBM1 §6): a kernel decaying like `A e^{-γ d(x, ·)}` maps
  `‖v‖_∞ ≤ V` to at most `A d T(γ) V`, `T` the torus exponential sum
  (`norm_sum_mul_le_of_exp`). Hence the weakened minimiser, its first differences and its Hölder
  differences map bounded coarse fields to fine fields of size `O(n⁻¹ R^{n_P})`
  (`exists_norm_weakenedLineMinimizer_mulVec_le`), the basis maps bounded coordinates to fields
  of size `(#κ + 1) ‖ζ‖_∞` (`norm_sliceBasis_map_mulVec_le`), and the slice coordinate is bounded
  on the sup norm (`exists_norm_sliceCoordinate_mulVec_le`).
* **The diagonal family at level zero** `H_0(s)(b, b') = δ_{b b'} ∏_{a ∋ b} s_a`
  (`weakenedDiagonal`): the identity at `s = 1` (`weakenedDiagonal_one`), at most `R^{3^d}` on the
  diagonal (`norm_weakenedDiagonal_apply_le`; MBM1 (photon-weakened-level-zero)). It is the row
  factor of the fluctuation field at side `n = 1` (level zero), where the minimiser is the
  relabelling of the torus (`lineLandauMinimizer_one_one`, `weakenedFluctuation_one_side`).
* **The weakened fluctuation field** `𝒵(s, s') = H(s) C C^{1/2}(s')` (`weakenedFluctuation`),
  `C = C_link E` the photon coordinate map, acting on the basis coordinates `ζ` (NLM1
  eq:rgnl-weakened-photon); at `s' = 1` it is `H(s) C_link C_k^{1/2} E`
  (`weakenedFluctuation_one`); at side `n = 1` the row factor `H(s)` is the diagonal family of
  level zero. `n` times it, its `n`-scaled first differences and their
  `θ`-Hölder differences over one coarse unit are `O(R^{n_P + n_R} ‖ζ‖_∞)`, uniformly in the fine
  side, the level and the torus
  (`exists_norm_weakenedFluctuation_mulVec_le`): the fluctuation bound of MBM1
  (photon-domain-preservation), before the charge-dependent choice of the box and the radius.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Kernel sums -/

section KernelSum

/-- **Exponential sums over the links** are at most `d T(γ)`, uniformly in the torus. -/
theorem sum_exp_neg_mul_torusDist_site_le {m : ℕ} [NeZero m] (x : ι → ZMod m) {γ : ℝ}
    (hγ : 0 < γ) :
    ∑ l : LatticeLink (ι → ZMod m) ι, Real.exp (-(γ * torusDist x l.site)) ≤
      Fintype.card ι * torusExpSum (Fintype.card ι) γ := by
  rw [sum_latticeLink_eq (fun l : LatticeLink (ι → ZMod m) ι ↦
    Real.exp (-(γ * torusDist x l.site)))]
  calc ∑ _μ : ι, ∑ y : ι → ZMod m, Real.exp (-(γ * torusDist x y))
      ≤ ∑ _μ : ι, torusExpSum (Fintype.card ι) γ :=
        sum_le_sum fun _ _ ↦ sum_exp_neg_mul_torusDist_le x hγ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **A decaying kernel against a bounded field**: if `‖K(l)‖ ≤ A e^{-γ d(x, l)}` and
`‖v‖_∞ ≤ V`, then `‖∑_l K(l) v(l)‖ ≤ A d T(γ) V`. -/
theorem norm_sum_mul_le_of_exp {m : ℕ} [NeZero m] (x : ι → ZMod m)
    {K v : LatticeLink (ι → ZMod m) ι → ℂ} {A γ V : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) (hV : 0 ≤ V)
    (hK : ∀ l, ‖K l‖ ≤ A * Real.exp (-(γ * torusDist x l.site))) (hv : ∀ l, ‖v l‖ ≤ V) :
    ‖∑ l, K l * v l‖ ≤ A * (Fintype.card ι * torusExpSum (Fintype.card ι) γ) * V := by
  calc ‖∑ l, K l * v l‖ ≤ ∑ l, ‖K l‖ * ‖v l‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ ∑ l : LatticeLink (ι → ZMod m) ι, A * Real.exp (-(γ * torusDist x l.site)) * V :=
        sum_le_sum fun l _ ↦ mul_le_mul (hK l) (hv l) (norm_nonneg _) (by positivity)
    _ = A * (∑ l : LatticeLink (ι → ZMod m) ι, Real.exp (-(γ * torusDist x l.site))) * V := by
        rw [mul_sum, sum_mul]
    _ ≤ _ := by gcongr; exact sum_exp_neg_mul_torusDist_site_le x hγ

end KernelSum

/-! ### The sites and points of the basis vectors -/

section Window

variable {n s K : ℕ}

/-- **A set in a window of `D + 1` sites in every direction meets at most `(⌊D / s⌋ + 3)^d`
parameter cubes.** -/
theorem card_paramCubesMeeting_le_of_window [NeZero n] [NeZero K] (hn : s * K = n) (hs : 0 < s)
    (x₀ : ι → ZMod n) (D : ℕ) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∈ S, ∀ μ, ∃ j ≤ D, x μ = x₀ μ + (j : ZMod n)) :
    #(paramCubesMeeting s K S) ≤ (D / s + 3) ^ Fintype.card ι := by
  set t : ι → Finset (ZMod K) := fun μ ↦ univ.filter fun c : ZMod K ↦
    ∃ j ≤ D, circleDist (x₀ μ - ((s / 2 : ℕ) : ZMod n) + (j : ZMod n) - cubeCorner s n c) ≤ s
  have hsub : paramCubesMeeting s K S ⊆ Fintype.piFinset t := by
    intro c hc
    obtain ⟨x, hx, hcx⟩ := mem_paramCubesMeeting.1 hc
    refine Fintype.mem_piFinset.2 fun μ ↦ ?_
    obtain ⟨j, hj, hxj⟩ := hS x hx μ
    refine mem_filter.2 ⟨mem_univ _, j, hj, ?_⟩
    have h := inParamCube_iff_sub.1 hcx μ
    rw [hxj] at h
    rwa [sub_add_eq_add_sub]
  calc #(paramCubesMeeting s K S) ≤ #(Fintype.piFinset t) := card_le_card hsub
    _ = ∏ μ, #(t μ) := Fintype.card_piFinset t
    _ ≤ ∏ _μ : ι, (D / s + 3) := prod_le_prod fun μ _ ↦
          card_filter_window_le_nat hn hs (x₀ μ - ((s / 2 : ℕ) : ZMod n)) D
    _ = _ := by rw [prod_const, card_univ]

end Window

section Sites

variable {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*}

variable (L N) in
/-- **The sites of a basis vector** `St(Υ)` (MBM1 §5): the `L`-block `B(y)` of `e_i^y`, the two
ends of `δ_b`. -/
def sliceBasisSites : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → Finset (ι → ZMod (L * N))
  | .inl c => univ.filter fun x ↦ torusBlockIndex L N x = c.1
  | .inr f => {f.1.site, f.1.site + Pi.single f.1.dir 1}

variable (L N) in
/-- **The points of a basis vector** `Pt(Υ)` (MBM1 §5): the centre of the block of `e_i^y`, the
two ends of `δ_b`. -/
def sliceBasisPoints : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → Finset (ι → ZMod (L * N))
  | .inl c => {torusBlockCenter L N c.1}
  | .inr f => {f.1.site, f.1.site + Pi.single f.1.dir 1}

theorem sliceBasisPoints_subset_sliceBasisSites (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    sliceBasisPoints L N Υ ⊆ sliceBasisSites L N Υ := by
  rcases Υ with c | f
  · simp [sliceBasisPoints, sliceBasisSites, torusBlockIndex_torusBlockCenter]
  · exact subset_rfl

omit [NeZero L] in
theorem card_sliceBasisPoints_le (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    #(sliceBasisPoints L N Υ) ≤ 2 := by
  rcases Υ with c | f
  · simp [sliceBasisPoints]
  · exact card_le_two

omit [NeZero L] in
theorem sliceBasisPoints_nonempty (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    (sliceBasisPoints L N Υ).Nonempty := by
  rcases Υ with c | f <;> simp [sliceBasisPoints]

/-- **The sites of a basis vector lie in a window of `L + 1` sites in every direction.** -/
theorem exists_window_sliceBasisSites (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ∃ x₀ : ι → ZMod (L * N), ∀ x ∈ sliceBasisSites L N Υ, ∀ μ, ∃ j ≤ L,
      x μ = x₀ μ + (j : ZMod (L * N)) := by
  rcases Υ with c | f
  · refine ⟨fun μ ↦ torusBlockCenter L N c.1 μ - ((L / 2 : ℕ) : ZMod (L * N)),
      fun x hx μ ↦ ?_⟩
    have hx' : torusBlockIndex L N x = c.1 := by simpa [sliceBasisSites] using hx
    have hb := torusBlockOffset_mem_box x μ
    set t : ℤ := torusBlockOffset L N x μ + ((L / 2 : ℕ) : ℤ)
    have hnn : 0 ≤ t := by omega
    refine ⟨t.toNat, by omega, ?_⟩
    have e := congrFun (torusBlockCenter_torusBlockIndex_add_torusBlockOffset x) μ
    rw [hx', Pi.add_apply] at e
    have ht : ((t.toNat : ℕ) : ZMod (L * N)) = ((t : ℤ) : ZMod (L * N)) := by
      rw [← Int.cast_natCast (R := ZMod (L * N)), Int.toNat_of_nonneg hnn]
    rw [ht, ← e]
    simp only [t, Int.cast_add, Int.cast_natCast]
    ring
  · refine ⟨f.1.site, fun x hx μ ↦ ?_⟩
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · rw [mem_singleton.1 hx]
      by_cases h : μ = f.1.dir
      · subst h
        exact ⟨1, NeZero.one_le, by simp⟩
      · exact ⟨0, Nat.zero_le _, by simp [h]⟩

/-- **The sites of a basis vector are within `d L` of each other.** -/
theorem torusDist_le_of_mem_sliceBasisSites (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
    {x x' : ι → ZMod (L * N)} (hx : x ∈ sliceBasisSites L N Υ)
    (hx' : x' ∈ sliceBasisSites L N Υ) : torusDist x x' ≤ Fintype.card ι * L := by
  obtain ⟨x₀, h⟩ := exists_window_sliceBasisSites Υ
  rw [torusDist]
  calc ∑ ν, ((x ν - x' ν).valMinAbs.natAbs : ℝ) ≤ ∑ _ν : ι, (L : ℝ) := sum_le_sum fun ν _ ↦ by
        obtain ⟨j, hj, hxj⟩ := h x hx ν
        obtain ⟨j', hj', hxj'⟩ := h x' hx' ν
        have hc : (((j : ℤ) - j' : ℤ) : ZMod (L * N)) = x ν - x' ν := by
          rw [hxj, hxj']; push_cast; ring
        have h1 := natAbs_valMinAbs_le_of_intCast_eq hc
        have h2 : ((j : ℤ) - j').natAbs ≤ L := by omega
        exact_mod_cast h1.trans h2
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **A basis vector is supported on its sites**: `E(l, Υ) ≠ 0` puts the base site of `l` in
`St(Υ)`. -/
theorem site_mem_sliceBasisSites_of_ne_zero [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {l : LatticeLink (ι → ZMod (L * N)) ι} {Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (h : sliceBasis N b l Υ ≠ 0) : l.site ∈ sliceBasisSites L N Υ := by
  rcases Υ with c | f
  · rw [sliceBasis_apply_inl, mulVec, dotProduct] at h
    obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero h
    simp only [blockLinkMatrix, blockBasisMatrix] at hq
    split_ifs at hq with h1 h2 <;> simp at hq
    simp only [sliceBasisSites, mem_filter, mem_univ, true_and]
    rw [← h1, torusBlockIndex_blockLink_site, h2]
  · rw [sliceBasis_apply_inr] at h
    split_ifs at h with h1
    · subst h1; simp [sliceBasisSites]
    · exact absurd rfl h

/-- **The rows of the basis are summable**: `∑_Υ |E(l, Υ)| ≤ #κ + 1`. -/
theorem sum_abs_sliceBasis_le [Fintype κ] (hL : Odd L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ∑ Υ, |sliceBasis N b l Υ| ≤ Fintype.card κ + 1 := by
  set z : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ := fun Υ ↦
    if 0 ≤ sliceBasis N b l Υ then 1 else -1
  have h := abs_sliceBasis_mulVec_le hL b zero_le_one (z := z) (fun Υ ↦ by
    simp only [z]; split_ifs <;> simp) l
  have e : (sliceBasis N b *ᵥ z) l = ∑ Υ, |sliceBasis N b l Υ| := by
    simp only [mulVec, dotProduct, z]
    refine sum_congr rfl fun Υ _ ↦ ?_
    split_ifs with h0
    · rw [mul_one, abs_of_nonneg h0]
    · rw [mul_neg_one, abs_of_neg (not_le.1 h0)]
  rw [e, abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _), mul_one] at h
  exact h

/-- **The columns of the basis are summable**: `∑_l |E(l, Υ)| ≤ #(interior bonds of a block) + 1`
(each `|e_i(p)| ≤ 1`). -/
theorem sum_abs_sliceBasis_apply_le [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ∑ l, |sliceBasis N b l Υ| ≤ Fintype.card (BlockBond ι L) + 1 := by
  rcases Υ with c | f
  · have hcol : ∀ q : (ι → ZMod N) × BlockBond ι L, ∑ l, blockLinkMatrix L N l q = 1 :=
      fun q ↦ by simp [blockLinkMatrix]
    calc ∑ l, |sliceBasis N b l (.inl c)|
        ≤ ∑ l, ∑ q, blockLinkMatrix L N l q * |blockBasisMatrix N b q c| :=
          sum_le_sum fun l _ ↦ by
            rw [sliceBasis_apply_inl, mulVec, dotProduct]
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun q _ ↦ ?_))
            rw [abs_mul, abs_of_nonneg (by simp only [blockLinkMatrix]; split_ifs <;> norm_num)]
      _ = ∑ q, |blockBasisMatrix N b q c| := by
          rw [sum_comm]
          refine sum_congr rfl fun q _ ↦ ?_
          rw [← sum_mul, hcol, one_mul]
      _ = ∑ p, |(b c.2 : EuclideanSpace ℝ (BlockBond ι L)) p| := by
          rw [Fintype.sum_prod_type, sum_eq_single c.1]
          · simp [blockBasisMatrix]
          · intro y _ hy
            simp [blockBasisMatrix, hy]
          · simp
      _ ≤ ∑ _p : BlockBond ι L, (1 : ℝ) :=
          sum_le_sum fun p _ ↦ abs_blockAxialKernel_apply_le_one b c.2 p
      _ ≤ _ := by simp
  · have h : ∑ l, |sliceBasis N b l (.inr f)| = 1 := by
      simp [sliceBasis_apply_inr, apply_ite]
    rw [h]
    linarith [(Nat.cast_nonneg (Fintype.card (BlockBond ι L)) : (0 : ℝ) ≤ _)]

end Sites

/-! ### The weakened covariance root -/

section Root

variable {L N M K : ℕ} [NeZero L] [NeZero N] [NeZero K] {κ : Type*}

variable (L M K) in
/-- **The parameters of a root entry** `P''(Υ, Υ')` (MBM1 §5): the parameter cubes of half-side
`L M` met by `St(Υ) ∪ St(Υ')` and by the rectilinear paths `Pth(p, p')`, `p ∈ Pt(Υ)`,
`p' ∈ Pt(Υ')`. -/
noncomputable def rootParams (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    Finset (ι → ZMod K) :=
  paramCubesMeeting (L * M) K (sliceBasisSites L N Υ ∪ sliceBasisSites L N Υ' ∪
    (sliceBasisPoints L N Υ ×ˢ sliceBasisPoints L N Υ').biUnion fun p ↦
      rectilinearPath p.1 fun ν ↦ (p.2 ν - p.1 ν).valMinAbs)

variable (ι) in
/-- The root parameter count `n_R = 3^d (4 d + 2)` (`378` at `d = 3`, within MBM1's `n_P = 402`,
MBM1.tex:1219–1225). -/
def rootParamCount : ℕ := 3 ^ Fintype.card ι * (4 * Fintype.card ι + 2)

/-- **The parameters of a root entry, by pieces**: if the points of `Υ` and `Υ'` are within `D`,
`#P''(Υ, Υ')` is at most the cubes meeting `St(Υ)` and `St(Υ')` plus `3^{d-1} (D / (L M) + 3 d)`
for each of the at most four paths. -/
theorem card_rootParams_le_add (hN : M * K = N) (hM : 0 < M)
    {Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N} {D : ℝ}
    (hD : ∀ p ∈ sliceBasisPoints L N Υ, ∀ p' ∈ sliceBasisPoints L N Υ', torusDist p p' ≤ D) :
    (#(rootParams L M K Υ Υ') : ℝ) ≤ #(paramCubesMeeting (L * M) K (sliceBasisSites L N Υ)) +
      #(paramCubesMeeting (L * M) K (sliceBasisSites L N Υ')) +
      4 * (3 ^ (Fintype.card ι - 1) * (D / (L * M) + 3 * Fintype.card ι)) := by
  have hn : (L * M) * K = L * N := by rw [mul_assoc, hN]
  have hs : 0 < L * M := Nat.mul_pos (NeZero.pos L) hM
  have hD0 : 0 ≤ D := by
    obtain ⟨p, hp⟩ := sliceBasisPoints_nonempty (L := L) Υ
    obtain ⟨p', hp'⟩ := sliceBasisPoints_nonempty (L := L) Υ'
    exact (torusDist_nonneg' _ _).trans (hD p hp p' hp')
  have hcard : (#(sliceBasisPoints L N Υ ×ˢ sliceBasisPoints L N Υ') : ℝ) ≤ 4 := by
    rw [card_product]
    have := Nat.mul_le_mul (card_sliceBasisPoints_le Υ) (card_sliceBasisPoints_le Υ')
    exact_mod_cast this
  have hP : (#(paramCubesMeeting (L * M) K ((sliceBasisPoints L N Υ ×ˢ
      sliceBasisPoints L N Υ').biUnion fun p ↦
        rectilinearPath p.1 fun ν ↦ (p.2 ν - p.1 ν).valMinAbs)) : ℝ) ≤
      4 * (3 ^ (Fintype.card ι - 1) * (D / (L * M) + 3 * Fintype.card ι)) := by
    rw [paramCubesMeeting_biUnion]
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_sum (g := fun _ ↦ 3 ^ (Fintype.card ι - 1) *
      (D / (L * M) + 3 * Fintype.card ι)) fun p hp ↦ ?_).trans ?_
    · have h2 := card_paramCubesMeeting_rectilinearPath_le hn hs p.1
        (fun ν ↦ (p.2 ν - p.1 ν).valMinAbs)
      rw [sum_abs_valMinAbs_eq_torusDist, torusDist_comm] at h2
      refine h2.trans ?_
      obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      have h3 := hD _ hp1 _ hp2
      push_cast
      gcongr
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [rootParams, paramCubesMeeting_union, paramCubesMeeting_union]
  refine (Nat.cast_le.2 ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))).trans ?_
  push_cast
  linarith [hP]

/-- **The root parameter count for `M ≥ 2`** (MBM1.tex:1117–1121, 1219–1225): the supports
`St(Υ)` (a block or the ends of a bond, in a window of `L + 1 < L M` sites) meet at most `3^d`
cubes of half-side `L M`, so `#P''(Υ, Υ') ≤ 2·3^d + 4·3^{d-1} (D / (L M) + 3 d)`. -/
theorem card_rootParams_le_of_two_le (hN : M * K = N) (hM : 2 ≤ M)
    {Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N} {D : ℝ}
    (hD : ∀ p ∈ sliceBasisPoints L N Υ, ∀ p' ∈ sliceBasisPoints L N Υ', torusDist p p' ≤ D) :
    (#(rootParams L M K Υ Υ') : ℝ) ≤ 2 * 3 ^ Fintype.card ι +
      4 * (3 ^ (Fintype.card ι - 1) * (D / (L * M) + 3 * Fintype.card ι)) := by
  have hn : (L * M) * K = L * N := by rw [mul_assoc, hN]
  have hL0 : 0 < L := NeZero.pos L
  have hs : 0 < L * M := Nat.mul_pos hL0 (by omega)
  have hSt : ∀ Υ'' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N,
      (#(paramCubesMeeting (L * M) K (sliceBasisSites L N Υ'')) : ℝ) ≤
        3 ^ Fintype.card ι := fun Υ'' ↦ by
    obtain ⟨x₀, h⟩ := exists_window_sliceBasisSites Υ''
    have h1 : L / (L * M) = 0 := Nat.div_eq_of_lt (by nlinarith)
    have h2 := card_paramCubesMeeting_le_of_window hn hs x₀ L h
    rw [h1, zero_add] at h2
    exact_mod_cast h2
  have hsplit := card_rootParams_le_add (κ := κ) (K := K) hN (by omega) (Υ := Υ) (Υ' := Υ') hD
  linarith [hSt Υ, hSt Υ']

/-- **Few parameters per root entry** (MBM1 §5, `#P''(Υ, Υ') ≤ n_P (1 + d(Υ, Υ') / M)`,
MBM1.tex:1214–1225, here in dimension `d` with the count `n_R = 3^d (4 d + 2)`): for `M ≥ 2`
(the source has `M = L^m ≥ L²`), if the points of `Υ` and `Υ'` are within `D`, then
`#P''(Υ, Υ') ≤ n_R (1 + D / (L M))` (`card_rootParams_le_of_two_le`; at `d = 0` the torus of
parameters is one point). -/
theorem card_rootParams_le (hN : M * K = N) (hM : 2 ≤ M)
    {Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ p ∈ sliceBasisPoints L N Υ, ∀ p' ∈ sliceBasisPoints L N Υ', torusDist p p' ≤ D) :
    (#(rootParams L M K Υ Υ') : ℝ) ≤ rootParamCount ι * (1 + D / (L * M)) := by
  have hX0 : 0 ≤ D / (L * M) := by positivity
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd | hd
  · have h1 : #(rootParams L M K Υ Υ') ≤ 1 := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_fun, hd, pow_zero]
    have h1' : (#(rootParams L M K Υ Υ') : ℝ) ≤ 1 := by exact_mod_cast h1
    simp only [rootParamCount, hd]
    push_cast
    linarith
  · have h := card_rootParams_le_of_two_le (κ := κ) hN hM hD
    have e : (3 : ℝ) ^ Fintype.card ι = 3 * 3 ^ (Fintype.card ι - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    simp only [rootParamCount]
    push_cast
    rw [e] at h ⊢
    have ht : (0 : ℝ) ≤ 3 ^ (Fintype.card ι - 1) := by positivity
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith [mul_nonneg ht hX0, mul_nonneg (mul_nonneg ht hX0) hd0, mul_nonneg ht hd0]

omit [NeZero N] [NeZero K] in
/-- **MBM1's printed count for the root** (MBM1.tex:1219–1225, `d = 3`, `M ≥ 2`):
`#P''(Υ, Υ') ≤ 378 + 36 D / (L M) ≤ n_P (1 + D / (L M))`, `n_P = 402`. -/
theorem card_rootParams_le_fin_three {L N M K : ℕ} [NeZero L] [NeZero N] [NeZero K]
    (hN : M * K = N) (hM : 2 ≤ M)
    {Υ Υ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ p ∈ sliceBasisPoints L N Υ, ∀ p' ∈ sliceBasisPoints L N Υ', torusDist p p' ≤ D) :
    (#(rootParams L M K Υ Υ') : ℝ) ≤ 402 * (1 + D / (L * M)) := by
  have h := card_rootParams_le_of_two_le (κ := κ) hN hM hD
  have hX : 0 ≤ D / (L * M) := by positivity
  simp only [Fintype.card_fin] at h
  norm_num at h
  linarith

open scoped MatrixOrder in
/-- **The covariance root in the basis is the positive square root of `C_k = Δ̃_k⁻¹`** (MBM1
§3.4, MBM1.tex:781–785: `Δ̃_k = Cᵀ Δ_k C` on the coordinates, `C_k = Δ̃_k⁻¹`). MBM1's coordinate
map is `C = C_link E`, `E = sliceBasis N b` orthonormal (`Eᵀ E = 1`,
`transpose_sliceBasis_mul_self`), so its `Δ̃_k` is `Eᵀ Δ̃ E`, `Δ̃ = sliceForm` the link form
(normalised by `L^{(4-d)k}`). With `R = Eᵀ C_k^{1/2} E` (`sliceCovarianceRoot`): `R` is positive
definite, `R R (Eᵀ Δ̃ E) = 1`, and `R = √((Eᵀ Δ̃ E)⁻¹)` (`CFC.sqrt`, the unique positive square
root). -/
theorem sliceCovarianceRoot_conj_sliceBasis_eq_sqrt_inv [Fintype κ] [DecidableEq κ]
    (hL : Odd L) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    CFC.sqrt ((sliceBasis N b)ᵀ * sliceForm ι L N k * sliceBasis N b)⁻¹ =
        (sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b ∧
      ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b).PosDef ∧
      (sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b *
          ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) *
        ((sliceBasis N b)ᵀ * sliceForm ι L N k * sliceBasis N b) = 1 := by
  set E := sliceBasis N b
  set P := sliceProjection ι L N
  set A := sliceForm ι L N k
  set S := compressionInvSqrt P A
  have hPt : Pᵀ = P := transpose_sliceProjection
  have hP : P * P = P := sliceProjection_mul_self hL
  have hAt : Aᵀ = A := transpose_sliceForm k
  have hc := sliceCurlConstant_nonneg (L := L) (Fintype.card ι)
  have ht₀ : 0 < (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹ := by positivity
  have hA := inv_mul_dotProduct_le_dotProduct_sliceForm_mulVec (ι := ι) (N := N) hL k
  have hSST : S * S * compression P A = 1 :=
    compressionInvSqrt_mul_self_mul_compression hPt hP hAt ht₀ hA
  have hEE : Eᵀ * E = 1 := transpose_sliceBasis_mul_self b
  have hPE : P * E = E := sliceProjection_mul_sliceBasis hL b
  have hSP : S * P = P * S := commute_compressionInvSqrt hP
  have hR : Eᵀ * sliceCovarianceRoot ι L N k * E = Eᵀ * S * E := by
    rw [sliceCovarianceRoot]
    simp only [Matrix.mul_assoc, hPE, E, P, A, S]
  rw [hR]
  -- `S = T^{-1/2}` is positive definite, so is `Eᵀ S E`, `E` being injective
  have hS0 : 0 ≤ S := cfc_nonneg fun t _ ↦ by positivity
  have hSu : IsUnit S := (isUnit_iff_isUnit_det _).2
    (isUnit_det_of_right_inverse (B := S * compression P A) (by rw [← Matrix.mul_assoc, hSST]))
  have hSPD : S.PosDef := (nonneg_iff_posSemidef.1 hS0).posDef_iff_isUnit.2 hSu
  have hinj : Function.Injective E.mulVec := fun x y h ↦ by
    have := congrArg (Eᵀ *ᵥ ·) h
    simpa only [mulVec_mulVec, hEE, one_mulVec] using this
  have hRPD : (Eᵀ * S * E).PosDef := by
    have := hSPD.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  -- `R R (Eᵀ Δ̃ E) = Eᵀ S P S P Δ̃ E = Eᵀ S S T E = Eᵀ E = 1`
  have hTE : compression P A * E = P * A * E := by
    rw [compression, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hPE, sub_self, add_zero,
      Matrix.mul_assoc (P * A), hPE]
  have hSPSP : S * P * S * P = S * S * P := by
    rw [Matrix.mul_assoc S P S, ← hSP, ← Matrix.mul_assoc, Matrix.mul_assoc (S * S), hP]
  have key : Eᵀ * S * E * (Eᵀ * S * E) * (Eᵀ * A * E) = 1 := by
    calc Eᵀ * S * E * (Eᵀ * S * E) * (Eᵀ * A * E)
        = Eᵀ * (S * (E * Eᵀ) * S * (E * Eᵀ) * A * E) := by simp only [Matrix.mul_assoc]
      _ = Eᵀ * (S * S * (compression P A * E)) := by
        rw [sliceBasis_mul_transpose hL b, hSPSP, hTE]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← Matrix.mul_assoc (S * S), hSST, Matrix.one_mul, hEE]
  refine ⟨CFC.sqrt_unique ?_ (nonneg_iff_posSemidef.2 hRPD.posSemidef), hRPD, key⟩
  rw [inv_eq_left_inv key]

variable (L M K) in
/-- **The weakened covariance root in the coordinates of the basis** (MBM1
(photon-weakened-definitions)): `C_k^{1/2}(s)(Υ, Υ') = C_k^{1/2}(Υ, Υ') ∏_{a ∈ P''(Υ, Υ')} s_a`,
where `C_k^{1/2}(Υ, Υ') = (Eᵀ C_k^{1/2} E)(Υ, Υ')` is the covariance root of `V_k` in the
orthonormal basis `{Υ} = {e_i^y} ∪ {δ_b}` (`E = sliceBasis N b`): at odd `L` it is MBM1's
`C_k^{1/2}`, the positive square root of `C_k = Δ̃_k⁻¹` on the coordinates
(`sliceCovarianceRoot_conj_sliceBasis_eq_sqrt_inv`). -/
noncomputable def weakenedSliceCovarianceRoot [Fintype κ] (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K) → ℂ) :
    Matrix ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
      ℂ :=
  fun Υ Υ' ↦ ((((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) Υ Υ' : ℝ) : ℂ) *
    ∏ a ∈ rootParams L M K Υ Υ', s a

/-- At `s = 1` the weakened root is the covariance root in the basis, `Eᵀ C_k^{1/2} E`. -/
theorem weakenedSliceCovarianceRoot_one [Fintype κ] (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    weakenedSliceCovarianceRoot L M K k b 1 Υ Υ' =
      ((((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) Υ Υ' : ℝ) : ℂ) := by
  simp [weakenedSliceCovarianceRoot]

/-- **The weakened root against the link entries** (the core of MBM1
(photon-weakened-root-decay)): if `|C_k^{1/2}(l, l')| ≤ C e^{-γ d(l, l')}`, then on the polydisc
`‖s_a‖ ≤ R`, `R ≥ 1`, `n_R log R ≤ γ L M / 2`, an entry of the weakened root is at most
`∑_{l', l} |E(l, Υ)| C e^{γ d L} R^{n_R} e^{-γ d(l, l') / 2} |E(l', Υ')|`: the points of `Υ`,
`Υ'` are within `d L` of the links of their supports. -/
theorem norm_weakenedSliceCovarianceRoot_le_sum [Fintype κ] (hN : M * K = N) (hM : 2 ≤ M) {k : ℕ}
    {C γ R : ℝ} (hC : 0 ≤ C)
    (hroot : ∀ l l', |sliceCovarianceRoot ι L N k l l'| ≤
      C * Real.exp (-(γ * torusDist l.site l'.site)))
    (hR : 1 ≤ R) (hRγ : rootParamCount ι * Real.log R ≤ γ / 2 * (L * M))
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {s : (ι → ZMod K) → ℂ}
    (hs : ∀ a, ‖s a‖ ≤ R) (Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ‖weakenedSliceCovarianceRoot L M K k b s Υ Υ'‖ ≤
      ∑ l', ∑ l, |sliceBasis N b l Υ| * (C * Real.exp (γ * (Fintype.card ι * L)) *
        R ^ rootParamCount ι * Real.exp (-(γ / 2 * torusDist l.site l'.site))) *
          |sliceBasis N b l' Υ'| := by
  have hLM : 0 < L * M := Nat.mul_pos (NeZero.pos L) (by omega)
  have hR0 : 0 ≤ R := by linarith
  have hentry : ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) Υ Υ' =
      ∑ l', ∑ l, sliceBasis N b l Υ * sliceCovarianceRoot ι L N k l l' *
        sliceBasis N b l' Υ' := by
    simp only [Matrix.mul_apply, transpose_apply, sum_mul]
  rw [weakenedSliceCovarianceRoot, norm_mul, Complex.norm_real, Real.norm_eq_abs, hentry]
  set P := ∏ a ∈ rootParams L M K Υ Υ', s a
  set dL : ℝ := Fintype.card ι * L
  have hterm : ∀ l l' : LatticeLink (ι → ZMod (L * N)) ι,
      |sliceBasis N b l Υ| * |sliceCovarianceRoot ι L N k l l'| * ‖P‖ *
        |sliceBasis N b l' Υ'| ≤
      |sliceBasis N b l Υ| * (C * Real.exp (γ * dL) * R ^ rootParamCount ι *
        Real.exp (-(γ / 2 * torusDist l.site l'.site))) * |sliceBasis N b l' Υ'| := by
    intro l l'
    by_cases h1 : sliceBasis N b l Υ = 0
    · simp [h1]
    by_cases h2 : sliceBasis N b l' Υ' = 0
    · simp [h2]
    have hx := site_mem_sliceBasisSites_of_ne_zero b h1
    have hx' := site_mem_sliceBasisSites_of_ne_zero b h2
    set D := torusDist l.site l'.site
    have hD : 0 ≤ D := torusDist_nonneg' _ _
    have hdL : 0 ≤ dL := by positivity
    have hδ : 0 ≤ D + 2 * dL := by positivity
    have hcnt := card_rootParams_le (K := K) hN hM (Υ := Υ) (Υ' := Υ') hδ fun p hp p' hp' ↦ by
      have e1 := torusDist_le_of_mem_sliceBasisSites Υ
        (sliceBasisPoints_subset_sliceBasisSites Υ hp) hx
      have e2 := torusDist_le_of_mem_sliceBasisSites Υ' hx'
        (sliceBasisPoints_subset_sliceBasisSites Υ' hp')
      have t1 := torusDist_triangle p l.site p'
      have t2 := torusDist_triangle l.site l'.site p'
      linarith
    have hP := norm_prod_le_pow_mul_exp (M := L * M) (P := rootParams L M K Υ Υ') hR
      (fun a _ ↦ hs a) hLM hδ (by push_cast; exact hRγ) (by push_cast; exact hcnt)
    have hmid : |sliceCovarianceRoot ι L N k l l'| * ‖P‖ ≤
        C * Real.exp (γ * dL) * R ^ rootParamCount ι * Real.exp (-(γ / 2 * D)) := by
      have e : Real.exp (-(γ * D)) * Real.exp (γ / 2 * (D + 2 * dL)) =
          Real.exp (γ * dL) * Real.exp (-(γ / 2 * D)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc |sliceCovarianceRoot ι L N k l l'| * ‖P‖
          ≤ (C * Real.exp (-(γ * D))) *
              (R ^ rootParamCount ι * Real.exp (γ / 2 * (D + 2 * dL))) :=
            mul_le_mul (hroot l l') hP (norm_nonneg _) (by positivity)
        _ = C * R ^ rootParamCount ι *
              (Real.exp (-(γ * D)) * Real.exp (γ / 2 * (D + 2 * dL))) := by ring
        _ = _ := by rw [e]; ring
    calc |sliceBasis N b l Υ| * |sliceCovarianceRoot ι L N k l l'| * ‖P‖ *
          |sliceBasis N b l' Υ'|
        = |sliceBasis N b l Υ| * (|sliceCovarianceRoot ι L N k l l'| * ‖P‖) *
            |sliceBasis N b l' Υ'| := by ring
      _ ≤ _ := by gcongr
  calc |∑ l', ∑ l, sliceBasis N b l Υ * sliceCovarianceRoot ι L N k l l' *
        sliceBasis N b l' Υ'| * ‖P‖
      ≤ (∑ l', ∑ l, |sliceBasis N b l Υ| * |sliceCovarianceRoot ι L N k l l'| *
          |sliceBasis N b l' Υ'|) * ‖P‖ := by
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l' _ ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ ?_))
        rw [abs_mul, abs_mul]
    _ = ∑ l', ∑ l, |sliceBasis N b l Υ| * |sliceCovarianceRoot ι L N k l l'| * ‖P‖ *
          |sliceBasis N b l' Υ'| := by
        rw [sum_mul]
        refine sum_congr rfl fun l' _ ↦ ?_
        rw [sum_mul]
        exact sum_congr rfl fun l _ ↦ by ring
    _ ≤ _ := sum_le_sum fun l' _ ↦ sum_le_sum fun l _ ↦ hterm l l'

/-- **The weakened root decays, uniformly in the level and the torus** (MBM1
(photon-weakened-root-decay)): on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`, `n_R log R ≤ γ L M / 2`,
`‖C^{1/2}(s)(Υ, Υ')‖ ≤ C R^{n_R} e^{-γ d(x, x') / 2}` for all sites `x ∈ St(Υ)`, `x' ∈ St(Υ')`. -/
theorem exists_norm_weakenedSliceCovarianceRoot_le (L : ℕ) [NeZero L] (hL : Odd L)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (k N M K : ℕ) [NeZero N] [NeZero K], M * K = N → 2 ≤ M →
      ∀ R : ℝ, 1 ≤ R → rootParamCount ι * Real.log R ≤ γ / 2 * (L * M) →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ Υ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N,
      ∀ x ∈ sliceBasisSites L N Υ, ∀ x' ∈ sliceBasisSites L N Υ',
        ‖weakenedSliceCovarianceRoot L M K k b s Υ Υ'‖ ≤
          C * R ^ rootParamCount ι * Real.exp (-(γ / 2 * torusDist x x')) := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_isExpLocal_sliceCovarianceRoot (ι := ι) L hL
  set dL : ℝ := Fintype.card ι * L
  set cE : ℝ := Fintype.card (BlockBond ι L) + 1
  refine ⟨C * Real.exp (γ * dL) * Real.exp (γ * dL) * (cE * cE), γ, by positivity, hγ,
    fun k N M K _ _ hN hM R hR hRγ s hs Υ Υ' x hx x' hx' ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  refine (norm_weakenedSliceCovarianceRoot_le_sum hN hM hC (h k N) hR hRγ b hs Υ Υ').trans ?_
  set A := C * Real.exp (γ * dL) * R ^ rootParamCount ι
  have hA : 0 ≤ A := by positivity
  set B := A * Real.exp (γ * dL) * Real.exp (-(γ / 2 * torusDist x x'))
  have hterm : ∀ l l' : LatticeLink (ι → ZMod (L * N)) ι,
      |sliceBasis N b l Υ| * (A * Real.exp (-(γ / 2 * torusDist l.site l'.site))) *
        |sliceBasis N b l' Υ'| ≤ |sliceBasis N b l Υ| * B * |sliceBasis N b l' Υ'| := by
    intro l l'
    by_cases h1 : sliceBasis N b l Υ = 0
    · simp [h1]
    by_cases h2 : sliceBasis N b l' Υ' = 0
    · simp [h2]
    have e1 := torusDist_le_of_mem_sliceBasisSites Υ hx (site_mem_sliceBasisSites_of_ne_zero b h1)
    have e2 := torusDist_le_of_mem_sliceBasisSites Υ' (site_mem_sliceBasisSites_of_ne_zero b h2)
      hx'
    have t1 := torusDist_triangle x l.site x'
    have t2 := torusDist_triangle l.site l'.site x'
    have hle : γ / 2 * torusDist x x' ≤ γ / 2 * torusDist l.site l'.site + γ * dL := by
      have := mul_le_mul_of_nonneg_left
        (show torusDist x x' ≤ torusDist l.site l'.site + 2 * dL by linarith)
        (by positivity : (0 : ℝ) ≤ γ / 2)
      linarith
    have hexp : A * Real.exp (-(γ / 2 * torusDist l.site l'.site)) ≤ B := by
      simp only [B, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    gcongr
  calc ∑ l', ∑ l, |sliceBasis N b l Υ| * (A * Real.exp (-(γ / 2 * torusDist l.site l'.site))) *
        |sliceBasis N b l' Υ'|
      ≤ ∑ l', ∑ l, |sliceBasis N b l Υ| * B * |sliceBasis N b l' Υ'| :=
        sum_le_sum fun l' _ ↦ sum_le_sum fun l _ ↦ hterm l l'
    _ = B * ((∑ l, |sliceBasis N b l Υ|) * ∑ l', |sliceBasis N b l' Υ'|) := by
        rw [sum_mul_sum, sum_comm, mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun l' _ ↦ by ring
    _ ≤ B * (cE * cE) := by
        have hB : 0 ≤ B := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul (sum_abs_sliceBasis_apply_le b Υ)
          (sum_abs_sliceBasis_apply_le b Υ') (sum_nonneg fun _ _ ↦ abs_nonneg _)
          (by positivity)) hB
    _ = _ := by simp only [B, A]; ring

/-- **The weakened root on bounded coordinates**, uniformly in the level and the torus:
`‖C^{1/2}(s) ζ‖_∞ ≤ C R^{n_R} ‖ζ‖_∞`. -/
theorem exists_norm_weakenedSliceCovarianceRoot_mulVec_le (L : ℕ) [NeZero L] (hL : Odd L)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (k N M K : ℕ) [NeZero N] [NeZero K], M * K = N → 2 ≤ M →
      ∀ R : ℝ, 1 ≤ R → rootParamCount ι * Real.log R ≤ γ / 2 * (L * M) →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) (V : ℝ), 0 ≤ V → (∀ Υ, ‖ζ Υ‖ ≤ V) →
      ∀ Υ, ‖(weakenedSliceCovarianceRoot L M K k b s *ᵥ ζ) Υ‖ ≤
        C * R ^ rootParamCount ι * V := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_isExpLocal_sliceCovarianceRoot (ι := ι) L hL
  set dL : ℝ := Fintype.card ι * L
  set cE : ℝ := Fintype.card (BlockBond ι L) + 1
  set cK : ℝ := Fintype.card κ + 1
  set T : ℝ := Fintype.card ι * torusExpSum (Fintype.card ι) (γ / 2)
  have hT : 0 ≤ T := by
    have := torusExpSum_nonneg (Fintype.card ι) (half_pos hγ); positivity
  refine ⟨C * Real.exp (γ * dL) * (cE * T * cK), γ, by positivity, hγ,
    fun k N M K _ _ hN hM R hR hRγ s hs ζ V hV hζ Υ ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  set A := C * Real.exp (γ * dL) * R ^ rootParamCount ι
  have hA : 0 ≤ A := by positivity
  calc ‖(weakenedSliceCovarianceRoot L M K k b s *ᵥ ζ) Υ‖
      ≤ ∑ Υ', ‖weakenedSliceCovarianceRoot L M K k b s Υ Υ'‖ * V := by
        rw [mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (sum_le_sum fun Υ' _ ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hζ Υ') (norm_nonneg _)
    _ ≤ ∑ Υ', (∑ l', ∑ l, |sliceBasis N b l Υ| *
          (A * Real.exp (-(γ / 2 * torusDist l.site l'.site))) * |sliceBasis N b l' Υ'|) * V :=
        sum_le_sum fun Υ' _ ↦ mul_le_mul_of_nonneg_right
          (norm_weakenedSliceCovarianceRoot_le_sum hN hM hC (h k N) hR hRγ b hs Υ Υ') hV
    _ = V * ∑ l' : LatticeLink (ι → ZMod (L * N)) ι, (∑ l, |sliceBasis N b l Υ| *
          (A * Real.exp (-(γ / 2 * torusDist l.site l'.site)))) * ∑ Υ', |sliceBasis N b l' Υ'| := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun l' _ ↦ sum_congr rfl fun Υ' _ ↦ sum_congr rfl fun l _ ↦ by ring
    _ ≤ V * ∑ l' : LatticeLink (ι → ZMod (L * N)) ι, (∑ l, |sliceBasis N b l Υ| *
          (A * Real.exp (-(γ / 2 * torusDist l.site l'.site)))) * cK := by
        gcongr with l'
        exact sum_abs_sliceBasis_le hL b l'
    _ = V * cK * ∑ l, |sliceBasis N b l Υ| *
          (A * ∑ l' : LatticeLink (ι → ZMod (L * N)) ι,
            Real.exp (-(γ / 2 * torusDist l.site l'.site))) := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ by ring
    _ ≤ V * cK * ∑ l, |sliceBasis N b l Υ| * (A * T) := by
        gcongr with l
        exact sum_exp_neg_mul_torusDist_site_le l.site (half_pos hγ)
    _ = V * cK * (A * T) * ∑ l, |sliceBasis N b l Υ| := by rw [← sum_mul]; ring
    _ ≤ V * cK * (A * T) * cE := by
        gcongr
        exact sum_abs_sliceBasis_apply_le b Υ
    _ = _ := by simp only [A]; ring

/-- **The basis on bounded complex coordinates**: `‖E ζ‖_∞ ≤ (#κ + 1) ‖ζ‖_∞`. -/
theorem norm_sliceBasis_map_mulVec_le [Fintype κ] (hL : Odd L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ} {V : ℝ} (hV : 0 ≤ V)
    (hζ : ∀ Υ, ‖ζ Υ‖ ≤ V) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖((sliceBasis N b).map ((↑) : ℝ → ℂ) *ᵥ ζ) l‖ ≤ (Fintype.card κ + 1) * V := by
  calc ‖((sliceBasis N b).map ((↑) : ℝ → ℂ) *ᵥ ζ) l‖ ≤ ∑ Υ, |sliceBasis N b l Υ| * V := by
        rw [mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (sum_le_sum fun Υ _ ↦ ?_)
        rw [norm_mul, map_apply, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hζ Υ) (abs_nonneg _)
    _ = (∑ Υ, |sliceBasis N b l Υ|) * V := by rw [sum_mul]
    _ ≤ _ := by gcongr; exact sum_abs_sliceBasis_le hL b l

end Root

/-! ### The diagonal family at level zero -/

section Diagonal

variable {N M K : ℕ} [NeZero N] [NeZero K]

variable (M K) in
/-- **The parameter cubes containing a link**: the cubes of half-side `M` containing both ends. -/
noncomputable def linkParams (b : LatticeLink (ι → ZMod N) ι) : Finset (ι → ZMod K) :=
  univ.filter fun c ↦ InParamCube M c b.site ∧ InParamCube M c (b.site + Pi.single b.dir 1)

/-- A link lies in at most `3^d` parameter cubes (MBM1.tex:1299: at most `27` factors). -/
theorem card_linkParams_le (hN : M * K = N) (hM : 0 < M) (b : LatticeLink (ι → ZMod N) ι) :
    #(linkParams M K b) ≤ 3 ^ Fintype.card ι := by
  refine (card_le_card fun c hc ↦ ?_).trans (card_paramCubesMeeting_singleton_le hN hM b.site)
  rw [linkParams, mem_filter] at hc
  exact mem_paramCubesMeeting.2 ⟨b.site, mem_singleton_self _, hc.2.1⟩

variable (M K) in
/-- **The weakened diagonal family at level zero** (MBM1 (photon-weakened-level-zero)):
`H_0(s)(b, b') = δ_{b b'} ∏_{a ∋ b} s_a`, the product over the parameter cubes containing `b`. -/
noncomputable def weakenedDiagonal (s : (ι → ZMod K) → ℂ) :
    Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℂ :=
  Matrix.diagonal fun b ↦ ∏ a ∈ linkParams M K b, s a

omit [NeZero N] in
/-- At `s = 1` the diagonal family is the identity, `H_0 = 1`. -/
theorem weakenedDiagonal_one : weakenedDiagonal (N := N) (ι := ι) M K 1 = 1 := by
  simp [weakenedDiagonal, Matrix.diagonal_one]

/-- **The diagonal family on the polydisc**: its entries vanish off the diagonal and are at most
`R^{3^d}` on it, `‖s_a‖ ≤ R`, `R ≥ 1`. -/
theorem norm_weakenedDiagonal_apply_le (hN : M * K = N) (hM : 0 < M) {R : ℝ} (hR : 1 ≤ R)
    {s : (ι → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R) (b b' : LatticeLink (ι → ZMod N) ι) :
    ‖weakenedDiagonal M K s b b'‖ ≤ if b = b' then R ^ 3 ^ Fintype.card ι else 0 := by
  rw [weakenedDiagonal, Matrix.diagonal_apply]
  split_ifs with h
  · rw [norm_prod]
    calc ∏ a ∈ linkParams M K b, ‖s a‖ ≤ R ^ #(linkParams M K b) :=
          (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hs a).trans (le_of_eq (prod_const R))
      _ ≤ R ^ 3 ^ Fintype.card ι := pow_le_pow_right₀ hR (card_linkParams_le hN hM b)
  · rw [norm_zero]

end Diagonal

/-! ### Sup bounds -/

section Sup

/-- **The weakened minimiser on bounded fields**, uniformly in the side and the torus: for a
coarse field `‖v‖_∞ ≤ V`, `n H(s) v`, its `n`-scaled first differences and their `θ`-Hölder
differences over one coarse unit are at most `C R^{n_P} V`, resp. `C (|r| / n)^θ R^{n_P} V`. -/
theorem exists_norm_weakenedLineMinimizer_mulVec_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K],
      M * K = N → 9 ≤ n * M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R →
      minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (v : LatticeLink (ι → ZMod N) ι → ℂ) (V : ℝ), 0 ≤ V → (∀ l, ‖v l‖ ≤ V) →
      (∀ b, ‖(n : ℂ) * (weakenedLineMinimizer n M K s *ᵥ v) b‖ ≤
          C * R ^ minimizerParamCount ι * V) ∧
      (∀ (y : ι → ZMod (n * N)) (μ α : ι),
        ‖(n : ℂ) * ((n : ℂ) * ((weakenedLineMinimizer n M K s *ᵥ v) ⟨y + Pi.single α 1, μ⟩ -
          (weakenedLineMinimizer n M K s *ᵥ v) ⟨y, μ⟩))‖ ≤ C * R ^ minimizerParamCount ι * V) ∧
      (∀ (y : ι → ZMod (n * N)) (r : ι → ℤ), ∑ σ, |(r σ : ℝ)| ≤ n → ∀ μ α : ι,
        ‖(n : ℂ) * ((n : ℂ) * ((weakenedLineMinimizer n M K s *ᵥ v)
              ⟨y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ -
            (weakenedLineMinimizer n M K s *ᵥ v) ⟨y + fun σ ↦ (r σ : ZMod (n * N)), μ⟩) -
          (n : ℂ) * ((weakenedLineMinimizer n M K s *ᵥ v) ⟨y + Pi.single α 1, μ⟩ -
            (weakenedLineMinimizer n M K s *ᵥ v) ⟨y, μ⟩))‖ ≤
          C * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ * R ^ minimizerParamCount ι * V) := by
  obtain ⟨C₀, γ₀, hγ₀, h₀⟩ := exists_norm_weakenedLineMinimizer_le (ι := ι)
  obtain ⟨C₁, γ₁, hγ₁, h₁⟩ := exists_norm_mul_sub_weakenedLineMinimizer_le (ι := ι)
  obtain ⟨C₂, γ₂, hγ₂, h₂⟩ := exists_norm_sub_mul_sub_weakenedLineMinimizer_le (ι := ι) hθ0 hθ1
  set d := Fintype.card ι
  set T : ℝ → ℝ := fun γ ↦ d * torusExpSum d (γ / 2)
  have hT : ∀ γ, 0 < γ → 0 ≤ T γ := fun γ hγ ↦
    mul_nonneg (Nat.cast_nonneg _) (torusExpSum_nonneg _ (half_pos hγ))
  set γ := min γ₀ (min γ₁ γ₂)
  have hγ : 0 < γ := lt_min hγ₀ (lt_min hγ₁ hγ₂)
  refine ⟨max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂, γ,
    by have := hT γ₀ hγ₀; have := hT γ₁ hγ₁; have := hT γ₂ hγ₂; positivity, hγ,
    fun n N M K _ _ _ hN h9 hK R hR hRγ s hs v V hV hv ↦ ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hR0 : 0 ≤ R := by linarith
  have hRP : 0 ≤ R ^ minimizerParamCount ι := pow_nonneg hR0 _
  have hRγ' : ∀ γ', γ ≤ γ' → minimizerParamCount ι * Real.log R ≤ γ' / 2 * M := fun γ' h ↦
    hRγ.trans (by gcongr)
  have hle₀ : max C₀ 0 * T γ₀ ≤ max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂ := by
    have := hT γ₁ hγ₁; have := hT γ₂ hγ₂
    have : 0 ≤ max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂ := by positivity
    linarith
  have hle₁ : max C₁ 0 * T γ₁ ≤ max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂ := by
    have := hT γ₀ hγ₀; have := hT γ₂ hγ₂
    have : 0 ≤ max C₀ 0 * T γ₀ := by positivity
    have : 0 ≤ max C₂ 0 * T γ₂ := by positivity
    linarith
  have hle₂ : max C₂ 0 * T γ₂ ≤ max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂ := by
    have := hT γ₀ hγ₀; have := hT γ₁ hγ₁
    have : 0 ≤ max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ := by positivity
    linarith
  set H := weakenedLineMinimizer (N := N) n M K s
  have happly : ∀ b, (H *ᵥ v) b = ∑ b', H b b' * v b' := fun b ↦ rfl
  refine ⟨fun b ↦ ?_, fun y μ α ↦ ?_, fun y r hr μ α ↦ ?_⟩
  · rw [happly, mul_sum]
    simp only [← mul_assoc]
    refine (norm_sum_mul_le_of_exp (torusBlockIndex n N b.site)
      (A := max C₀ 0 * R ^ minimizerParamCount ι) (by positivity) (half_pos hγ₀) hV
      (fun b' ↦ ?_) hv).trans ?_
    · have h := h₀ n N M K hN (Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9) hK R hR
        (hRγ' γ₀ (min_le_left _ _)) s hs b b'
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖H b b'‖ ≤ n * (C₀ * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₀ / 2 * torusDist (torusBlockIndex n N b.site) b'.site))) :=
            mul_le_mul_of_nonneg_left h hnR.le
        _ ≤ n * (max C₀ 0 * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₀ / 2 * torusDist (torusBlockIndex n N b.site) b'.site))) := by
            gcongr; exact le_max_left _ _
        _ = _ := by field_simp
    · calc max C₀ 0 * R ^ minimizerParamCount ι * (d * torusExpSum d (γ₀ / 2)) * V
          = max C₀ 0 * T γ₀ * R ^ minimizerParamCount ι * V := by simp only [T]; ring
        _ ≤ _ := by gcongr
  · rw [happly, happly, ← sum_sub_distrib, mul_sum, mul_sum]
    have e : ∀ b', (n : ℂ) * ((n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' * v b' -
        H ⟨y, μ⟩ b' * v b')) =
        (n : ℂ) * ((n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' - H ⟨y, μ⟩ b')) * v b' :=
      fun b' ↦ by ring
    simp only [e]
    refine (norm_sum_mul_le_of_exp (torusBlockIndex n N y)
      (A := max C₁ 0 * R ^ minimizerParamCount ι) (by positivity) (half_pos hγ₁) hV
      (fun b' ↦ ?_) hv).trans ?_
    · have h := h₁ n N M K hN h9 hK R hR (hRγ' γ₁ ((min_le_right _ _).trans (min_le_left _ _)))
        s hs y μ α b'
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖(n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' - H ⟨y, μ⟩ b')‖
          ≤ n * (C₁ * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₁ / 2 * torusDist (torusBlockIndex n N y) b'.site))) :=
            mul_le_mul_of_nonneg_left h hnR.le
        _ ≤ n * (max C₁ 0 * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₁ / 2 * torusDist (torusBlockIndex n N y) b'.site))) := by
            gcongr; exact le_max_left _ _
        _ = _ := by field_simp
    · calc max C₁ 0 * R ^ minimizerParamCount ι * (d * torusExpSum d (γ₁ / 2)) * V
          = max C₁ 0 * T γ₁ * R ^ minimizerParamCount ι * V := by simp only [T]; ring
        _ ≤ _ := by gcongr
  · set rZ : ι → ZMod (n * N) := fun σ ↦ (r σ : ZMod (n * N))
    set ρ := ((∑ σ, |(r σ : ℝ)|) / n) ^ θ
    have hρ : 0 ≤ ρ := by positivity
    rw [happly, happly, happly, happly, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum,
      ← sum_sub_distrib, mul_sum]
    have e : ∀ b', (n : ℂ) * ((n : ℂ) * (H ⟨y + rZ + Pi.single α 1, μ⟩ b' * v b' -
        H ⟨y + rZ, μ⟩ b' * v b') - (n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' * v b' -
        H ⟨y, μ⟩ b' * v b')) =
        (n : ℂ) * ((n : ℂ) * (H ⟨y + rZ + Pi.single α 1, μ⟩ b' - H ⟨y + rZ, μ⟩ b') -
          (n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' - H ⟨y, μ⟩ b')) * v b' :=
      fun b' ↦ by ring
    simp only [e]
    refine (norm_sum_mul_le_of_exp (torusBlockIndex n N y)
      (A := max C₂ 0 * ρ * R ^ minimizerParamCount ι) (by positivity) (half_pos hγ₂) hV
      (fun b' ↦ ?_) hv).trans ?_
    · have h := h₂ n N M K hN h9 hK R hR
        (hRγ' γ₂ ((min_le_right _ _).trans (min_le_right _ _))) s hs y r hr μ α b'
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖(n : ℂ) * (H ⟨y + rZ + Pi.single α 1, μ⟩ b' - H ⟨y + rZ, μ⟩ b') -
            (n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' - H ⟨y, μ⟩ b')‖
          ≤ n * (C₂ * (n : ℝ)⁻¹ * ρ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₂ / 2 * torusDist (torusBlockIndex n N y) b'.site))) :=
            mul_le_mul_of_nonneg_left h hnR.le
        _ ≤ n * (max C₂ 0 * (n : ℝ)⁻¹ * ρ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₂ / 2 * torusDist (torusBlockIndex n N y) b'.site))) := by
            gcongr; exact le_max_left _ _
        _ = _ := by field_simp
    · calc max C₂ 0 * ρ * R ^ minimizerParamCount ι * (d * torusExpSum d (γ₂ / 2)) * V
          = max C₂ 0 * T γ₂ * ρ * R ^ minimizerParamCount ι * V := by simp only [T]; ring
        _ ≤ _ := by gcongr

/-- **The slice coordinate on bounded fields**: `‖C u‖_∞ ≤ c_C ‖u‖_∞`, uniformly in the torus. -/
theorem exists_norm_sliceCoordinate_mulVec_le (L : ℕ) [NeZero L] (hL : Odd L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (u : LatticeLink (ι → ZMod (L * N)) ι → ℂ) (V : ℝ),
      0 ≤ V → (∀ l, ‖u l‖ ≤ V) →
      ∀ l, ‖((sliceCoordinate ι L N).map ((↑) : ℝ → ℂ) *ᵥ u) l‖ ≤ C * V := by
  set a := (1 + (L : ℝ) ^ Fintype.card ι / L) * Real.exp (Fintype.card ι * L + 2 * L)
  have ha : 0 ≤ a := by positivity
  refine ⟨a * (Fintype.card ι * torusExpSum (Fintype.card ι) 1),
    by have := torusExpSum_nonneg (Fintype.card ι) one_pos; positivity,
    fun N _ u V hV hu l ↦ ?_⟩
  refine norm_sum_mul_le_of_exp l.site ha one_pos hV (fun l' ↦ ?_) hu
  rw [map_apply, Complex.norm_real, Real.norm_eq_abs]
  exact isExpLocal_sliceCoordinate hL l l'

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']
  {κ : Type*} [Fintype κ]

variable (n L M K M' K') in
/-- **The weakened fluctuation field** `𝒵(s, s') = H(s) C C^{1/2}(s')` (MBM1
(photon-domain-preservation), NLM1 eq:rgnl-weakened-photon): the straight-line minimiser of odd
side `n` from the unit torus `(ℤ/L N)^ι`, weakened on the parameter cubes of half-side `n M`
(`s`), after the photon coordinate map `C = C_link E` of the basis `E = sliceBasis N b` (MBM1
eq:photon-coordinate-bijection), after the covariance root in the basis, weakened on the cubes of
half-side `L M'` (`s'`). It acts on the basis coordinates `ζ(Υ)`. At level zero, side `n = 1`, the
row smoothing is the relabelling `H = 1` and its weakening is the diagonal family
`H_0(s) = weakenedDiagonal (n M) K s` (MBM1 (photon-weakened-level-zero),
`weakenedFluctuation_one_side`). -/
noncomputable def weakenedFluctuation (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ) :
    Matrix (LatticeLink (ι → ZMod (n * (L * N))) ι) ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
      ℂ :=
  (if n = 1 then weakenedDiagonal (n * M) K s *
      (LinearMap.toMatrix' (lineLandauMinimizer n (L * N) 1) : Matrix
        (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ).map
        ((↑) : ℝ → ℂ)
    else weakenedLineMinimizer n M K s) *
    (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
    weakenedSliceCovarianceRoot L M' K' k b s'

/-- The real-to-complex entries of a product are the product of the entries. -/
theorem map_ofReal_mul {m p q : Type*} [Fintype p] (A : Matrix m p ℝ) (B : Matrix p q ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- **At `s' = 1` the fluctuation field is the minimiser after the slice square root in link
form**: `𝒵(s, 1) = H(s) C_link C_k^{1/2} E` (`E Eᵀ = P` and `P C_k^{1/2} = C_k^{1/2}`). -/
theorem weakenedFluctuation_one (hL : Odd L) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K) → ℂ) :
    weakenedFluctuation n L M K M' K' k b s 1 = (if n = 1 then weakenedDiagonal (n * M) K s *
      (LinearMap.toMatrix' (lineLandauMinimizer n (L * N) 1) : Matrix
        (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ).map
        ((↑) : ℝ → ℂ)
    else weakenedLineMinimizer n M K s) *
      (sliceCoordinate ι L N * sliceCovarianceRoot ι L N k * sliceBasis N b).map
        ((↑) : ℝ → ℂ) := by
  have hroot : weakenedSliceCovarianceRoot L M' K' k b (1 : (ι → ZMod K') → ℂ) =
      ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b).map ((↑) : ℝ → ℂ) := by
    ext Υ Υ'
    rw [weakenedSliceCovarianceRoot_one, map_apply]
  have hPR : sliceBasis N b * (sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k =
      sliceCovarianceRoot ι L N k := by
    rw [sliceBasis_mul_transpose hL, sliceCovarianceRoot_eq hL, ← Matrix.mul_assoc,
      sliceProjection_mul_self hL]
  rw [weakenedFluctuation, hroot, Matrix.mul_assoc, ← map_ofReal_mul]
  congr 2
  calc sliceCoordinate ι L N * sliceBasis N b *
        ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b)
      = sliceCoordinate ι L N * (sliceBasis N b * (sliceBasis N b)ᵀ *
          sliceCovarianceRoot ι L N k) * sliceBasis N b := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPR]

omit [NeZero L] [NeZero K] [NeZero K'] [Fintype κ] in
/-- **The minimiser of side `1` is the relabelling** `H_1 B = B` (`Q_1` is the relabelling of the
torus `(ℤ/1·N)^ι = (ℤ/N)^ι`, `torusLineAverage_one`, and `Q_1 H_1 = 1`). -/
theorem lineLandauMinimizer_one_one (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineLandauMinimizer 1 N 1 B = linkTransport (one_mul N).symm B := by
  have h := iterLineAverage_lineLandauMinimizer (L := 1) 1 B
  have h1 : iterLineAverage 1 N 1 (lineLandauMinimizer 1 N 1 B) =
      linkTransport (one_mul N)
        (lineLandauMinimizer 1 N 1 B : LatticeLink (ι → ZMod (1 * N)) ι → ℝ) :=
    torusLineAverage_one (lineLandauMinimizer 1 N 1 B)
  rw [h1] at h
  rw [← linkTransport_symm (one_mul N)]
  exact (LinearEquiv.eq_symm_apply _).2 h

/-- **The weakened fluctuation field at level zero** (MBM1 (photon-weakened-level-zero)): at side
`n = 1` it is `H_0(s) C C^{1/2}(s')`, `H_0(s) = δ_{b b'} ∏_{a ∋ b} s_a` the diagonal family
(`weakenedDiagonal`) after the relabelling `(ℤ/1·ℓ)^ι = (ℤ/ℓ)^ι` of the torus. -/
theorem weakenedFluctuation_one_side (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ) :
    weakenedFluctuation (N := N) 1 L M K M' K' k b s s' = weakenedDiagonal (1 * M) K s *
      (LinearMap.toMatrix' (linkTransport (ι := ι) (one_mul (L * N)).symm).toLinearMap).map
        ((↑) : ℝ → ℂ) * (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
      weakenedSliceCovarianceRoot L M' K' k b s' := by
  rw [weakenedFluctuation]
  simp only [↓reduceIte]
  congr 4
  exact congrArg LinearMap.toMatrix' (LinearMap.ext (lineLandauMinimizer_one_one (N := L * N)))

/-- **The weakened fluctuation field is bounded**, uniformly in the fine side, the level and the
torus (MBM1 (photon-domain-preservation), the fluctuation bound): for coordinates
`‖ζ‖_∞ ≤ V`, on the polydiscs `‖s_a‖, ‖s'_a‖ ≤ R`, `R ≥ 1`, with `n_P log R ≤ γ M / 2` and
`n_R log R ≤ γ L M' / 2`, the field `n 𝒵 ζ`, its `n`-scaled first differences and their
`θ`-Hölder differences over one coarse unit are at most `C R^{n_P + n_R} V`, resp.
`C (|r| / n)^θ R^{n_P + n_R} V`. -/
theorem exists_norm_weakenedFluctuation_mulVec_le (L : ℕ) [NeZero L] (hL : Odd L) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K]
      [NeZero K'], M * K = L * N → 9 ≤ n * M → 2 ≤ K → M' * K' = N → 2 ≤ M' →
      ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      rootParamCount ι * Real.log R ≤ γ / 2 * (L * M') →
      ∀ (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ), (∀ a, ‖s a‖ ≤ R) →
      (∀ a, ‖s' a‖ ≤ R) →
      ∀ (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) (V : ℝ), 0 ≤ V → (∀ Υ, ‖ζ Υ‖ ≤ V) →
      (∀ x, ‖(n : ℂ) * (weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ) x‖ ≤
          C * R ^ (minimizerParamCount ι + rootParamCount ι) * V) ∧
      (∀ (y : ι → ZMod (n * (L * N))) (μ α : ι),
        ‖(n : ℂ) * ((n : ℂ) * ((weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ)
            ⟨y + Pi.single α 1, μ⟩ - (weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ) ⟨y, μ⟩))‖ ≤
          C * R ^ (minimizerParamCount ι + rootParamCount ι) * V) ∧
      (∀ (y : ι → ZMod (n * (L * N))) (r : ι → ℤ), ∑ σ, |(r σ : ℝ)| ≤ n → ∀ μ α : ι,
        ‖(n : ℂ) * ((n : ℂ) * ((weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ)
              ⟨y + (fun σ ↦ (r σ : ZMod (n * (L * N)))) + Pi.single α 1, μ⟩ -
            (weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ)
              ⟨y + fun σ ↦ (r σ : ZMod (n * (L * N))), μ⟩) -
          (n : ℂ) * ((weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ) ⟨y + Pi.single α 1, μ⟩ -
            (weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ) ⟨y, μ⟩))‖ ≤
          C * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ *
            R ^ (minimizerParamCount ι + rootParamCount ι) * V) := by
  obtain ⟨CH, γH, hCH, hγH, hH⟩ := exists_norm_weakenedLineMinimizer_mulVec_le (ι := ι) hθ0 hθ1
  obtain ⟨CR, γR, hCR, hγR, hRt⟩ :=
    exists_norm_weakenedSliceCovarianceRoot_mulVec_le (ι := ι) L hL b
  obtain ⟨Cc, hCc, hc⟩ := exists_norm_sliceCoordinate_mulVec_le (ι := ι) L hL
  set cK : ℝ := Fintype.card κ + 1
  have h4 : 3 ^ Fintype.card ι ≤ minimizerParamCount ι := by
    rw [minimizerParamCount]
    generalize Fintype.card ι = d
    rcases d with _ | d
    · norm_num
    · rw [Nat.add_sub_cancel, pow_succ]
      nlinarith [Nat.one_le_pow d 3 (by norm_num)]
  refine ⟨4 * CH * (Cc * (cK * CR)), min γH γR, by positivity, lt_min hγH hγR,
    fun n N M K M' K' k _ _ _ _ hN h9 hK hN' hM' R hR hRγ hRγ' s s' hs hs' ζ V hV hζ ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  set u := weakenedSliceCovarianceRoot L M' K' k b s' *ᵥ ζ
  have hu : ∀ Υ, ‖u Υ‖ ≤ CR * R ^ rootParamCount ι * V :=
    hRt k N M' K' hN' hM' R hR (hRγ'.trans (by gcongr; exact min_le_right _ _)) s' hs' ζ V hV hζ
  set w := (sliceBasis N b).map ((↑) : ℝ → ℂ) *ᵥ u
  have hw : ∀ l, ‖w l‖ ≤ cK * (CR * R ^ rootParamCount ι * V) :=
    norm_sliceBasis_map_mulVec_le hL b (by positivity) hu
  set v := (sliceCoordinate ι L N).map ((↑) : ℝ → ℂ) *ᵥ w
  set V' := Cc * (cK * (CR * R ^ rootParamCount ι * V))
  have hv : ∀ l, ‖v l‖ ≤ V' := hc N w _ (by positivity) hw
  have e : ∀ x m : ℝ, 0 ≤ x → m ≤ 4 → CH * R ^ minimizerParamCount ι * V' * (m * x) ≤
      4 * CH * (Cc * (cK * CR)) * x * R ^ (minimizerParamCount ι + rootParamCount ι) * V :=
    fun x m hx hm ↦ by
      have hP : 0 ≤ CH * (Cc * (cK * CR)) * x *
          (R ^ minimizerParamCount ι * R ^ rootParamCount ι) * V := by positivity
      rw [pow_add]
      nlinarith
  by_cases hn1 : n = 1
  · subst hn1
    have hH1 : (LinearMap.toMatrix' (lineLandauMinimizer 1 (L * N) 1) : Matrix
        (LatticeLink (ι → ZMod (1 * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ).map
          ((↑) : ℝ → ℂ) = weakenedLineMinimizer 1 M K (1 : (ι → ZMod K) → ℂ) := by
      ext l l'
      rw [weakenedLineMinimizer_one (n := 1) hN (by omega) hK, map_apply]
      exact congrArg Complex.ofReal (LinearMap.toMatrix'_apply _ _ _)
    have hZ : weakenedFluctuation 1 L M K M' K' k b s s' *ᵥ ζ = weakenedDiagonal (1 * M) K s *ᵥ
        (weakenedLineMinimizer 1 M K (1 : (ι → ZMod K) → ℂ) *ᵥ v) := by
      simp only [weakenedFluctuation, ↓reduceIte, hH1, v, w, u, map_ofReal_mul, mulVec_mulVec,
        Matrix.mul_assoc]
    obtain ⟨h0, -, -⟩ := hH 1 (L * N) M K hN h9 hK 1 le_rfl
      (by rw [Real.log_one, mul_zero]; positivity)
      (1 : (ι → ZMod K) → ℂ) (fun _ ↦ by simp) v _ (by positivity) hv
    have hF : ∀ l, ‖(weakenedFluctuation 1 L M K M' K' k b s s' *ᵥ ζ) l‖ ≤
        CH * R ^ minimizerParamCount ι * V' * 1 := fun l ↦ by
      have hd := norm_weakenedDiagonal_apply_le
        (show 1 * M * K = 1 * (L * N) by rw [one_mul, one_mul]; exact hN) (by omega) hR hs l l
      rw [ite_eq_left rfl] at hd
      have h0l := h0 l
      simp only [Nat.cast_one, one_mul, one_pow, mul_one] at h0l
      rw [hZ, weakenedDiagonal, mulVec_diagonal, norm_mul]
      rw [weakenedDiagonal, diagonal_apply_eq] at hd
      calc ‖∏ a ∈ linkParams (1 * M) K l, s a‖ *
            ‖(weakenedLineMinimizer 1 M K (1 : (ι → ZMod K) → ℂ) *ᵥ v) l‖
          ≤ R ^ minimizerParamCount ι * (CH * V') :=
            mul_le_mul (hd.trans (pow_le_pow_right₀ hR h4)) h0l (norm_nonneg _) (by positivity)
        _ = _ := by ring
    refine ⟨fun x ↦ ?_, fun y μ α ↦ ?_, fun y r hr μ α ↦ ?_⟩
    · simp only [Nat.cast_one, one_mul]
      refine (hF x).trans ?_
      have := e 1 1 zero_le_one (by norm_num)
      simpa using this
    · simp only [Nat.cast_one, one_mul]
      refine (norm_sub_le _ _).trans ((add_le_add (hF _) (hF _)).trans ?_)
      have := e 1 2 zero_le_one (by norm_num)
      simp only [mul_one] at this ⊢
      linarith
    · simp only [Nat.cast_one, one_mul, div_one]
      by_cases hr1 : ∑ σ, |(r σ : ℝ)| < 1
      · have hr0 : (fun σ ↦ (r σ : ZMod (1 * (L * N)))) = 0 := funext fun σ ↦ by
          have hσ : |(r σ : ℝ)| < 1 :=
            (single_le_sum (fun i _ ↦ abs_nonneg ((r i : ℤ) : ℝ)) (mem_univ σ)).trans_lt hr1
          have : r σ = 0 := by
            rw [← Int.cast_abs] at hσ
            have := abs_lt.1 (show |r σ| < 1 by exact_mod_cast hσ)
            omega
          simp [this]
        rw [hr0, add_zero, sub_self, norm_zero]
        positivity
      · have hX : 1 ≤ (∑ σ, |(r σ : ℝ)|) ^ θ := Real.one_le_rpow (not_lt.1 hr1) hθ0
        refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
        have := e ((∑ σ, |(r σ : ℝ)|) ^ θ) 4 (zero_le_one.trans hX) le_rfl
        have h4F := add_le_add (add_le_add (hF (⟨y + (fun σ ↦ (r σ : ZMod (1 * (L * N)))) +
          Pi.single α 1, μ⟩)) (hF ⟨y + fun σ ↦ (r σ : ZMod (1 * (L * N))), μ⟩))
          (add_le_add (hF ⟨y + Pi.single α 1, μ⟩) (hF ⟨y, μ⟩))
        have hP : 0 ≤ CH * R ^ minimizerParamCount ι * V' := by positivity
        nlinarith
  · have hZ : weakenedFluctuation n L M K M' K' k b s s' *ᵥ ζ =
        weakenedLineMinimizer n M K s *ᵥ v := by
      simp only [weakenedFluctuation, hn1, ↓reduceIte, v, w, u, map_ofReal_mul, mulVec_mulVec,
        Matrix.mul_assoc]
    obtain ⟨h0, h1, h2⟩ := hH n (L * N) M K hN h9 hK R hR
      (hRγ.trans (by gcongr; exact min_le_left _ _)) s hs v _ (by positivity) hv
    refine ⟨fun x ↦ ?_, fun y μ α ↦ ?_, fun y r hr μ α ↦ ?_⟩
    · rw [hZ]
      refine (h0 x).trans ?_
      have := e 1 1 zero_le_one (by norm_num)
      simpa using this
    · rw [hZ]
      refine (h1 y μ α).trans ?_
      have := e 1 1 zero_le_one (by norm_num)
      simpa using this
    · rw [hZ]
      refine (h2 y r hr μ α).trans ?_
      have hX : 0 ≤ ((∑ σ, |(r σ : ℝ)|) / n) ^ θ := by positivity
      have := e (((∑ σ, |(r σ : ℝ)|) / n) ^ θ) 1 hX (by norm_num)
      rw [one_mul] at this
      refine le_of_eq_of_le ?_ this
      ring

end Sup

end LatticeGauge.Abelian
