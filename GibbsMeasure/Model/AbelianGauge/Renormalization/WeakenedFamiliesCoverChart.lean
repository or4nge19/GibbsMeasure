/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.PerturbationCoverChart
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge
public import GibbsMeasure.Model.ChamberDirac.LevelZeroCoverCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverDeterminantLevel
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSubvolume

/-!
# The weakened coarse families of two tori over a covering polymer, at the levels `k ≥ 1`

QED3.tex 31a47c5, prop:rgcov-supported-rows l.13121–13124 ("`M_k(X̃, ·)`, `k ≥ 1`, and
`S_{k,y}(X̃, ·)` agree for connected `X̃ ⊆ Ỹ` and connections agreeing on bonds meeting `X̃`") and
proof of thm:rgcov-step-comparison l.13256–13262 ("the supported-row lemma identifies
`H_k, H̄_k, Γ_k` at all rows used ...; it identifies every `M_k(X, B_i(t))`, `X ⊆ U_i`"), for the
carrier's complex families `weakenedDiracPrimitive`, `weakenedMeanField`
(`Model/ChamberDirac/CoarseCovarianceComplex`) on two tori of sides `sc K_i`, with aligned unit
blocks of side `ℓ₁` and coarse blocks of side `L ℓ₁ ∣ sc`.

The comparison is termwise on the walks
(`submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_cover`,
`Model/ChamberDirac/PerturbationCoverChart`): NO statement here has a summability, a smallness
or a majorant hypothesis. The data `(z_i, ψ_i, ψ_{L,i})` (complex link field, fine phases, coarse
phases) are compared over the covering polymer: at the reductions of the lattice sites whose cube
lies in `X`.

* `mul_mul_apply_eq_sum_of_support`, `mul_mul_apply_eq_of_submatrix_eq`: an entry of `Q G Q'` whose
  row of `Q` and column of `Q'` lie over an injected index set is read off the restriction of `G`.
* `weakenedSum_apply_eq_of_cover`: weakened sums at parameters vanishing off the reductions of `X`
  and equal along the lift agree entrywise when the polymer parts of the subpolymers do.
* `exists_coverSpinorSite_eq`, `coverSpinorSite_ediv_mem`: the covering sites of `X` are the
  lattice sites whose cube lies in `X`.
* `exists_torusCast_eq_chartSite_of_cubeNeighbours_subset`: the chart sites of a corner of `Z` are
  the reductions of one lattice site whose cube lies in `Z`.
* `mul_apply_eq_of_col_support`: the same for an entry of `G Q'` at an injected row.
* `submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_data`: the polymer propagators of
  the penalized operator (any coefficients) of a subpolymer `Z ⊆ X` restrict equally to the
  covering spinors of `X` when the data agree over `X` (the chart hypotheses of
  `submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_cover` are derived).
* `blockAverageUnits_apply_coverSpinor_eq`, `blockLiftUnits_apply_coverSpinor_eq`: the rows of
  `𝒬_i` and the columns of `𝒬♯_i` at the unit block of a lattice site over `X` lie over the
  covering spinors of `X` and agree there.
* **`weakenedDiracPrimitive_apply_eq_of_cover`**: `M(pr₁ Z)` and `M(pr₂ Z)`, `Z ⊆ X`, agree at
  the unit blocks of the reductions of every two lattice sites over `X`;
  `exists_torusCast_eq_of_weakenedDiracPrimitive_apply_ne_zero`: `M(pr Z)` vanishes off the unit
  blocks of the lattice sites over `Z`.
* **`weakenedMeanField_apply_eq_of_cover`**: the rows of `H(t)` at the reductions of the lattice
  sites over `X`, at parameters vanishing off the reductions of `X` and equal along the lift.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Entries of a compressed kernel along an injected index set -/

section Compress

variable {ι V U R : Type*} [Fintype V] [Fintype U] [Semiring R]

/-- **An entry of `Q G Q'` through the supports of a row of `Q` and a column of `Q'`**: if the row
`a` of `Q` and the column `a'` of `Q'` vanish off the range of an injection `f`, the entry
`(Q G Q')(a, a')` is the double sum over the index set of `f`. -/
theorem mul_mul_apply_eq_sum_of_support {f : U → V} (hf : Injective f) {Q : Matrix ι V R}
    (G : Matrix V V R) {Q' : Matrix V ι R} {a a' : ι}
    (hQ : ∀ v, Q a v ≠ 0 → v ∈ Set.range f) (hQ' : ∀ v, Q' v a' ≠ 0 → v ∈ Set.range f) :
    (Q * G * Q') a a' = ∑ t', (∑ t, Q a (f t) * G (f t) (f t')) * Q' (f t') a' := by
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun v hv ↦ ?_) fun t' ↦ ?_).symm
  · by_contra h
    exact hv (hQ' v (right_ne_zero_of_mul h))
  · rw [Matrix.mul_apply]
    refine congrArg (· * Q' (f t') a')
      (Fintype.sum_of_injective f hf _ _ (fun v hv ↦ ?_) fun _ ↦ rfl)
    by_contra h
    exact hv (hQ v (left_ne_zero_of_mul h))

omit [Fintype U] in
/-- **Entries of compressed kernels on two index sets**: if a row of `Q_i` and a column of `Q'_i`
lie over the ranges of injections `f_i` of one index set, agree along them, and the restrictions
of `G₁`, `G₂` along `f₁`, `f₂` agree, then the entries of `Q₁ G₁ Q'₁` and `Q₂ G₂ Q'₂` agree. -/
theorem mul_mul_apply_eq_of_submatrix_eq [Finite U] {ι₂ V₂ : Type*} [Fintype V₂] {f₁ : U → V}
    {f₂ : U → V₂} (hf₁ : Injective f₁) (hf₂ : Injective f₂) {Q₁ : Matrix ι V R}
    {G₁ : Matrix V V R} {Q₁' : Matrix V ι R} {Q₂ : Matrix ι₂ V₂ R} {G₂ : Matrix V₂ V₂ R}
    {Q₂' : Matrix V₂ ι₂ R} {a₁ a₁' : ι} {a₂ a₂' : ι₂}
    (hQ₁ : ∀ v, Q₁ a₁ v ≠ 0 → v ∈ Set.range f₁) (hQ₂ : ∀ v, Q₂ a₂ v ≠ 0 → v ∈ Set.range f₂)
    (hQ₁' : ∀ v, Q₁' v a₁' ≠ 0 → v ∈ Set.range f₁)
    (hQ₂' : ∀ v, Q₂' v a₂' ≠ 0 → v ∈ Set.range f₂)
    (hQ : ∀ t, Q₁ a₁ (f₁ t) = Q₂ a₂ (f₂ t)) (hG : G₁.submatrix f₁ f₁ = G₂.submatrix f₂ f₂)
    (hQ' : ∀ t, Q₁' (f₁ t) a₁' = Q₂' (f₂ t) a₂') :
    (Q₁ * G₁ * Q₁') a₁ a₁' = (Q₂ * G₂ * Q₂') a₂ a₂' := by
  have := Fintype.ofFinite U
  rw [mul_mul_apply_eq_sum_of_support hf₁ G₁ hQ₁ hQ₁',
    mul_mul_apply_eq_sum_of_support hf₂ G₂ hQ₂ hQ₂']
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  rw [hQ' t']
  refine congrArg (· * Q₂' (f₂ t') a₂') (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [hQ t, show G₁ (f₁ t) (f₁ t') = G₂ (f₂ t) (f₂ t') from congrFun (congrFun hG t) t']

omit [Fintype U] in
/-- **Entries of `G Q'` on two index sets, at an injected row**: if a column of `Q'_i` lies over
the range of the injection `f_i`, agrees along it, and the rows `r_i` of `G_i` agree along `f_i`,
the entries of `G₁ Q'₁` and `G₂ Q'₂` agree. -/
theorem mul_apply_eq_of_col_support [Finite U] {ι₂ V₂ : Type*} [Fintype V₂] {f₁ : U → V}
    {f₂ : U → V₂}
    (hf₁ : Injective f₁) (hf₂ : Injective f₂) {G₁ : Matrix V V R} {Q₁' : Matrix V ι R}
    {G₂ : Matrix V₂ V₂ R} {Q₂' : Matrix V₂ ι₂ R} {r₁ : V} {r₂ : V₂} {a₁' : ι} {a₂' : ι₂}
    (hQ₁' : ∀ v, Q₁' v a₁' ≠ 0 → v ∈ Set.range f₁)
    (hQ₂' : ∀ v, Q₂' v a₂' ≠ 0 → v ∈ Set.range f₂)
    (hG : ∀ t, G₁ r₁ (f₁ t) = G₂ r₂ (f₂ t)) (hQ' : ∀ t, Q₁' (f₁ t) a₁' = Q₂' (f₂ t) a₂') :
    (G₁ * Q₁') r₁ a₁' = (G₂ * Q₂') r₂ a₂' := by
  have := Fintype.ofFinite U
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h₁ : ∑ v, G₁ r₁ v * Q₁' v a₁' = ∑ t, G₁ r₁ (f₁ t) * Q₁' (f₁ t) a₁' :=
    (Fintype.sum_of_injective f₁ hf₁ _ _ (fun v hv ↦ by
      by_contra h
      exact hv (hQ₁' v (right_ne_zero_of_mul h))) fun _ ↦ rfl).symm
  have h₂ : ∑ v, G₂ r₂ v * Q₂' v a₂' = ∑ t, G₂ r₂ (f₂ t) * Q₂' (f₂ t) a₂' :=
    (Fintype.sum_of_injective f₂ hf₂ _ _ (fun v hv ↦ by
      by_contra h
      exact hv (hQ₂' v (right_ne_zero_of_mul h))) fun _ ↦ rfl).symm
  rw [h₁, h₂]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hG t, hQ' t]

end Compress

/-! ### Weakened sums over the subpolymers of a covering polymer -/

section Sum

variable {n : ℕ}

/-- **Weakened sums at parameters vanishing off a covering polymer** (QED3.tex 31a47c5
prop:rgcov-supported-rows l.13113–13116: "give parameter cubes in an admissible `Ỹ` common
values and set the other parameters to zero on each torus"): for a covering polymer `X` of spread
at most `K_i - 2` and parameters `t_i` vanishing off the reductions of `X` and agreeing along the
lift, the entries of `∑_Z t₁^Z S₁(Z)` and `∑_Z t₂^Z S₂(Z)` agree when the entries of the
polymer parts `S_i(pr_i Z)` agree for every `Z ⊆ X` (`Finset.sum_subset`,
`injOn_image_torusCast_powerset`). -/
theorem weakenedSum_apply_eq_of_cover {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    {X : Finset (Fin (n + 1) → ℤ)} (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) {ι₁ ι₁' ι₂ ι₂' : Type*}
    {S₁ : Finset (Fin (n + 1) → ZMod K₁) → Matrix ι₁ ι₁' ℂ}
    {S₂ : Finset (Fin (n + 1) → ZMod K₂) → Matrix ι₂ ι₂' ℂ}
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ X.image (ZMod.torusCast K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ X.image (ZMod.torusCast K₂) → t₂ a = 0)
    (ht : ∀ c ∈ X, t₁ (ZMod.torusCast K₁ c) = t₂ (ZMod.torusCast K₂ c)) {a₁ : ι₁} {a₁' : ι₁'}
    {a₂ : ι₂} {a₂' : ι₂'}
    (hS : ∀ Z ⊆ X, S₁ (Z.image (ZMod.torusCast K₁)) a₁ a₁' =
      S₂ (Z.image (ZMod.torusCast K₂)) a₂ a₂') :
    weakenedSum S₁ t₁ a₁ a₁' = weakenedSum S₂ t₂ a₂ a₂' := by
  have hsum (K : ℕ) [NeZero K] (g : Finset (Fin (n + 1) → ZMod K) → ℂ)
      {t : (Fin (n + 1) → ZMod K) → ℂ} {S : Finset (Fin (n + 1) → ZMod K)}
      (ht : ∀ a, a ∉ S → t a = 0) :
      ∑ Z, (∏ c ∈ Z, t c) * g Z = ∑ Z ∈ S.powerset, (∏ c ∈ Z, t c) * g Z := by
    classical
    refine (Finset.sum_subset (Finset.subset_univ _) fun Z _ hZ ↦ ?_).symm
    rw [Finset.mem_powerset, Finset.not_subset] at hZ
    obtain ⟨c, hcZ, hcS⟩ := hZ
    rw [Finset.prod_eq_zero hcZ (ht c hcS), zero_mul]
  have hc₁ : Set.InjOn (ZMod.torusCast K₁) (X : Set (Fin (n + 1) → ℤ)) :=
    fun c hc c' hc' h ↦ eq_of_torusCast_eq hX₁ hc hc' h
  have hc₂ : Set.InjOn (ZMod.torusCast K₂) (X : Set (Fin (n + 1) → ℤ)) :=
    fun c hc c' hc' h ↦ eq_of_torusCast_eq hX₂ hc hc' h
  simp only [weakenedSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hsum K₁ _ ht₁, hsum K₂ _ ht₂, Finset.powerset_image, Finset.powerset_image,
    Finset.sum_image (injOn_image_torusCast_powerset hX₁),
    Finset.sum_image (injOn_image_torusCast_powerset hX₂)]
  refine Finset.sum_congr rfl fun Z hZ ↦ ?_
  have hZX := Finset.mem_powerset.1 hZ
  have hZ₁ : Set.InjOn (ZMod.torusCast K₁) (Z : Set (Fin (n + 1) → ℤ)) :=
    hc₁.mono (Finset.coe_subset.2 hZX)
  have hZ₂ : Set.InjOn (ZMod.torusCast K₂) (Z : Set (Fin (n + 1) → ℤ)) :=
    hc₂.mono (Finset.coe_subset.2 hZX)
  rw [Finset.prod_image hZ₁, Finset.prod_image hZ₂,
    Finset.prod_congr rfl fun c hc ↦ ht c (hZX hc)]
  exact congrArg (_ * ·) (hS Z hZX)

end Sum

/-! ### The covering sites of a covering polymer -/

section Sites

variable {n : ℕ} {s : Type*} {X : Finset (Fin (n + 1) → ℤ)}

/-- **A lattice site whose cube lies in `X` is a covering site of `X`**, with any chamber label
and spin. -/
theorem exists_coverSpinorSite_eq {sc : ℕ} (hs : 0 < sc) {x : Fin (n + 1) → ℤ}
    (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X) (σ : SignedPerm (Fin (n + 1))) (α : s) :
    ∃ u : CoverSpinor X sc s, coverSpinorSite sc u = x ∧ u.2.2.1 = σ ∧ u.2.2.2 = α := by
  have hsc : (0 : ℤ) < sc := by exact_mod_cast hs
  refine ⟨(⟨_, hx⟩, fun ν ↦ ⟨(x ν % (sc : ℤ)).toNat, ?_⟩, σ, α), funext fun ν ↦ ?_, rfl, rfl⟩
  · have h1 := Int.emod_nonneg (x ν) hsc.ne'
    have h2 := Int.emod_lt_of_pos (x ν) hsc
    omega
  · change (sc : ℤ) * (x ν / (sc : ℤ)) + (((x ν % (sc : ℤ)).toNat : ℕ) : ℤ) = x ν
    rw [Int.toNat_of_nonneg (Int.emod_nonneg (x ν) hsc.ne')]
    exact Int.mul_ediv_add_emod (x ν) sc

/-- **The cube of a covering site of `X` lies in `X`.** -/
theorem coverSpinorSite_ediv_mem {sc : ℕ} (hs : 0 < sc) (t : CoverSpinor X sc s) :
    (fun ν ↦ coverSpinorSite sc t ν / (sc : ℤ)) ∈ X := by
  have hsc : (0 : ℤ) < sc := by exact_mod_cast hs
  have h : (fun ν ↦ coverSpinorSite sc t ν / (sc : ℤ)) = t.1.1 := funext fun ν ↦ by
    change ((sc : ℤ) * t.1.1 ν + ((t.2.1 ν : ℕ) : ℤ)) / (sc : ℤ) = t.1.1 ν
    rw [show (sc : ℤ) * t.1.1 ν + ((t.2.1 ν : ℕ) : ℤ) = ((t.2.1 ν : ℕ) : ℤ) + sc * t.1.1 ν by
        ring, Int.add_mul_ediv_left _ _ hsc.ne',
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (t.2.1 ν).2), zero_add]
  rw [h]
  exact t.1.2

/-- **The chart sites of a corner of `Z` are reductions of one lattice site over `Z`**: for a
covering polymer `Z` of spread at most `K₁ - 2`, a cube `c ∈ Z` whose neighbours reduce into
`pr₁ Z`, blocks of side `a ∣ sc` and a site `y` of the window, the chart sites of `c` on the two
tori are the reductions of the lattice site `sc c + ⌊sc/2⌋ + d(y)`, whose cube is within one of
`c` (`abs_chartSite_ediv_sub_le_one`), hence in `Z` (`cubeNeighbours_torusCast_subset_iff`). -/
theorem exists_torusCast_eq_chartSite_of_cubeNeighbours_subset {a J sc K₁ K₂ : ℕ} [NeZero K₁]
    [NeZero K₂] (hs : 0 < sc) (ha : a ∣ sc) (hJ₁ : a * J ≤ sc + a * (sc / 2 / a))
    (hJ₂ : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc) {Z : Finset (Fin (n + 1) → ℤ)}
    (hZ₁ : ∀ c ∈ Z, ∀ c' ∈ Z, ∀ ν, |c ν - c' ν| + 2 ≤ K₁) {c : Fin (n + 1) → ℤ} (hc : c ∈ Z)
    (hcn : cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁))
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : ∀ ν, (y ν).val < chartWidth a J) :
    ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Z ∧
      chartSite (ZMod.torusCast (sc * K₁)) a J sc (ZMod.torusCast K₁ c) y =
        ZMod.torusCast (sc * K₁) x ∧
      chartSite (ZMod.torusCast (sc * K₂)) a J sc (ZMod.torusCast K₂ c) y =
        ZMod.torusCast (sc * K₂) x := by
  refine ⟨fun ν ↦ (sc : ℤ) * c ν + ((sc / 2 : ℕ) : ℤ) +
    chartOffset a J sc (ZMod.torusCast K₁ c) y ν, ?_, chartSite_eq_torusCast_of_cast c y, ?_⟩
  · have he := abs_chartSite_ediv_sub_le_one (K := K₁) hs ha hJ₁ hJ₂ c hy
    have hmem := (cubeNeighbours_torusCast_subset_iff hZ₁ hc).1 hcn _ he
    refine (congrArg (· ∈ Z) (funext fun ν ↦ ?_)).mp hmem
    simp only [Pi.add_apply]
    ring
  · rw [chartSite_eq_torusCast_of_cast,
      chartOffset_eq_of_dvd ha (ZMod.torusCast K₂ c) (ZMod.torusCast K₁ c) y]

end Sites

/-! ### The polymer propagators at data agreeing over a covering polymer -/

section Families

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq B₂]
  [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
  {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁} {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂}
  {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂} {X : Finset (Fin (n + 1) → ℤ)} {ψL₁ : B₁ → ℂˣ}
  {ψL₂ : B₂ → ℂˣ} {z₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
  {z₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
  {ψ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
  {ψ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}

/-- **The polymer propagators of the penalized operator at data agreeing over a covering polymer**
(QED3.tex 31a47c5 prop:rgcov-supported-rows l.13121–13124): on two tori of sides `sc K_i` with
aligned unit blocks `β_i` of side `ℓ₁` (onto) and coarse blocks `π_i ∘ β_i` of side `L ℓ₁ ∣ sc`
(odd quotient, `4 L ℓ₁ < sc`, `3 sc + L ℓ₁ ≤ sc K_i`), let `X` be a covering polymer of spread at
most `K_i - 2` and let the data agree over `X`: the link fields on the links based at, the fine
phases at, and the coarse phases at the unit blocks of the reductions of every lattice site whose
cube lies in `X`. Then for every `Z ⊆ X` and every penalty coefficient function the right, left
and symmetrized polymer propagators of `penalizedOperatorC` at `pr_i Z` restrict equally to the
covering spinors of `X`. The chart hypotheses of
`submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_cover` are derived: the chart sites of
a corner of `Z` are reductions of lattice sites over `Z`
(`exists_torusCast_eq_chartSite_of_cubeNeighbours_subset`), and the fine means are block means
of the phases (`blockLiftUnits_mul_blockAverageUnits`,
`blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits`). No analytic hypothesis. -/
theorem submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_data
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc)
    (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ) (Γ : Matrix s s ℂ) (cf : Bool × Bool → ℂ)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        z₂ (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast (sc * K₁) x, σ) = ψ₂ (ZMod.torusCast (sc * K₂) x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast (sc * K₁) x)) = ψL₂ (β₂ (ZMod.torusCast (sc * K₂) x)))
    {Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X) :
    (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
            cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
            cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂ ψL₂ z₂ ψ₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) ∧
      (perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
            cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
            cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂ ψL₂ z₂ ψ₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) ∧
      (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
            cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
            cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂ ψL₂ z₂ ψ₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  have hs : 0 < sc := NeZero.pos sc
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hJ := chartBounds_three_mul_div_two hdvd hodd
  have hE₁ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₁
  have hE₂ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₂
  have hZ₁ : ∀ c ∈ Z, ∀ c' ∈ Z, ∀ ν, |c ν - c' ν| + 2 ≤ K₁ :=
    fun c hc c' hc' ν ↦ hX₁ c (hZX hc) c' (hZX hc') ν
  have hsite : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ y ∈ chartWindow (n := n) (sc * K₁) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2),
      ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧
        chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
            (ZMod.torusCast K₁ c) y = ZMod.torusCast (sc * K₁) x ∧
          chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
            (ZMod.torusCast K₂ c) y = ZMod.torusCast (sc * K₂) x := fun c hc hcn y hy ↦ by
    obtain ⟨x, hx, h1, h2⟩ := exists_torusCast_eq_chartSite_of_cubeNeighbours_subset (K₂ := K₂)
      hs hdvd hJ.1 hJ.2 hZ₁ hc hcn (fun ν ↦ ((Finset.mem_filter.1 hy).2 ν).1)
    exact ⟨x, hZX hx, h1, h2⟩
  have hψc : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ y ∈ chartWindow (n := n) (sc * K₁) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2), ∀ σ,
      ψ₁ (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
          (ZMod.torusCast K₁ c) y, σ) =
        ψ₂ (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
          (ZMod.torusCast K₂ c) y, σ) := fun c hc hcn y hy σ ↦ by
    obtain ⟨x, hx, h1, h2⟩ := hsite c hc hcn y hy
    rw [h1, h2]
    exact hψ x hx σ
  have hψLc : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ y ∈ chartWindow (n := n) (sc * K₁) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2), ∀ σ,
      ψL₁ (β₁ (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
            (ZMod.torusCast K₁ c) y)) *
          ψ₁ (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
            (ZMod.torusCast K₁ c) y, σ) =
        ψL₂ (β₂ (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
            (ZMod.torusCast K₂ c) y)) *
          ψ₂ (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
            (ZMod.torusCast K₂ c) y, σ) := fun c hc hcn y hy σ ↦ by
    obtain ⟨x, hx, h1, h2⟩ := hsite c hc hcn y hy
    rw [h1, h2, hψL x hx, hψ x hx σ]
  refine submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_cover γ w ρ rfl hdvd hodd hsc
    hN3₁ hN3₂ hZX hX₁ hX₂ hπ₁ hπ₂ M Γ cf (fun c hc hcn y hy μ ↦ ?_)
    (fun c hc hcn x y hx hy ↦ ?_) (fun c hc hcn x y hx hy ↦ ?_)
  · obtain ⟨x, hx, h1, h2⟩ := hsite c hc hcn y hy
    rw [h1, h2]
    exact hz x hx μ
  · rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits]
    exact blockMeanUnits_apply_chartIndex_eq_of_chart_of_dvd hβ₁ hβ₂ hℓ (dvd_mul_left ℓ₁ L) hE₁
      hE₂ (hψc c hc hcn) hx hy
  · rw [blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits (s := s) _
        (hβ₁.card_filter_fst_eq hℓ hs₁) π₁ ψ₁ ψL₁,
      blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits (s := s) _
        (hβ₂.card_filter_fst_eq hℓ hs₂) π₂ ψ₂ ψL₂]
    exact blockMeanUnits_apply_chartIndex_eq_of_chart hπ₁ hπ₂ hE₁ hE₂ (hψLc c hc hcn) hx hy

end Families

/-! ### The block maps at the covering spinors -/

section Blocks

variable {n : ℕ} {s : Type*} [DecidableEq s] {ℓ₁ sc K₁ K₂ : ℕ} [NeZero sc]
  [NeZero K₁] [NeZero K₂] {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
  {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁} {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂}
  {X : Finset (Fin (n + 1) → ℤ)}
  {ψ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
  {ψ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}

/-- **The rows of the block averages at the unit block of a lattice site over `X`** (QED3.tex
31a47c5 l.13208: "the rows of `𝒬_k, 𝒬_k^♯` involve only one `Δ_y`"): on two tori with aligned
unit blocks of side `ℓ₁ ∣ sc` (onto) and phases agreeing over `X`, the row of `𝒬_i` at the unit
block of the reduction of a lattice site `x` over `X` lies over the covering spinors of `X`
(`mem_range_coverSpinor_of_isTorusBlocks_eq`) and the two rows agree there
(`IsTorusBlocks.apply_coverSpinor_eq_iff`). -/
theorem blockAverageUnits_apply_coverSpinor_eq (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁) (hs₂ : Surjective β₂) (hℓ : 0 < ℓ₁)
    (hℓsc : ℓ₁ ∣ sc) (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast (sc * K₁) x, σ) = ψ₂ (ZMod.torusCast (sc * K₂) x, σ))
    {x : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X) (α : s) :
    (∀ v, blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
        SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ (β₁ (ZMod.torusCast (sc * K₁) x), α) v ≠ 0 →
        v ∈ Set.range (coverSpinor (X := X) (s := s) sc K₁)) ∧
      (∀ v, blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
        SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ (β₂ (ZMod.torusCast (sc * K₂) x), α) v ≠ 0 →
        v ∈ Set.range (coverSpinor (X := X) (s := s) sc K₂)) ∧
      ∀ t : CoverSpinor X sc s,
        blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ (β₁ (ZMod.torusCast (sc * K₁) x), α)
            (coverSpinor sc K₁ t) =
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ (β₂ (ZMod.torusCast (sc * K₂) x), α)
            (coverSpinor sc K₂ t) := by
  have hs : 0 < sc := NeZero.pos sc
  obtain ⟨u, hu, -, -⟩ := exists_coverSpinorSite_eq (X := X) (s := s) hs hx 1 α
  have hu₁ : (coverSpinor sc K₁ u).1.1 = ZMod.torusCast (sc * K₁) x :=
    congrArg (ZMod.torusCast (sc * K₁)) hu
  have hu₂ : (coverSpinor sc K₂ u).1.1 = ZMod.torusCast (sc * K₂) x :=
    congrArg (ZMod.torusCast (sc * K₂)) hu
  refine ⟨fun v h ↦ ?_, fun v h ↦ ?_, fun t ↦ ?_⟩
  · simp only [blockAverageUnits_apply] at h
    have hb : β₁ v.1.1 = β₁ (ZMod.torusCast (sc * K₁) x) := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact mem_range_coverSpinor_of_isTorusBlocks_eq hβ₁ hℓ hℓsc u
      (hb.trans (congrArg β₁ hu₁).symm)
  · simp only [blockAverageUnits_apply] at h
    have hb : β₂ v.1.1 = β₂ (ZMod.torusCast (sc * K₂) x) := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact mem_range_coverSpinor_of_isTorusBlocks_eq hβ₂ hℓ hℓsc u
      (hb.trans (congrArg β₂ hu₂).symm)
  · have hφ : ψ₁ (coverSpinor sc K₁ t).1 = ψ₂ (coverSpinor sc K₂ t).1 :=
      hψ _ (coverSpinorSite_ediv_mem hs t) t.2.2.1
    have ht := IsTorusBlocks.apply_coverSpinor_eq_iff (s := s) hβ₁ hβ₂ hℓ
      (Nat.le_of_dvd hs hℓsc) hX₁ hX₂ t u
    rw [hu₁, hu₂] at ht
    simp only [blockAverageUnits_apply]
    by_cases hc : β₁ (coverSpinor sc K₁ t).1.1 = β₁ (ZMod.torusCast (sc * K₁) x) ∧
        (coverSpinor sc K₁ t).2 = α
    · have hc₂ : β₂ (coverSpinor sc K₂ t).1.1 = β₂ (ZMod.torusCast (sc * K₂) x) ∧
          (coverSpinor sc K₂ t).2 = α := ⟨ht.1 hc.1, hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc₂, hφ]
      simp only [hβ₂.card_filter_fst_eq hℓ hs₂, hβ₁.card_filter_fst_eq hℓ hs₁]
    · have hc₂ : ¬(β₂ (coverSpinor sc K₂ t).1.1 = β₂ (ZMod.torusCast (sc * K₂) x) ∧
          (coverSpinor sc K₂ t).2 = α) := fun h' ↦ hc ⟨ht.2 h'.1, h'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc₂]

/-- **The columns of the block lifts at the unit block of a lattice site over `X`**: as
`blockAverageUnits_apply_coverSpinor_eq` for `𝒬♯_i`. -/
theorem blockLiftUnits_apply_coverSpinor_eq (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hℓ : 0 < ℓ₁) (hℓsc : ℓ₁ ∣ sc)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast (sc * K₁) x, σ) = ψ₂ (ZMod.torusCast (sc * K₂) x, σ))
    {x : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X) (α : s) :
    (∀ v, blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
        SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ v (β₁ (ZMod.torusCast (sc * K₁) x), α) ≠ 0 →
        v ∈ Set.range (coverSpinor (X := X) (s := s) sc K₁)) ∧
      (∀ v, blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
        SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ v (β₂ (ZMod.torusCast (sc * K₂) x), α) ≠ 0 →
        v ∈ Set.range (coverSpinor (X := X) (s := s) sc K₂)) ∧
      ∀ t : CoverSpinor X sc s,
        blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ (coverSpinor sc K₁ t)
            (β₁ (ZMod.torusCast (sc * K₁) x), α) =
          blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ (coverSpinor sc K₂ t)
            (β₂ (ZMod.torusCast (sc * K₂) x), α) := by
  have hs : 0 < sc := NeZero.pos sc
  obtain ⟨u, hu, -, -⟩ := exists_coverSpinorSite_eq (X := X) (s := s) hs hx 1 α
  have hu₁ : (coverSpinor sc K₁ u).1.1 = ZMod.torusCast (sc * K₁) x :=
    congrArg (ZMod.torusCast (sc * K₁)) hu
  have hu₂ : (coverSpinor sc K₂ u).1.1 = ZMod.torusCast (sc * K₂) x :=
    congrArg (ZMod.torusCast (sc * K₂)) hu
  refine ⟨fun v h ↦ ?_, fun v h ↦ ?_, fun t ↦ ?_⟩
  · simp only [blockLiftUnits_apply] at h
    have hb : β₁ v.1.1 = β₁ (ZMod.torusCast (sc * K₁) x) := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact mem_range_coverSpinor_of_isTorusBlocks_eq hβ₁ hℓ hℓsc u
      (hb.trans (congrArg β₁ hu₁).symm)
  · simp only [blockLiftUnits_apply] at h
    have hb : β₂ v.1.1 = β₂ (ZMod.torusCast (sc * K₂) x) := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact mem_range_coverSpinor_of_isTorusBlocks_eq hβ₂ hℓ hℓsc u
      (hb.trans (congrArg β₂ hu₂).symm)
  · have hφ : ψ₁ (coverSpinor sc K₁ t).1 = ψ₂ (coverSpinor sc K₂ t).1 :=
      hψ _ (coverSpinorSite_ediv_mem hs t) t.2.2.1
    have ht := IsTorusBlocks.apply_coverSpinor_eq_iff (s := s) hβ₁ hβ₂ hℓ
      (Nat.le_of_dvd hs hℓsc) hX₁ hX₂ t u
    rw [hu₁, hu₂] at ht
    simp only [blockLiftUnits_apply]
    by_cases hc : β₁ (coverSpinor sc K₁ t).1.1 = β₁ (ZMod.torusCast (sc * K₁) x) ∧
        (coverSpinor sc K₁ t).2 = α
    · have hc₂ : β₂ (coverSpinor sc K₂ t).1.1 = β₂ (ZMod.torusCast (sc * K₂) x) ∧
          (coverSpinor sc K₂ t).2 = α := ⟨ht.1 hc.1, hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc₂, hφ]
    · have hc₂ : ¬(β₂ (coverSpinor sc K₂ t).1.1 = β₂ (ZMod.torusCast (sc * K₂) x) ∧
          (coverSpinor sc K₂ t).2 = α) := fun h' ↦ hc ⟨ht.2 h'.1, h'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc₂]

end Blocks

/-! ### The local Dirac primitives and the mean field over a covering polymer -/

section Primitive

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq B₂]
  [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
  {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁} {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂}
  {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂} {X : Finset (Fin (n + 1) → ℤ)} {ψL₁ : B₁ → ℂˣ}
  {ψL₂ : B₂ → ℂˣ} {z₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
  {z₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
  {ψ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
  {ψ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}

/-- **The local Dirac primitives of two tori agree over a covering polymer** (QED3.tex 31a47c5
prop:rgcov-supported-rows l.13121–13124: "`M_k(X̃, ·)`, `k ≥ 1`, ... agree for connected
`X̃ ⊆ Ỹ` and connections agreeing on bonds meeting `X̃`"; proof of thm:rgcov-step-comparison
l.13261–13262): under the hypotheses of
`submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_data` (aligned blocks, a covering
polymer `X` of spread at most `K_i - 2`, data `(z_i, ψ_i, ψ_{L,i})` agreeing over `X`), for every
`Z ⊆ X` the entries of `M(pr₁ Z)` and `M(pr₂ Z)` (`weakenedDiracPrimitive`,
`M = a b² 𝒬 S_∞^{sy} 𝒬♯`) at the unit blocks of the reductions of any two lattice sites `x`, `x'`
over `X` agree. The rows of `𝒬_i` and the columns of `𝒬♯_i` at those unit blocks lie over the
covering spinors, where they agree (`blockAverageUnits_apply_coverSpinor_eq`,
`blockLiftUnits_apply_coverSpinor_eq`), and so do the symmetrized polymer propagators; then
`mul_mul_apply_eq_of_submatrix_eq`. NO summability, smallness or majorant hypothesis. -/
theorem weakenedDiracPrimitive_apply_eq_of_cover
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc)
    (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ) (Γ : Matrix s s ℂ) (a b : ℝ)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        z₂ (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast (sc * K₁) x, σ) = ψ₂ (ZMod.torusCast (sc * K₂) x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast (sc * K₁) x)) = ψL₂ (β₂ (ZMod.torusCast (sc * K₂) x)))
    {Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X) {x x' : Fin (n + 1) → ℤ}
    (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X) (hx' : (fun ν ↦ x' ν / (sc : ℤ)) ∈ X) (α α' : s) :
    weakenedDiracPrimitive γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁
        ψL₁ a b z₁ ψ₁ (Z.image (ZMod.torusCast K₁)) (β₁ (ZMod.torusCast (sc * K₁) x), α)
        (β₁ (ZMod.torusCast (sc * K₁) x'), α') =
      weakenedDiracPrimitive γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂
        ψL₂ a b z₂ ψ₂ (Z.image (ZMod.torusCast K₂)) (β₂ (ZMod.torusCast (sc * K₂) x), α)
        (β₂ (ZMod.torusCast (sc * K₂) x'), α') := by
  have hs : 0 < sc := NeZero.pos sc
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hℓdvd : ℓ₁ ∣ sc := (dvd_mul_left ℓ₁ L).trans hdvd
  obtain ⟨hQ₁, hQ₂, hQ⟩ := blockAverageUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hs₁ hs₂ hℓ
    hℓdvd hX₁ hX₂ hψ hx α
  obtain ⟨hQ₁', hQ₂', hQ'⟩ := blockLiftUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hℓ hℓdvd
    hX₁ hX₂ hψ hx' α'
  have hG := (submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_data γ w ρ hdvd hodd
    hsc hN3₁ hN3₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ (fun _ ↦ ((a * b : ℝ) : ℂ)) hX₁ hX₂ hz hψ hψL
    hZX).2.2
  unfold weakenedDiracPrimitive
  rw [Matrix.smul_apply, Matrix.smul_apply]
  exact congrArg (((a * b ^ 2 : ℝ) : ℂ) • ·) (mul_mul_apply_eq_of_submatrix_eq
    (coverSpinor_injective hs hX₁) (coverSpinor_injective hs hX₂) hQ₁ hQ₂ hQ₁' hQ₂' hQ hG hQ')

/-- **The rows of the weakened mean fields of two tori agree over a covering polymer** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13259–13261: "the supported-row lemma identifies
`H_k` ... at all rows used"; prop:rgcov-supported-rows l.13113–13116 for the parameters): under
the hypotheses of `weakenedDiracPrimitive_apply_eq_of_cover`, at parameters `t_i` vanishing off
the reductions of `X` and agreeing along the lift, the entries of `H(t_i) = a b S_∞(t_i) 𝒬♯` at
the row of the reduction of a lattice site `x` over `X` (any chamber label and spin) and the
column of the unit block of the reduction of a lattice site `x'` over `X` agree
(`weakenedSum_apply_eq_of_cover`, the right polymer propagators, `mul_apply_eq_of_col_support`).
NO summability, smallness or majorant hypothesis. -/
theorem weakenedMeanField_apply_eq_of_cover
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc)
    (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ) (Γ : Matrix s s ℂ) (a b : ℝ)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        z₂ (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast (sc * K₁) x, σ) = ψ₂ (ZMod.torusCast (sc * K₂) x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast (sc * K₁) x)) = ψL₂ (β₂ (ZMod.torusCast (sc * K₂) x)))
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ c, c ∉ X.image (ZMod.torusCast K₁) → t₁ c = 0)
    (ht₂ : ∀ c, c ∉ X.image (ZMod.torusCast K₂) → t₂ c = 0)
    (ht : ∀ c ∈ X, t₁ (ZMod.torusCast K₁ c) = t₂ (ZMod.torusCast K₂ c))
    {x x' : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X)
    (hx' : (fun ν ↦ x' ν / (sc : ℤ)) ∈ X) (σ : SignedPerm (Fin (n + 1))) (α α' : s) :
    weakenedMeanField γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b
        z₁ ψ₁ t₁ ((ZMod.torusCast (sc * K₁) x, σ), α) (β₁ (ZMod.torusCast (sc * K₁) x'), α') =
      weakenedMeanField γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a
        b z₂ ψ₂ t₂ ((ZMod.torusCast (sc * K₂) x, σ), α)
        (β₂ (ZMod.torusCast (sc * K₂) x'), α') := by
  have hs : 0 < sc := NeZero.pos sc
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hℓdvd : ℓ₁ ∣ sc := (dvd_mul_left ℓ₁ L).trans hdvd
  obtain ⟨u, hu, hσ, hα⟩ := exists_coverSpinorSite_eq (X := X) (s := s) hs hx σ α
  have hr₁ : coverSpinor (X := X) sc K₁ u = ((ZMod.torusCast (sc * K₁) x, σ), α) := by
    change ((ZMod.torusCast (sc * K₁) (coverSpinorSite sc u), u.2.2.1), u.2.2.2) = _
    rw [hu, hσ, hα]
  have hr₂ : coverSpinor (X := X) sc K₂ u = ((ZMod.torusCast (sc * K₂) x, σ), α) := by
    change ((ZMod.torusCast (sc * K₂) (coverSpinorSite sc u), u.2.2.1), u.2.2.2) = _
    rw [hu, hσ, hα]
  obtain ⟨hQ₁', hQ₂', hQ'⟩ := blockLiftUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hℓ hℓdvd
    hX₁ hX₂ hψ hx' α'
  unfold weakenedMeanField
  rw [Matrix.smul_apply, Matrix.smul_apply]
  refine congrArg (((a * b : ℝ) : ℂ) • ·) (mul_apply_eq_of_col_support
    (coverSpinor_injective hs hX₁) (coverSpinor_injective hs hX₂) hQ₁' hQ₂' (fun t' ↦ ?_) hQ')
  rw [← hr₁, ← hr₂]
  refine weakenedSum_apply_eq_of_cover hX₁ hX₂ ht₁ ht₂ ht fun Z hZX ↦ ?_
  exact congrFun (congrFun (submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_data γ w ρ
    hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ (fun _ ↦ ((a * b : ℝ) : ℂ)) hX₁ hX₂ hz
    hψ hψL hZX).1 u) t'

end Primitive

/-! ### The support of the local Dirac primitives over a covering polymer -/

section Support

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc] [NeZero K]
  {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]

/-- **The local Dirac primitives vanish off the unit blocks over the polymer** (FBM1 Proposition
4.1 through the block maps,
`exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero`, read on the lift): for
a covering polymer `Z` of spread at most `K - 2`, a nonzero entry
`M(pr Z)(y, y')` has `y` and `y'` at the unit blocks of the reductions of lattice sites whose
cubes lie in `Z` (`mem_range_coverSpinor_of_cosCubePartition_ne_zero`). -/
theorem exists_torusCast_eq_of_weakenedDiracPrimitive_apply_ne_zero
    (β₁ : (Fin (n + 1) → ZMod (sc * K)) → B₁) (M : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc)
    (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod (sc * K)) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod (sc * K)) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {Z : Finset (Fin (n + 1) → ℤ)} (hZ : ∀ c ∈ Z, ∀ c' ∈ Z, ∀ ν, |c ν - c' ν| + 2 ≤ K)
    {y y' : B₁ × s}
    (h : weakenedDiracPrimitive γ w ρ (ZMod.torusCast (sc * K)) L ℓ₁ β₁ M sc Γ cubeNeighbours π
      ψL a b z ψ (Z.image (ZMod.torusCast K)) y y' ≠ 0) :
    (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Z ∧
        β₁ (ZMod.torusCast (sc * K) x) = y.1) ∧
      ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Z ∧
        β₁ (ZMod.torusCast (sc * K) x) = y'.1 := by
  have hs : 0 < sc := NeZero.pos sc
  obtain ⟨⟨x₀, hx₀, k, hk, hcos⟩, ⟨x₀', hx₀', k', hk', hcos'⟩⟩ :=
    exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ h
  have key : ∀ (x₀ : Fin (n + 1) → ZMod (sc * K)) (α : s) (k : Fin (n + 1) → ZMod K),
      cubeNeighbours k ⊆ Z.image (ZMod.torusCast K) → cosCubePartition sc k x₀ ≠ 0 →
      ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Z ∧
        ZMod.torusCast (sc * K) x = x₀ := fun x₀ α k hk hcos ↦ by
    obtain ⟨u, hu⟩ := mem_range_coverSpinor_of_cosCubePartition_ne_zero (s := s)
      (z := ((x₀, 1), α)) hs hZ hk hcos
    exact ⟨coverSpinorSite sc u, coverSpinorSite_ediv_mem hs u, congrArg (fun v ↦ v.1.1) hu⟩
  obtain ⟨x, hx, rfl⟩ := key x₀ y.2 k hk hcos
  obtain ⟨x', hx', rfl⟩ := key x₀' y'.2 k' hk' hcos'
  exact ⟨⟨x, hx, hx₀⟩, ⟨x', hx', hx₀'⟩⟩

end Support

end AffineSignedPerm
