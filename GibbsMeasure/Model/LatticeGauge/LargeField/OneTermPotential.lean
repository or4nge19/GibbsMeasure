/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ActionPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.TentAction
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusLift

/-!
# The one-term substitution and the old terms of the fourth potential

YM3_main.tex (upstream `5d883a6`), §"Substitution of a local term" and §"The fourth potential"
(L40916–41166), at the step `k → k + 1` and a GIVEN shift family `𝔥` (`ShiftFamily`; the source
stages the shift so, L38999–39025):

* `liftRegion L N K M j k X`: the lift `X^↑` of a level-`j` region to level `k`, the level-`k`
  cubes containing a cube of `X` (L35429–35431); `liftRegion_succ`: `upRegion` at `k = j + 1`.
* `shiftTriple n η P (𝐀, 𝐊)`: `P ∔ (𝐀, 𝐊) = (U, (iη)⁻¹ log(e^{iη𝐀} e^{iηA′}), 𝐉 + 𝐊)`
  (L40041–40045), the logarithm the series at `1` read through the traceless part (as
  `oneStepConstraint`, ruling R2-2); witness `shiftTriple_zero_of_eq_zero`.
  `restrictShift Ξ S`: `S|_X` on the bonds meeting the sites `Ξ` of `X` (as `restrictTriple`).
* `substitutedTerm`: `Φ_Y[f](s, λ; P, 𝒜) = f(ρ_X^{k+1→j} P ∔ (λϑ𝐀_Y(s), λϑ³𝐊_Y(s))|_X)`,
  `ϑ = L^{-(k-j)}` (II-50-42, L40949–40955).
* `termDifferencePotential`: `𝕍[f](Y; 𝔲) = [Φ_Y[f](·, 1; 𝔲)]^*[𝖯_Y \ 𝖯_{X^↑} | 𝖯_{X^↑}]`
  (II-50-43, L40982–40987). PROVED (II-50-61, L40988–40990): `𝕍[f + c] = 𝕍[f]`
  (`termDifferencePotential_add_const`) and linearity in `f` (`termDifferencePotential_add`,
  `termDifferencePotential_smul`); reduction of "vanishes at `𝒜 = 0`" to the vanishing of the shift
  (`termDifferencePotential_eq_zero_of_shift_eq_zero`; the vanishing is a property of the actual
  shift, L39014, owed with it); the finite vertex formula (L41055–41059,
  `termDifferencePotential_eq_sum`).
* The octet geometry of II-52-79 (L41128–41139): `octetBaseCube` (the level-`(k-1)` cube of a
  level-`j` site `z`), `siteOctet` (`□(z)`, the eight cubes meeting its upper corner),
  `octetDomain` (`X′(z) = (□(z)^{∼5})^↑`), `IsNarrowAt` (`j < k`, `X ⊆ □(z)^{∼2}`); witnesses
  `not_isNarrowAt_of_le` ("At level `k` every domain is wide"), `isNarrowAt_empty`.
* Near lifts (L38359–38372, L41135–41138): `IsNearLift c X Z` (a set `Z` of grid cubes onto the
  cubes `X` of `(ℤ/c)^ι` inside a box of sides `< c/2`), `IsNonwrapping`, `lexFirst` (the
  lexicographically first point), `liftSites`, `nearLiftSite` (`z_X`, the projection of the first
  site of a near lift), `regionFirstSite`, `IsNarrow` (nonwrapping and narrow at `z_X`). PROVED:
  two near lifts differ by a period (`exists_eq_image_add_of_isNearLift`, L38369–38372), `z_X`
  does not depend on the near lift (`nearLiftSite_eq`, L41136–41138) and is the corner of the first
  cube of a near lift (`lexFirst_liftSites`, `nearLiftSite_eq_corner`); witnesses
  `isNearLift_empty`, `isNearLift_singleton`, `not_isNonwrapping_of_le_two`, `not_isNarrow_of_le`,
  `isNarrow_empty`.
* `oldPointedTerm`: `E_{X,z} = G^{(j)}(X, ·, z) - e_j 𝔄^t(X, ·, z)` (L41117–41118);
  `widePointedPotential`: the first family of II-52-79, `∑ 𝕍[E_{X,z}](Y; 𝔲)` over the wide
  `(j, z, X)`, `X ∈ 𝒟_j`, `z ∈ X`, `X^↑ ⊆ Y`, a summand of `𝕍′` (II-52-78).

The octet evaluation `E^□` (II-48-33) and the fourth potential `𝕍′` (II-52-78) with all four
families of II-52-79 are in `FourthPotential.lean`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator
open NormedSpace

/-! ### The lift of a region -/

section Lift

variable {ι : Type*} [Fintype ι] {L N K M : ℕ}

variable (L N K M) in
/-- **The lift of a region** `X^↑` from level `j` to level `k ≥ j` (L35429–35431, L40949): the
level-`k` cubes containing a cube of `X`, `u ↦ ⌊u / L^{k-j}⌋` on the cube labels (common corner
origin of the partitions, as `parentCube`). -/
def liftRegion (j k : ℕ) (X : Region ι L N K M j) : Region ι L N K M k :=
  X.image fun u ν ↦ (((u ν).val / L ^ (k - j) : ℕ) : ZMod _)

/-- At `k = j + 1` the lift is `upRegion` (L35429–35431). -/
theorem liftRegion_succ (j : ℕ) (X : Region ι L N K M j) :
    liftRegion L N K M j (j + 1) X = upRegion L N K M j X := by
  simp only [liftRegion, upRegion, Nat.add_sub_cancel_left, pow_one]
  rfl

end Lift

/-! ### The substitution of a shift -/

section Substitution

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable (n) in
/-- **The substitution of a shift into a triple** `P ∔ (𝐀, 𝐊)` (L40041–40045) at the spacing `η`:
`(U, (iη)⁻¹ log(e^{iη𝐀} e^{iηA′}), 𝐉 + 𝐊)`, the logarithm the series at `1` (`seriesLog`). It is
traceless where the product has determinant one and lies within distance `1` of `1` (at most three
colours, `Matrix.trace_seriesLog_eq_zero_of_det_eq_one`); the potential is read through the
traceless part (`toTraceless`), the identity there (as `oneStepConstraint`, ruling R2-2). -/
noncomputable def shiftTriple {X : Type*} (η : ℝ) (P : Triple ι n X)
    (S : Form ι n X × Form ι n X) : Triple ι n X :=
  (P.1, fun l ↦ toTraceless n ((Complex.I * (η : ℂ))⁻¹ • seriesLog ℂ
      ((expUnit (Complex.I • ((η : ℂ) • (S.1 l : Matrix n n ℂ))) *
        expUnit (Complex.I • ((η : ℂ) • (P.2.1 l : Matrix n n ℂ))) : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)),
    P.2.2 + S.2)

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness**: the zero shift leaves a triple with `A′ = 0` unchanged. -/
theorem shiftTriple_zero_of_eq_zero {X : Type*} (η : ℝ) {P : Triple ι n X} (hP : P.2.1 = 0) :
    shiftTriple n η P 0 = P := by
  refine Prod.ext rfl (Prod.ext (funext fun l ↦ ?_) (add_zero _))
  simp [shiftTriple, hP, expUnit_zero, seriesLog_one]

/-- **The restriction of a shift pair** `(𝐀, 𝐊)|_X` (II-50-42) to the bonds meeting the sites `Ξ`
of `X` (`Bd(X)`, as `restrictTriple`), `0` on the other bonds. -/
noncomputable def restrictShift {L N K : ℕ} (Ξ : Set (BareSite ι L N K))
    (S : Form ι n (BareSite ι L N K) × Form ι n (BareSite ι L N K)) :
    Form ι n (BareSite ι L N K) × Form ι n (BareSite ι L N K) := by
  classical
  exact (fun l ↦ if l.Meets (Pi.single · 1) Ξ then S.1 l else 0,
    fun l ↦ if l.Meets (Pi.single · 1) Ξ then S.2 l else 0)

/-- **The substituted term** `Φ_Y[f](s, λ; P, 𝒜)` (II-50-42, L40949–40955) of a local term `f` of
level `j` on `X`, at the step `k → k + 1` and the shift family `𝔥`:
`f(ρ_X^{k+1→j} P ∔ (λϑ𝐀_Y(s), λϑ³𝐊_Y(s))|_X)`, `ϑ = L^{-(k-j)}` (`levelSpacing`), `ρ_X^{k+1→j}`
the restriction `restrictTriple` to the sites of `X` and `∔` the substitution at the level-`j`
spacing `η_j`. The terms of the earlier array are functions of the pair (II-16-13), so `f` reads
the pair of the substituted triple at `η_j` (`triplePair`). -/
noncomputable def substitutedTerm (D : ConstructionData ι n) [NeZero D.L] (N K k j : ℕ)
    [NeZero N] (𝔥 : ShiftFamily ι n D N K k) (X : Region ι D.L N K D.M j)
    (f : Pair ι n (BareSite ι D.L N K) → ℂ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ) (a : ℂ) : ℂ :=
  f (triplePair (levelSpacing D.L j) (shiftTriple n (levelSpacing D.L j)
    (restrictTriple D N K (k + 1) j (domainSites (towerSize D.L N K) D.M D.L j X) P)
    (restrictShift (domainSites (towerSize D.L N K) D.M D.L j X)
      ((a * (levelSpacing D.L (k - j) : ℂ)) • (𝔥 Y P 𝒜 s).1,
        (a * ((levelSpacing D.L (k - j) ^ 3 : ℝ) : ℂ)) • (𝔥 Y P 𝒜 s).2))))

/-- **The one-term potential** `𝕍[f](Y; 𝔲) = [Φ_Y[f](·, 1; 𝔲)]^*[𝖯_Y \ 𝖯_{X^↑} | 𝖯_{X^↑}]`
(II-50-43, L40982–40987) at `𝔲 = (P, 𝒜)`: the starred rooted difference in the parameters of the
level-`k` cubes, rooted at the cubes of the lift `X^↑` (`liftRegion`). -/
noncomputable def termDifferencePotential (D : ConstructionData ι n) [NeZero D.L] (N K k j : ℕ)
    [NeZero N] (𝔥 : ShiftFamily ι n D N K k) (X : Region ι D.L N K D.M j)
    (f : Pair ι n (BareSite ι D.L N K) → ℂ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) : ℂ :=
  starredRootedDifference (fun s ↦ substitutedTerm D N K k j 𝔥 X f Y P 𝒜 s 1)
    (Y \ liftRegion D.L N K D.M j k X) (liftRegion D.L N K D.M j k X)

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- The starred rooted difference is additive in the function. -/
theorem starredRootedDifference_add {C : Type*} [DecidableEq C] (F G : (C → ℂ) → ℂ)
    (𝒦 𝒩 : Finset C) :
    starredRootedDifference (fun s ↦ F s + G s) 𝒦 𝒩 =
      starredRootedDifference F 𝒦 𝒩 + starredRootedDifference G 𝒦 𝒩 := by
  simp only [starredRootedDifference, rootedDifference_eq, ← sum_add_distrib, ← smul_add]
  refine sum_congr rfl fun S _ ↦ ?_
  congr 1
  ring

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- The starred rooted difference is homogeneous in the function. -/
theorem starredRootedDifference_smul {C : Type*} [DecidableEq C] (c : ℂ) (F : (C → ℂ) → ℂ)
    (𝒦 𝒩 : Finset C) :
    starredRootedDifference (fun s ↦ c * F s) 𝒦 𝒩 = c * starredRootedDifference F 𝒦 𝒩 := by
  simp only [starredRootedDifference, rootedDifference_eq, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← mul_sub, mul_smul_comm]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- The starred rooted difference does not see constants. -/
theorem starredRootedDifference_add_const {C : Type*} [DecidableEq C] (F : (C → ℂ) → ℂ) (c : ℂ)
    (𝒦 𝒩 : Finset C) :
    starredRootedDifference (fun s ↦ F s + c) 𝒦 𝒩 = starredRootedDifference F 𝒦 𝒩 := by
  simp only [starredRootedDifference, add_sub_add_right_eq_sub]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- The alternating count `∑_{S ⊆ K} (-1)^{#K - #S}` is `1` at `K = ∅` and `0` otherwise. -/
theorem sum_powerset_neg_one_pow_card_sub {C : Type*} [DecidableEq C] (K : Finset C) :
    ∑ S ∈ K.powerset, (-1 : ℤ) ^ (#K - #S) = if K = ∅ then 1 else 0 := by
  rw [← sum_powerset_neg_one_pow_card]
  refine Finset.sum_nbij' (fun S ↦ K \ S) (fun U ↦ K \ U) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_powerset.2 sdiff_subset
  · intro U _
    exact mem_powerset.2 sdiff_subset
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)
  · intro U hU
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hU)
  · intro S hS
    rw [card_sdiff_of_subset (mem_powerset.1 hS)]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The finite vertex formula of a starred rooted difference**: for `R ⊆ Y`,
`F^*[Y \ R | R] = ∑_{R ⊆ W ⊆ Y} (-1)^{#Y - #W} F(𝟏_W) - 𝟏_{Y = R} F(0)`. -/
theorem starredRootedDifference_eq_sum {C : Type*} [DecidableEq C] (F : (C → ℂ) → ℂ)
    {R Y : Finset C} (h : R ⊆ Y) :
    starredRootedDifference F (Y \ R) R =
      ∑ W ∈ Y.powerset with R ⊆ W, (-1 : ℤ) ^ (#Y - #W) • F (Set.indicator (↑W) 1) -
        if Y = R then F 0 else 0 := by
  rw [starredRootedDifference, rootedDifference_eq]
  simp only [smul_sub, sum_sub_distrib]
  congr 1
  · refine Finset.sum_nbij' (fun S ↦ S ∪ R) (fun W ↦ W \ R) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_powerset] at hS
      rw [mem_filter, mem_powerset]
      exact ⟨union_subset (hS.trans sdiff_subset) h, subset_union_right⟩
    · intro W hW
      rw [mem_filter, mem_powerset] at hW
      rw [mem_powerset]
      exact sdiff_subset_sdiff hW.1 subset_rfl
    · intro S hS
      rw [mem_powerset] at hS
      exact union_sdiff_cancel_right (disjoint_of_subset_left hS sdiff_disjoint)
    · intro W hW
      rw [mem_filter] at hW
      exact sdiff_union_of_subset hW.2
    · intro S hS
      rw [mem_powerset] at hS
      have hd : Disjoint S R := disjoint_of_subset_left hS sdiff_disjoint
      rw [card_sdiff_of_subset h, card_union_of_disjoint hd, Nat.sub_sub, add_comm (#R)]
  · rw [← sum_smul, sum_powerset_neg_one_pow_card_sub]
    have hYR : Y \ R = ∅ ↔ Y = R :=
      sdiff_eq_empty_iff_subset.trans ⟨fun h' ↦ subset_antisymm h' h, fun h' ↦ h' ▸ subset_rfl⟩
    by_cases hY : Y = R
    · simp [hY]
    · simp [mt hYR.1 hY, hY]

/-- **The finite vertex formula of the one-term potential** (L41055–41059): for `X^↑ ⊆ Y`,
`𝕍[f](Y) = ∑_{X^↑ ⊆ W ⊆ Y} (-1)^{#Y - #W} f(T_W) - 𝟏_{Y = X^↑} f(T_∅)`,
`T_W = ρ_X P ∔ 𝔥_Y(𝟏_W)|_X` (with the factors `ϑ`, `ϑ³` of II-50-42). -/
theorem termDifferencePotential_eq_sum (D : ConstructionData ι n) [NeZero D.L] (N K k j : ℕ)
    [NeZero N] (𝔥 : ShiftFamily ι n D N K k) (X : Region ι D.L N K D.M j)
    (f : Pair ι n (BareSite ι D.L N K) → ℂ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (h : liftRegion D.L N K D.M j k X ⊆ Y) :
    termDifferencePotential D N K k j 𝔥 X f Y P 𝒜 =
      ∑ W ∈ Y.powerset with liftRegion D.L N K D.M j k X ⊆ W, (-1 : ℤ) ^ (#Y - #W) •
          substitutedTerm D N K k j 𝔥 X f Y P 𝒜 (Set.indicator (↑W) 1) 1 -
        if Y = liftRegion D.L N K D.M j k X then substitutedTerm D N K k j 𝔥 X f Y P 𝒜 0 1
        else 0 :=
  starredRootedDifference_eq_sum _ h

/-- **`𝕍[f + c] = 𝕍[f]`** for every constant `c` (II-50-61, L40988–40990). -/
theorem termDifferencePotential_add_const (D : ConstructionData ι n) [NeZero D.L] (N K k j : ℕ)
    [NeZero N] (𝔥 : ShiftFamily ι n D N K k) (X : Region ι D.L N K D.M j)
    (f : Pair ι n (BareSite ι D.L N K) → ℂ) (c : ℂ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) :
    termDifferencePotential D N K k j 𝔥 X (fun Q ↦ f Q + c) Y P 𝒜 =
      termDifferencePotential D N K k j 𝔥 X f Y P 𝒜 :=
  starredRootedDifference_add_const _ c _ _

/-- **`𝕍[f]` is additive in `f`** (II-50-61, L40988: "linear in `f`"). -/
theorem termDifferencePotential_add (D : ConstructionData ι n) [NeZero D.L] (N K k j : ℕ)
    [NeZero N] (𝔥 : ShiftFamily ι n D N K k) (X : Region ι D.L N K D.M j)
    (f g : Pair ι n (BareSite ι D.L N K) → ℂ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) :
    termDifferencePotential D N K k j 𝔥 X (fun Q ↦ f Q + g Q) Y P 𝒜 =
      termDifferencePotential D N K k j 𝔥 X f Y P 𝒜 +
        termDifferencePotential D N K k j 𝔥 X g Y P 𝒜 :=
  starredRootedDifference_add _ _ _ _

/-- **`𝕍[f]` is homogeneous in `f`** (II-50-61, L40988: "linear in `f`"). -/
theorem termDifferencePotential_smul (D : ConstructionData ι n) [NeZero D.L] (N K k j : ℕ)
    [NeZero N] (𝔥 : ShiftFamily ι n D N K k) (X : Region ι D.L N K D.M j)
    (c : ℂ) (f : Pair ι n (BareSite ι D.L N K) → ℂ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) :
    termDifferencePotential D N K k j 𝔥 X (fun Q ↦ c * f Q) Y P 𝒜 =
      c * termDifferencePotential D N K k j 𝔥 X f Y P 𝒜 :=
  starredRootedDifference_smul c _ _ _

/-- **Reduction of "`𝕍[f]` vanishes at `𝒜 = 0`"** (II-50-61, L40988) to the vanishing of the
shift ("It vanishes at `s = 0`", L39014, and at `𝒜 = 0` by its bound, a property of the actual
shift owed with it): if `𝔥_Y(s; P, 𝒜) = 0` for every `s`, then `𝕍[f](Y; P, 𝒜) = 0`. -/
theorem termDifferencePotential_eq_zero_of_shift_eq_zero (D : ConstructionData ι n) [NeZero D.L]
    (N K k j : ℕ) [NeZero N] (𝔥 : ShiftFamily ι n D N K k) (X : Region ι D.L N K D.M j)
    (f : Pair ι n (BareSite ι D.L N K) → ℂ) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) (h : ∀ s, 𝔥 Y P 𝒜 s = 0) :
    termDifferencePotential D N K k j 𝔥 X f Y P 𝒜 = 0 := by
  have hc : (fun s ↦ substitutedTerm D N K k j 𝔥 X f Y P 𝒜 s 1 -
      substitutedTerm D N K k j 𝔥 X f Y P 𝒜 0 1) = fun _ ↦ 0 := by
    funext s
    rw [sub_eq_zero]
    simp only [substitutedTerm, h]
  rw [termDifferencePotential, starredRootedDifference, hc, rootedDifference_eq]
  simp

end Substitution

/-! ### The octet of a site and the old pointed terms -/

section Octet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N K M : ℕ}

variable (L N K M) in
/-- **The cube of a site at level `k - 1`** (L41128–41129): the label of the unique level-`(k - 1)`
partition cube containing the level-`j` site `z` (side `M L^{k-1-j}` in level-`j` units). -/
def octetBaseCube (k j : ℕ) (z : ι → ZMod (towerSize L N (K - j))) : Cubes ι L N K M (k - 1) :=
  cubeIndex (M * L ^ (k - 1 - j)) (cubeCount (towerSize L N K) M L (k - 1)) z

variable (L N K M) in
/-- **The octet** `□(z)` of a level-`j` site (L41128–41130; an octet of level `k` is the union of
the eight cubes of `π_{k-1}` meeting a vertex, L40305–40306): the cubes `q + t`, `t ∈ {0, 1}^ι`,
meeting the upper corner of the level-`(k - 1)` cube `q` containing `z`. -/
def siteOctet (k j : ℕ) (z : ι → ZMod (towerSize L N (K - j))) : Region ι L N K M (k - 1) :=
  (Fintype.piFinset fun _ : ι ↦ ({0, 1} : Finset ℕ)).image
    fun t ν ↦ octetBaseCube L N K M k j z ν + ((t ν : ℕ) : ZMod _)

variable (L N K M) in
/-- **The octet domain** `X′(z) = (□(z)^{∼5})^↑` (L41130–41131), a level-`k` region: the lift of
the fivefold touching enlargement of the octet. -/
def octetDomain (k j : ℕ) (z : ι → ZMod (towerSize L N (K - j))) : Region ι L N K M k :=
  liftRegion L N K M (k - 1) k ((touchRegion L N K M (k - 1))^[5] (siteOctet L N K M k j z))

variable (L N K M) in
/-- **Narrow at a site** (L41132–41133): a level-`j` region `X` is narrow at `z` if `j < k` and
`X ⊆ □(z)^{∼2}`, the inclusion of their bare sites; it is wide at `z` otherwise. -/
def IsNarrowAt (k j : ℕ) (z : ι → ZMod (towerSize L N (K - j))) (X : Region ι L N K M j) :
    Prop :=
  j < k ∧ domainSites (towerSize L N K) M L j X ⊆
    domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[2] (siteOctet L N K M k j z))

/-- **Witness**: "At level `k` every domain is wide" (L41139); for `k ≤ j` nothing is narrow (so
the narrow families are empty for `k = 1`, L41162). -/
theorem not_isNarrowAt_of_le {k j : ℕ} (h : k ≤ j) (z : ι → ZMod (towerSize L N (K - j)))
    (X : Region ι L N K M j) : ¬ IsNarrowAt L N K M k j z X :=
  fun hX ↦ absurd hX.1 (not_lt.2 h)

/-- **Witness**: below level `k` the empty region is narrow at every site. -/
theorem isNarrowAt_empty {k j : ℕ} (h : j < k) (z : ι → ZMod (towerSize L N (K - j))) :
    IsNarrowAt L N K M k j z ∅ :=
  ⟨h, by simp [domainSites, cubeSites]⟩

end Octet

/-! ### Near lifts and the first site of a nonwrapping domain -/

section NearLift

variable {ι : Type*} [Fintype ι]

/-- **A near lift** of a set `X` of cubes of the torus `(ℤ/c)^ι` (L38359–38365; for domains
L64069–64071: "an infinite-grid domain … contained in a box with all side lengths strictly less
than `ℓ/2`"): a finite set `Z` of cubes of the grid `ℤ^ι` projecting onto `X` (`a ↦ a mod c`)
whose union lies in a box with all sides less than half the torus side. READING (cube units): the
torus side is `c` cubes (the cubes tile the torus on the source domain) and the union of the closed
cubes `a, b ∈ Z` spans `|a_ν - b_ν| + 1` cubes along `ν`, so the condition is
`2 (|a_ν - b_ν| + 1) < c`. -/
def IsNearLift (c : ℕ) (X : Finset (ι → ZMod c)) (Z : Finset (ι → ℤ)) : Prop :=
  Z.image (fun a ν ↦ (a ν : ZMod c)) = X ∧ ∀ a ∈ Z, ∀ b ∈ Z, ∀ ν, 2 * (|a ν - b ν| + 1) < c

/-- **A nonwrapping set of cubes** (L38361–38362: the image of a near set is non-wrapping;
L41135): a set with a near lift. -/
def IsNonwrapping (c : ℕ) (X : Finset (ι → ZMod c)) : Prop :=
  ∃ Z, IsNearLift c X Z

/-- **Witness**: the empty set is its own near lift ("The empty set has empty halo", L38372). -/
theorem isNearLift_empty (c : ℕ) :
    IsNearLift c (∅ : Finset (ι → ZMod c)) ∅ :=
  ⟨by simp, by simp⟩

/-- **Witness**: a single cube is nonwrapping on a torus of more than two cubes. -/
theorem isNearLift_singleton {c : ℕ} (hc : 2 < c) (a : ι → ℤ) :
    IsNearLift c {fun ν ↦ (a ν : ZMod c)} {a} :=
  ⟨by simp, fun a' ha' b hb ν ↦ by
    rw [Finset.mem_singleton] at ha' hb
    subst ha' hb
    simp only [sub_self, abs_zero, zero_add, mul_one]
    exact_mod_cast hc⟩

/-- **Witness**: on a torus of at most two cubes no nonempty set is nonwrapping. -/
theorem not_isNonwrapping_of_le_two [Nonempty ι] {c : ℕ} (hc : c ≤ 2)
    {X : Finset (ι → ZMod c)} (hX : X.Nonempty) : ¬ IsNonwrapping c X := by
  rintro ⟨Z, hZ, hnear⟩
  obtain ⟨x, hx⟩ := hX
  rw [← hZ] at hx
  obtain ⟨a, ha, -⟩ := Finset.mem_image.1 hx
  obtain ⟨ν⟩ := ‹Nonempty ι›
  have h := hnear a ha a ha ν
  simp only [sub_self, abs_zero, zero_add, mul_one] at h
  omega

section Lex

variable [LinearOrder ι]

/-- **The lexicographically first point** of a finite subset of `ℤ^ι`, for the lexicographic order
of `ι → ℤ` along the order of `ι` (`Pi.Lex`); `0` for the empty set. -/
noncomputable def lexFirst (Z : Finset (ι → ℤ)) : ι → ℤ :=
  if h : Z.Nonempty then ofLex ((Z.map toLex.toEmbedding).min' h.map) else 0

theorem lexFirst_mem {Z : Finset (ι → ℤ)} (hZ : Z.Nonempty) : lexFirst Z ∈ Z := by
  rw [lexFirst, dite_eq_left hZ]
  obtain ⟨a, ha, he⟩ := Finset.mem_map.1 (Finset.min'_mem (Z.map toLex.toEmbedding) hZ.map)
  rw [← he]
  exact ha

theorem toLex_lexFirst_le {Z : Finset (ι → ℤ)} (hZ : Z.Nonempty) {b : ι → ℤ} (hb : b ∈ Z) :
    toLex (lexFirst Z) ≤ toLex b := by
  rw [lexFirst, dite_eq_left hZ, toLex_ofLex]
  exact Finset.min'_le _ _ (Finset.mem_map_of_mem toLex.toEmbedding hb)

/-- The lexicographically first point is the point of `Z` below all others. -/
theorem lexFirst_eq_of {Z : Finset (ι → ℤ)} {a : ι → ℤ} (ha : a ∈ Z)
    (hmin : ∀ b ∈ Z, toLex a ≤ toLex b) : lexFirst Z = a :=
  toLex.injective (le_antisymm (toLex_lexFirst_le ⟨a, ha⟩ ha) (hmin _ (lexFirst_mem ⟨a, ha⟩)))

/-- **The lexicographic order is translation invariant**: translating a nonempty set translates
its first point. -/
theorem lexFirst_image_add {Z : Finset (ι → ℤ)} (hZ : Z.Nonempty) (v : ι → ℤ) :
    lexFirst (Z.image (· + v)) = lexFirst Z + v := by
  refine lexFirst_eq_of (Finset.mem_image_of_mem _ (lexFirst_mem hZ)) fun b hb ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact add_le_add (toLex_lexFirst_le hZ ha) (le_refl (toLex v))

/-- **The sites of a set of grid cubes** of side `M` (site units): the points `M a + t`, `a ∈ Z`,
`t ∈ {0, …, M - 1}^ι` (cubes with their corners on the multiples of the side, as `cubeIndex`). -/
def liftSites (M : ℕ) (Z : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  Z.biUnion fun a ↦ (Fintype.piFinset fun _ : ι ↦ Finset.range M).image
    fun t ν ↦ (M : ℤ) * a ν + t ν

/-- Translating the cubes by `v` translates their sites by `M v`. -/
theorem liftSites_image_add (M : ℕ) (Z : Finset (ι → ℤ)) (v : ι → ℤ) :
    liftSites M (Z.image (· + v)) = (liftSites M Z).image (· + (M : ℤ) • v) := by
  ext x
  simp only [liftSites, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, t, ht, rfl⟩
    exact ⟨_, ⟨a, ha, t, ht, rfl⟩, funext fun ν ↦ by simp; ring⟩
  · rintro ⟨_, ⟨a, ha, t, ht, rfl⟩, rfl⟩
    exact ⟨a + v, ⟨a, ha, rfl⟩, t, ht, funext fun ν ↦ by simp; ring⟩

/-- **The first site of a set of grid cubes is the corner of its first cube**: for `M > 0` the
lexicographically first of the sites `M a + t` is `M a₀`, `a₀` the first cube (the lexicographic
order is preserved by `x ↦ M x` and increased by `t ≥ 0`). -/
theorem lexFirst_liftSites {M : ℕ} (hM : 0 < M) {Z : Finset (ι → ℤ)} (hZ : Z.Nonempty) :
    lexFirst (liftSites M Z) = fun ν ↦ (M : ℤ) * lexFirst Z ν := by
  refine lexFirst_eq_of ?_ fun x hx ↦ ?_
  · simp only [liftSites, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨lexFirst Z, lexFirst_mem hZ, 0, by simp [hM], funext fun ν ↦ by simp⟩
  · simp only [liftSites, Finset.mem_biUnion, Finset.mem_image] at hx
    obtain ⟨a, ha, t, -, rfl⟩ := hx
    have h1 : toLex (M • lexFirst Z) ≤ toLex (M • a) :=
      nsmul_le_nsmul_right (toLex_lexFirst_le hZ ha) M
    have h2 : toLex (M • a) ≤ toLex (fun ν ↦ (M : ℤ) * a ν + t ν) :=
      Pi.toLex_monotone fun ν ↦ by simp
    have e : (fun ν ↦ (M : ℤ) * lexFirst Z ν) = M • lexFirst Z :=
      funext fun ν ↦ by simp
    rw [e]
    exact h1.trans h2

omit [LinearOrder ι] in
/-- **Two near lifts of a set differ by one period vector** (L38369–38372, L64074: "after matching
one point, the coordinate differences between any other matched pair have magnitude less than one
period and are periods, hence vanish"), by the uniqueness of lifts of small spread
(`EuclideanSpace.eq_of_image_intCast_eq_of_abs_add_abs_lt`). -/
theorem exists_eq_image_add_of_isNearLift {c : ℕ} {X : Finset (ι → ZMod c)}
    {Z W : Finset (ι → ℤ)} (hZ : IsNearLift c X Z) (hW : IsNearLift c X W) :
    ∃ p : ι → ℤ, W = Z.image (· + (c : ℤ) • p) := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · refine ⟨0, ?_⟩
    have hX : X = ∅ := by rw [← hZ.1, Finset.image_empty]
    rw [Finset.image_empty, ← Finset.image_eq_empty (f := fun a ν ↦ (a ν : ZMod c)), hW.1, hX]
  have hx : (fun ν ↦ (a ν : ZMod c)) ∈ W.image (fun a ν ↦ (a ν : ZMod c)) := by
    rw [hW.1, ← hZ.1]
    exact Finset.mem_image_of_mem _ ha
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hx
  have hdvd (ν : ι) : ∃ m : ℤ, b ν - a ν = c * m :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (a ν) (b ν) c).1 (congrFun hba ν).symm
  choose p hp using hdvd
  refine ⟨p, EuclideanSpace.eq_of_image_intCast_eq_of_abs_add_abs_lt (N := c) (z₀ := b) ?_ ?_⟩
  · rw [hW.1, Finset.image_image, ← hZ.1]
    refine Finset.image_congr fun x _ ↦ funext fun ν ↦ ?_
    simp
  · intro w hw z' hz' ν
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    show |w ν - b ν| + |(z + (c : ℤ) • p) ν - b ν| < (c : ℤ)
    have h1 := hW.2 w hw b hb ν
    have h2 := hZ.2 z hz a ha ν
    have e : (z + (c : ℤ) • p) ν - b ν = z ν - a ν := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hp ν]
    rw [e]
    linarith

/-- **The first site of a set of cubes** `z_X` (L41135–41138): the projection to the torus
`(ℤ/s)^ι` of the lexicographically first site (`lexFirst` of `liftSites`, cube side `M` in site
units) of a near lift of `X`; `0` if `X` wraps. It does not depend on the near lift
(`nearLiftSite_eq`). -/
noncomputable def nearLiftSite (c M s : ℕ) (X : Finset (ι → ZMod c)) : ι → ZMod s := by
  classical
  exact if h : IsNonwrapping c X then fun ν ↦ (lexFirst (liftSites M h.choose) ν : ZMod s) else 0

/-- **The first site does not depend on the near lift** (L41136–41138: "This site is independent
of the near lift after projection, since two such lifts differ by a period"): for every near lift
`Z`, when the cubes tile the site torus (`s ∣ M c`). -/
theorem nearLiftSite_eq {c M s : ℕ} (hs : s ∣ M * c) {X : Finset (ι → ZMod c)}
    {Z : Finset (ι → ℤ)} (hZ : IsNearLift c X Z) :
    nearLiftSite c M s X = fun ν ↦ (lexFirst (liftSites M Z) ν : ZMod s) := by
  classical
  have hX : IsNonwrapping c X := ⟨Z, hZ⟩
  rw [nearLiftSite, dite_eq_left hX]
  obtain ⟨p, hp⟩ := exists_eq_image_add_of_isNearLift hX.choose_spec hZ
  rw [hp, liftSites_image_add]
  rcases (liftSites M hX.choose).eq_empty_or_nonempty with h | h
  · rw [h, Finset.image_empty]
  rw [lexFirst_image_add h]
  have h0 : ((M * c : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hs
  funext ν
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  rw [← mul_assoc, ← Nat.cast_mul, h0, zero_mul, add_zero]

/-- **`z_X` is the corner of the first cube of a near lift** (`lexFirst_liftSites`), for `M > 0`,
a nonempty `X` and `s ∣ M c`. -/
theorem nearLiftSite_eq_corner {c M s : ℕ} (hM : 0 < M) (hs : s ∣ M * c)
    {X : Finset (ι → ZMod c)} (hX : X.Nonempty) {Z : Finset (ι → ℤ)} (hZ : IsNearLift c X Z) :
    nearLiftSite c M s X = fun ν ↦ (((M : ℤ) * lexFirst Z ν : ℤ) : ZMod s) := by
  have hZ' : Z.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    rw [← hZ.1] at hx
    obtain ⟨a, ha, -⟩ := Finset.mem_image.1 hx
    exact ⟨a, ha⟩
  rw [nearLiftSite_eq hs hZ, lexFirst_liftSites hM hZ']

variable {L N K M : ℕ}

variable (L N K M) in
/-- **The first site `z_X` of a level-`j` region** (L41135–41136): `nearLiftSite` of its cubes
(`cubeCount` per direction, side `M` in level-`j` units) on the level-`j` torus. -/
noncomputable def regionFirstSite (j : ℕ) (X : Region ι L N K M j) :
    ι → ZMod (towerSize L N (K - j)) :=
  nearLiftSite (cubeCount (towerSize L N K) M L j) M (towerSize L N (K - j)) X

variable (L N K M) in
/-- **A narrow domain** (L41135–41136): a nonwrapping level-`j` region narrow at its first site
`z_X` (`IsNarrowAt`); wide otherwise. -/
def IsNarrow (k j : ℕ) (X : Region ι L N K M j) : Prop :=
  IsNonwrapping (cubeCount (towerSize L N K) M L j) X ∧
    IsNarrowAt L N K M k j (regionFirstSite L N K M j X) X

/-- **Witness**: "At level `k` every domain is wide" (L41139). -/
theorem not_isNarrow_of_le {k j : ℕ} (h : k ≤ j) (X : Region ι L N K M j) :
    ¬ IsNarrow L N K M k j X :=
  fun hX ↦ not_isNarrowAt_of_le h _ X hX.2

/-- **Witness**: below level `k` the empty region is narrow. -/
theorem isNarrow_empty {k j : ℕ} (h : j < k) :
    IsNarrow L N K M k j (∅ : Region ι L N K M j) :=
  ⟨⟨∅, isNearLift_empty _⟩, isNarrowAt_empty h _⟩

end Lex

end NearLift

section OldTerms

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The old pointed term** `E_{X,z} = G^{(j)}(X, ·, z) - e_j 𝔄^t(X, ·, z)` (L41117–41118) of an
earlier array of height `k` at a level `1 ≤ j ≤ k`: the pointed family's slot `j` (legacy coupling
slot `0`, as `pointedCompanion`) minus the counterterm `e_j` (scalar slot `j - 1`, rs113 §9.1) times
YM3-D's tent action (II-20-16); `0` at the other levels. -/
noncomputable def oldPointedTerm (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (old : EarlierArray ι n D.L N K D.M k) (j : ℕ) (X : Region ι D.L N K D.M j)
    (z : ι → ZMod (towerSize D.L N (K - j))) (Q : Pair ι n (BareSite ι D.L N K)) : ℂ :=
  if h : 1 ≤ j ∧ j ≤ k then
    old.1 j X z 0 Q - (old.2.1 ⟨j - 1, by omega⟩ : ℂ) * tentAction D N K j X z Q
  else 0

/-- **The wide pointed part of the fourth potential** (II-52-79 first family, II-52-78,
L41143–41162): `∑ 𝕍[E_{X,z}](Y; 𝔲)` over the levels `1 ≤ j ≤ k`, the level-`j` sites `z` and the
domains `X ∈ 𝒟_j` (`IsLocalizationDomain`; "Unspecified members are zero", L37295–37305)
containing `z`, wide at `z`, with `X^↑ ⊆ Y`, at `𝔲 = (P, 𝒜)` and the shift family `𝔥`; the sum
over the domains is a `finsum`, a finite sum when the level-`j` cubes exist (`cubeCount ≠ 0`, the
source torus). The other three families: `FourthPotential.lean`. -/
noncomputable def widePointedPotential (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (old : EarlierArray ι n D.L N K D.M k) (𝔥 : ShiftFamily ι n D N K k)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) : ℂ := by
  classical
  exact ∑ j ∈ Icc 1 k, ∑ z : ι → ZMod (towerSize D.L N (K - j)),
    ∑ᶠ (X : Region ι D.L N K D.M j)
      (_ : IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L j) X ∧
        z ∈ domainPoints D.L N K D.M j X ∧ ¬ IsNarrowAt D.L N K D.M k j z X ∧
          liftRegion D.L N K D.M j k X ⊆ Y),
      termDifferencePotential D N K k j 𝔥 X (oldPointedTerm D N K k old j X z) Y P 𝒜

/-- **Witness**: the wide pointed part vanishes at height zero ("At height zero this rule is
zero", L41166). -/
theorem widePointedPotential_zero (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (old : EarlierArray ι n D.L N K D.M 0) (𝔥 : ShiftFamily ι n D N K 0)
    (Y : Region ι D.L N K D.M 0) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (0 + 1)))) :
    widePointedPotential D N K 0 old 𝔥 Y P 𝒜 = 0 := by
  simp [widePointedPotential]

end OldTerms

end LatticeGauge.LargeField
