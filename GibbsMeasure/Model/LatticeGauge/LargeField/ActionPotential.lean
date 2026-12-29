/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.Normalizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.TermSubstitution

/-!
# Rooted finite differences and the action potential of a step at a shift

YM3_main.tex (upstream `5d883a6`), §"Finite differences and the three potentials":

* `rootedDifference F 𝒦 𝒩`: `F[𝒦 | 𝒩] = ∑_{S ⊆ 𝒦} (-1)^{#𝒦 - #S} F(𝟏_{S ∪ 𝒩})` (II-18-108,
  L38977–38983), the connected coefficient (`connectedCoefficient`) of `S ↦ F(𝟏_{S ∪ 𝒩})`;
  `rootedDifference_eq` is the printed sum; `starredRootedDifference F 𝒦 𝒩 = (F - F(0))[𝒦 | 𝒩]`.
* `sum_starredRootedDifference`: `F(𝟏_W) - F(0) = ∑_{𝒦 ⊆ W \ 𝒩} F^*[𝒦 | 𝒩]` for `𝒩 ⊆ W`
  (II-18-110, L38990–38993).
* `rootedDifference_eq_interpolate`: for disjoint `𝒦`, `𝒩` it is the carrier's unit-step mixed
  difference `Localization.interpolate 𝒩 𝒦 F` (`TermSubstitution`).
* `ShiftFamily ι n D N K k`: the type of a shift `𝔥_Y(s; P, 𝒜) = (𝐀_Y, 𝐊_Y)` (L38999–39003).
* `shiftedActionOn D N K k Y P 𝐀`: `Ψ^A(Y; P, B)` at `k ≥ 1` (II-41-39, L39072–39079):
  `∑_{X₁ ⊆ Y} [s ↦ W₁(X₁, e^{i η_k 𝐀(s)} 𝐔)]^*[Y \ X₁ | X₁]`,
  `W₁(X₁, W) = η_k⁻¹ ∑_{X(p) = X₁} a_p(W)` at the values `𝐀(s) = 𝐀_Y(s; P, gB)` of a shift;
  `shiftedActionPotentialOn`: `𝕍^A = -t 𝓡₃ Ψ^A` (II-41-41) at a shift family `𝔥`;
  `shiftSource D N K k Y P 𝒜`: the source `B′_Y(P, 𝒜)` of the shift (II-51-33),
  `shiftSource_zero`.
* `actionPotentialAt D N K k t b 𝔥 Y P B`: `𝕍^A` at every `k` (II-41-40 at `k = 0`, II-41-39 at
  `k ≥ 1`); `interactionPotentialAt D N K k t τ b 𝔥 Y P B`: `𝕍^int = 𝕍^J + 𝕍^G + τ 𝕍^A`
  (II-41-42). Witnesses: `taylorRemainderThree_zero`, `actionPotentialAt_apply_zero`,
  `gaugePotential_apply_zero`, `interactionPotentialAt_apply_zero` (L39093–39096).

The source stages the potential exactly so ("For `k ≥ 1`, suppose a shift `𝔥_Y(s; P, 𝒜)` is
given … These are hypotheses at this stage; the response construction below provides the shift",
L38999–39025). The exports `actionPotential` / `interactionPotential` at the actual shift `𝔥_Y`
(II-51-33/35, W118's `responseShift`) are in `ActualPotentials.lean`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

/-! ### Rooted finite differences -/

section Difference

variable {C E : Type*} [DecidableEq C] [AddCommGroup E]

/-- **The rooted finite difference** `F[𝒦 | 𝒩] = ∑_{S ⊆ 𝒦} (-1)^{#𝒦 - #S} F(𝟏_{S ∪ 𝒩})` (II-18-108,
L38977–38981) of a function of the parameters `s : C → ℂ`, `𝟏_T` the indicator of `T`
(`Set.indicator`), the root `𝒩` (the source's sans-serif `N`): the connected coefficient of
`S ↦ F(𝟏_{S ∪ 𝒩})`. -/
noncomputable def rootedDifference (F : (C → ℂ) → E) (𝒦 𝒩 : Finset C) : E :=
  connectedCoefficient (fun S ↦ F (Set.indicator (↑(S ∪ 𝒩)) 1)) 𝒦

/-- **The printed rooted difference** (II-18-108). -/
theorem rootedDifference_eq (F : (C → ℂ) → E) (𝒦 𝒩 : Finset C) :
    rootedDifference F 𝒦 𝒩 =
      ∑ S ∈ 𝒦.powerset, (-1 : ℤ) ^ (#𝒦 - #S) • F (Set.indicator (↑(S ∪ 𝒩)) 1) := by
  rw [rootedDifference, connectedCoefficient, normalizerDifference,
    filter_true_of_mem fun T _ ↦ empty_subset T]

/-- **The starred rooted difference** `F^*[𝒦 | 𝒩] = (F - F(0))[𝒦 | 𝒩]` (II-18-108, L38982). -/
noncomputable def starredRootedDifference (F : (C → ℂ) → E) (𝒦 𝒩 : Finset C) : E :=
  rootedDifference (fun s ↦ F s - F 0) 𝒦 𝒩

/-- **The expansion of a total change** (II-18-110, L38990–38993): for `𝒩 ⊆ W`,
`F(𝟏_W) - F(0) = ∑_{𝒦 ⊆ W \ 𝒩} F^*[𝒦 | 𝒩]`. -/
theorem sum_starredRootedDifference (F : (C → ℂ) → E) {𝒩 W : Finset C} (h : 𝒩 ⊆ W) :
    ∑ 𝒦 ∈ (W \ 𝒩).powerset, starredRootedDifference F 𝒦 𝒩 =
      F (Set.indicator (↑W) 1) - F 0 := by
  have key : ∑ 𝒦 ∈ (W \ 𝒩).powerset, starredRootedDifference F 𝒦 𝒩 =
      F (Set.indicator (↑(W \ 𝒩 ∪ 𝒩)) 1) - F 0 :=
    sum_connectedCoefficient (fun S ↦ F (Set.indicator (↑(S ∪ 𝒩)) 1) - F 0) (W \ 𝒩)
  rw [key, sdiff_union_of_subset h]

/-- **The rooted difference is the unit-step mixed difference at the vertex `𝟏_𝒩`**
(`Localization.interpolate 𝒩 𝒦`, `TermSubstitution`) for disjoint `𝒦`, `𝒩` (the source's use,
`𝒦 = Y \ X₁`, `𝒩 = X₁`): one object, two presentations. -/
theorem rootedDifference_eq_interpolate (F : (C → ℂ) → E) {𝒦 𝒩 : Finset C}
    (h : Disjoint 𝒦 𝒩) : rootedDifference F 𝒦 𝒩 = Localization.interpolate 𝒩 𝒦 F := by
  rw [rootedDifference_eq, Localization.interpolate_eq_sum_powerset_vertex_union h]
  refine sum_congr rfl fun S _ ↦ ?_
  congr 2
  funext q
  simp [Localization.vertex, Set.indicator_apply]

end Difference

/-- **`𝓡₃` vanishes at the origin**: `𝓡₃ f(0) = 0` (so `𝕍^G(Y; P, 0) = 𝕍^A(Y; P, 0) = 0`,
L39093–39096). -/
theorem taylorRemainderThree_zero {E : Type*} [AddCommGroup E] [Module ℂ E] (f : E → ℂ) :
    taylorRemainderThree f 0 = 0 := by
  simp [taylorRemainderThree, iteratedDeriv_const]

/-! ### The action potential at a shift -/

section Action

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

variable (ι n) in
/-- **A shift family** `𝔥_Y(s; P, 𝒜) = (𝐀_Y, 𝐊_Y)` of the step `k → k + 1` (L38999–39003): for a
level-`k` region `Y`, a triple `P` of the bare torus, a nonpivot form `𝒜` of the step and the
parameters `s` of the level-`k` cubes, a potential `𝐀_Y` and a current `𝐊_Y` on the bare bonds.
The source stages the potentials at a GIVEN shift ("These are hypotheses at this stage; the
response construction below provides the shift", L39024–39025): no property of L39008–39024 is
assumed anywhere. The actual shift (II-51-35, Lane B's decoupled response at `shiftSource`) is
owed. -/
abbrev ShiftFamily (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N] : Type _ :=
  Region ι D.L N K D.M k → Triple ι n (BareSite ι D.L N K) →
    NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))) → (Cubes ι D.L N K D.M k → ℂ) →
      Form ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K)

/-- **The action of a step at a shift** `Ψ^A(Y; P, B)` for `k ≥ 1` (II-41-39, L39072–39079):
`∑_{X₁ ⊆ Y} [s ↦ W₁(X₁, e^{i η_k 𝐀(s)} 𝐔)]^*[Y \ X₁ | X₁]`, `𝐔 = e^{i η_{k+1} A′} U` the bare
configuration of `P`, `𝐀(s)` the bare potential of the shift at the parameters `s` of the level-`k`
cubes, and `W₁(X₁, W) = η_k⁻¹ ∑_{p : X(p) = X₁} a_p(W)` with `a_p` the carrier's
`weightedWilsonActionC` at `τ = ½ tr` (as `firstStepAction`; coordinator ruling R2-8). Only the
regions `X₁ = X(p)` contribute (`W₁ = 0` at the others). -/
noncomputable def shiftedActionOn (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (A : (Cubes ι D.L N K D.M k → ℂ) → Form ι n (BareSite ι D.L N K)) : ℂ :=
  ∑ X₁ ∈ Y.powerset, starredRootedDifference (fun s ↦
    weightedWilsonActionC (Pi.single · 1) ((1 / 2 : ℂ) • traceCLM n)
      (fun p ↦ if plaquetteCubes D.L N K D.M k p = X₁ then (((levelSpacing D.L k)⁻¹ : ℝ) : ℂ)
        else 0)
      (bareField n D.L k P)
      (((levelSpacing D.L k : ℝ) : ℂ) • fun l ↦ (A s l : Matrix n n ℂ))) (Y \ X₁) X₁

/-- **The source of the shift** `B′_Y(P, 𝒜)` (II-51-33, L39407–39417) on the positive level-`k`
bonds (the fine torus of the step): `𝒜(b)` at the nonpivot bonds inside `Y` (`nonpivotInnerLinks`,
read through `castLink`), the pivot value `β_c(P, 𝒜)` (`pivotValue` at the block field of `P`) at
the pivot `b₀(c)` of a coarse bond with `□(c) ⊆ Y` (`coarseLinkCubes`), and `0` otherwise. Lane B's
decoupled response at it is the shift `𝔥_Y(s; P, 𝒜)` (II-51-35), owed. -/
noncomputable def shiftSource (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1)))) :
    Form ι n (ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))) := by
  classical
  exact (fun b ↦ if h : b ∉ pivotLinks D.L _ ∧ castLink _ _ b ∈ nonpivotInnerLinks D.L N K D.M k Y
      then 𝒜 ⟨b, h.1⟩ else 0) +
    ∑ c ∈ univ.filter (coarseLinkCubes D.L N K D.M k · ⊆ Y),
      Pi.single (pivotLink D.L _ c) (pivotValue D.L _ (stepBlockField n D.L N K k P) 𝒜 c)

/-- **The shift source vanishes at `𝒜 = 0`** (`pivotValue_zero`). -/
theorem shiftSource_zero (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K)) :
    shiftSource D N K k Y P 0 = 0 := by
  funext b
  simp [shiftSource, pivotValue_zero]

variable [Fintype κ]

/-- **The action potential at a shift family** `𝕍^A = -t 𝓡₃ Ψ^A` (II-41-41, L39088) for `k ≥ 1`:
the Taylor remainder, in the scalar coordinates `B`, of `B ↦ Ψ^A(Y; P, B)` at the potential
component `𝐀_Y(·; P, gB)` of the shift `𝔥` at `𝒜 = gB` (`potentialCoupling`, `coordinateField`). -/
noncomputable def shiftedActionPotentialOn (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝔥 : ShiftFamily ι n D N K k) (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  -(t : ℂ) * taylorRemainderThree (fun B' ↦ shiftedActionOn D N K k Y P
    fun s ↦ (𝔥 Y P (potentialCoupling t • coordinateField D N K k b Y B') s).1) B

/-- **The action potential of the step** `𝕍^A(Y; P, B)` at a shift family (II-41-41, L39088), for
every `k`: at `k = 0` the first-step potential (II-41-40, which reads no shift), at `k ≥ 1` the
potential at the shift `𝔥` (II-41-39). -/
noncomputable def actionPotentialAt (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (𝔥 : ShiftFamily ι n D N K k) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  match k, 𝔥, Y, B with
  | 0, _, Y, B => firstStepActionPotential D N K t b Y P B
  | k + 1, 𝔥, Y, B => shiftedActionPotentialOn D N K (k + 1) t b Y P 𝔥 B

theorem actionPotentialAt_zero (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔥 : ShiftFamily ι n D N K 0)
    (Y : Region ι D.L N K D.M 0) (P : Triple ι n (BareSite ι D.L N K))
    (B : NonpivotCoord κ D N K 0 Y → ℂ) :
    actionPotentialAt D N K 0 t b 𝔥 Y P B = firstStepActionPotential D N K t b Y P B :=
  rfl

theorem actionPotentialAt_succ (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (𝔥 : ShiftFamily ι n D N K (k + 1)) (Y : Region ι D.L N K D.M (k + 1))
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K (k + 1) Y → ℂ) :
    actionPotentialAt D N K (k + 1) t b 𝔥 Y P B =
      shiftedActionPotentialOn D N K (k + 1) t b Y P 𝔥 B :=
  rfl

/-- **Witness**: `𝕍^A(Y; P, 0) = 0` at every shift family (L39093–39096). -/
theorem actionPotentialAt_apply_zero (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (𝔥 : ShiftFamily ι n D N K k) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) : actionPotentialAt D N K k t b 𝔥 Y P 0 = 0 := by
  cases k with
  | zero =>
    rw [actionPotentialAt_zero, firstStepActionPotential, taylorRemainderThree_zero, mul_zero]
  | succ k =>
    rw [actionPotentialAt_succ, shiftedActionPotentialOn, taylorRemainderThree_zero, mul_zero]

/-- **Witness**: `𝕍^G(Y; P, 0) = 0` (L39093–39096). -/
theorem gaugePotential_apply_zero (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (t : ℝ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) : gaugePotential D N K k t b Y P 0 = 0 := by
  rw [gaugePotential_eq, taylorRemainderThree_zero, mul_zero]

/-- **The interaction potential** `𝕍^int = 𝕍^J + 𝕍^G + τ 𝕍^A` (II-41-42, L39089–39090) of the step
`k → k + 1` at a shift family `𝔥`, every `k`; `τ = x/t` (L41412) is an argument. -/
noncomputable def interactionPotentialAt (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (t : ℝ) (τ : ℂ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (𝔥 : ShiftFamily ι n D N K k) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) (B : NonpivotCoord κ D N K k Y → ℂ) : ℂ :=
  jacobianPotential D N K k t b Y P B + gaugePotential D N K k t b Y P B +
    τ * actionPotentialAt D N K k t b 𝔥 Y P B

/-- **Witness**: at `B = 0` only the Jacobian potential remains, `𝕍^int(Y; P, 0) = 𝕍^J(Y; P, 0)`
(L39093–39096; `𝕍^J(Y; P, 0) = 0` itself needs `𝖩𝖻_c(P, 0) = 0`, the vanishing derivative of the
pivot correction at `0`, owed with the contraction II-41-43). -/
theorem interactionPotentialAt_apply_zero (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (t : ℝ) (τ : ℂ) (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (𝔥 : ShiftFamily ι n D N K k) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K)) :
    interactionPotentialAt D N K k t τ b 𝔥 Y P 0 = jacobianPotential D N K k t b Y P 0 := by
  rw [interactionPotentialAt, gaugePotential_apply_zero, actionPotentialAt_apply_zero, mul_zero,
    add_zero, add_zero]

end Action

end LatticeGauge.LargeField
