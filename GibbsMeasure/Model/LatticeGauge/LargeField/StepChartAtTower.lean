/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAt
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform

/-!
# The bridge (150): a level of the continued chart is one step at the level background

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (127), (150) (extract D l.147, l.337):
`Q_{j+1}(U₀, ηA) = Q(Ū₀^j, Q_j(U₀, ηA))` — the chart of the composite of level `i` is the chart of
one step at the level background `Ū^{K-i-1}(U)` (`levelFieldN U (i + 1)`) read at the chart of
level `i + 1`. Here for the continued chart `towerNewCoordC` of the new averages of (0.4) and the
chart `stepChartAt` of the step `stepNewAverageUnits F L` (D3), at a level whose background is
`exp (i Y)`; the tori match without a cast (`towerSize L N (i + 1) = L * towerSize L N i` by
definition). The bridge (150) (extract D l.337) carries the per-level
statements at backgrounds (`StepChartAtDerivative`, `StepChartAtColumn`) to the composite.

* `towerNewCoordC_eq_stepChartAt_of_lt` — **the bridge (150)**, under the identity of the new
  averages of the background with its averages from level `i` on (the conclusion of the compiled
  `towerNewAverageUnits_toUnits_of_loops`) and `exp ∘ log = id` at the values of level `i + 1`.
* `towerNewCoordC_eq_stepChartAt_of_loops` — the same under the loop bound of
  `towerNewAverageUnits_toUnits_of_loops`.
* `exists_towerNewCoordC_eq_stepChartAt_of_loops` — the same with `exp ∘ log = id` from a ball of
  the local logarithm: there is `ρ > 0` such that the bridge holds whenever the values of level
  `i + 1` are within `ρ` of `1`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ}

/-- **The bridge (150) at a link-small level background** (CMP 98 (127), (150); AT LINK-SMALL
BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀`
with the plaquette bound (109); the regular-background form is owed — here `Y` is any field with
`exp (i Y)` the level background, no smallness is read). For a level `i < K` whose background
`levelFieldN U (i + 1)` is `exp (i Y)`, if the new averages of `U` itself are its averages on the
levels `j ≥ i` (`h0`, the conclusion of `towerNewAverageUnits_toUnits_of_loops`) and `log` inverts
`exp` at the values of level `i + 1` of the twisted field `exp (i Z) U` (`hexp`), then
`towerNewCoordC F U i Z = stepChartAt S (L^i N) Y (towerNewCoordC F U (i + 1) Z)` with
`S M = stepNewAverageUnits F L M`: the continued chart of level `i` is the chart of one step at the
level background read at the continued chart of level `i + 1`. -/
theorem towerNewCoordC_eq_stepChartAt_of_lt (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i < K)
    {Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → A}
    (hY : Unitary.toUnits ∘ levelFieldN A L N K U (i + 1) = expField Y)
    (h0 : ∀ j, i ≤ j → j ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) j =
      Unitary.toUnits ∘ levelFieldN A L N K U j)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (hexp : ∀ c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A)) :
    towerNewCoordC F U i Z =
      stepChartAt (stepNewAverageUnits F L) (towerSize L N i) Y
        (towerNewCoordC F U (i + 1) Z) := by
  have hYl : ∀ l, ((expField Y l : Aˣ) : A) = (levelFieldN A L N K U (i + 1) l : A) := fun l ↦ by
    rw [← hY, Function.comp_apply, Unitary.val_toUnits_apply]
  have hW : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) =
      expField (towerNewCoordC F U (i + 1) Z) * expField Y := by
    funext l
    refine Units.ext ?_
    have hz : I • towerNewCoordC F U (i + 1) Z l = localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l : A) *
          (((levelFieldN A L N K U (i + 1) l)⁻¹ : unitary A) : A)) := by
      simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
    rw [Pi.mul_apply, Units.val_mul, hYl, coe_expField, hz, hexp l, mul_assoc,
      ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, mul_one]
  have hS0 : stepNewAverageUnits F L (towerSize L N i) (expField Y) (expField Y) =
      Unitary.toUnits ∘ levelFieldN A L N K U i := by
    rw [← h0 i le_rfl hi.le, towerNewAverageUnits_of_lt F U _ hi, h0 (i + 1) (Nat.le_succ i) hi]
    exact congrArg₂ (stepNewAverageUnits F L (towerSize L N i)) hY.symm hY.symm
  have hS1 : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i =
      stepNewAverageUnits F L (towerSize L N i) (expField Y)
        (expField (towerNewCoordC F U (i + 1) Z) * expField Y) := by
    rw [towerNewAverageUnits_of_lt F U _ hi]
    exact congrArg₂ (stepNewAverageUnits F L (towerSize L N i)) hY hW
  funext c
  have key : (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c : A) *
      (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) =
      ((stepNewAverageUnits F L (towerSize L N i) (expField Y)
        (expField (towerNewCoordC F U (i + 1) Z) * expField Y) c *
        (stepNewAverageUnits F L (towerSize L N i) (expField Y) (expField Y) c)⁻¹ : Aˣ) : A) := by
    rw [hS1, hS0, Units.val_mul, Function.comp_apply, ← map_inv (Unitary.toUnits (R := A)),
      Unitary.val_toUnits_apply]
  exact congrArg (fun a ↦ -(I • localLog ℂ A a)) key

/-- **The bridge (150) under the loop bound** (AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed): `towerNewCoordC_eq_stepChartAt_of_lt` with its premise `h0`
supplied by `towerNewAverageUnits_toUnits_of_loops` — the loops read by the levels `i ≤ j < K` of
`U` within a ball `ρ` on which `log` is `i` times the argument of unitaries; the loop hypothesis is
on every link of the levels `j ≥ i`. -/
theorem towerNewCoordC_eq_stepChartAt_of_loops (F : (ι → ℤ) → Finset (List (ι × Bool)))
    [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ : ℝ}
    (hρ : 0 < ρ) (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) {i : ℕ} (hi : i < K)
    (hloops : ∀ j, i ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
        (torusBlockCenter L (towerSize L N j) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ)
    {Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → A}
    (hY : Unitary.toUnits ∘ levelFieldN A L N K U (i + 1) = expField Y)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (hexp : ∀ c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A)) :
    towerNewCoordC F U i Z =
      stepChartAt (stepNewAverageUnits F L) (towerSize L N i) Y
        (towerNewCoordC F U (i + 1) Z) :=
  towerNewCoordC_eq_stepChartAt_of_lt F U hi hY
    (towerNewAverageUnits_toUnits_of_loops F U hρ harg hloops) Z hexp

variable (A) in
/-- **The bridge (150) on a ball of the local logarithm** (AT LINK-SMALL BACKGROUNDS ONLY:
`V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed). There is `ρ > 0` (a ball on which
`exp ∘ log = id`, `exists_ball_localLog`) such that for every contour choice, every finest torus
and every unitary `U` whose loops of the levels `i ≤ j < K` are within `ρ′` of `1` (`ρ′` a ball on
which `log` is `i` times the argument), at a level `i < K` with background `exp (i Y)` the bridge
`towerNewCoordC F U i Z = stepChartAt S (L^i N) Y (towerNewCoordC F U (i + 1) Z)` holds for every
`Z` whose values of level `i + 1`,
`Ū^{K-i-1}_{new}(exp (i Z) U)_c Ū^{K-i-1}(U)_c⁻¹`, are within `ρ` of `1`; the loop hypothesis is on
every link of the levels `j ≥ i`. -/
theorem exists_towerNewCoordC_eq_stepChartAt_of_loops :
    ∃ ρ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ' : ℝ), 0 < ρ' →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ' →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) → ∀ i : ℕ, i < K →
      (∀ j, i ≤ j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ') →
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → A,
      Unitary.toUnits ∘ levelFieldN A L N K U (i + 1) = expField Y →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
        ‖(towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A) - 1‖ < ρ) →
      towerNewCoordC F U i Z =
        stepChartAt (stepNewAverageUnits F L) (towerSize L N i) Y
          (towerNewCoordC F U (i + 1) Z) := by
  obtain ⟨ρ, hρ, -, hlog⟩ := exists_ball_localLog A
  exact ⟨ρ, hρ, fun F N K _ U ρ' hρ' harg i hi hloops Y hY Z hZ ↦
    towerNewCoordC_eq_stepChartAt_of_loops F U hρ' harg hi hloops hY Z
      fun c ↦ (hlog _ (hZ c)).1⟩

end LatticeGauge
