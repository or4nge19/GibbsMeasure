/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepContinuous

/-!
# The phases of a block step are continuous in the terminal field

The block transformation of a step carries the block phases `χ_B` at the background
`𝓑_k = H_k^ph A_k^min(A')` and the outgoing phases `e^{i e_k ω_k(A')}` (QED3.tex
eq:rg-step-block-transformation l.10666–10682). Both are exponentials of linear functionals of
the terminal field `A'`, hence continuous in it. `ChamberStepContinuous` has the continuity of
the photon field and of the input density in their data; it does not state the continuity of
these two phases. This file owns:

* `AbelianGauge.continuous_coe_chamberStepBlockPhase`: `A' ↦ χ_{𝓑_k(A') + 𝒞 + A_χ}(y)` is
  continuous, for every external connection `C'`, character and unit site `y`;
* `AbelianGauge.continuous_coe_chamberStepOutgoingPhase`: `A' ↦ e^{i e_k ω_k(A')(x_y)}` is
  continuous, for every site `y`.

The phases are complex units; the statements are for their values in `ℂ`.

## References

* QED3.tex: eq:rg-step-block-transformation (l.10666–10682).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian EuclideanSpace AffineSignedPerm

namespace AbelianGauge

section Step

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- **The block phases of a step are continuous in the terminal field**: for every charge,
character, external connection `C'` and unit site `y`, the map
`A' ↦ χ_{𝓑_k(A') + 𝒞 + A_χ}(y)` (`chamberStepBlockPhase`) is continuous: the background
`𝓑_k(A') = H_k^ph A_k^min(A')` is linear in `A'`, and the phase is the exponential of a linear
functional of the connection. -/
theorem continuous_coe_chamberStepBlockPhase (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) (y : Fin 3 → ZMod (L * N)) :
    Continuous fun A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((chamberStepBlockPhase L k N q αχ A' C' y : ℂˣ) : ℂ) := by
  have hmin : Continuous fun A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      chamberBlockMinimizer L N k A' := by
    unfold chamberBlockMinimizer
    exact (continuous_const_smul _).comp
      (LinearMap.continuous_of_finiteDimensional (blockMinimizer L N k))
  have hB : Continuous fun A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      chamberPhotonField L k (L * N) rfl (chamberBlockMinimizer L N k A') +
        (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ :=
    (((continuous_chamberPhotonField L k (L * N) rfl).comp hmin).add continuous_const).add
      continuous_const
  simp only [chamberStepBlockPhase, chamberBlockPhase, coe_expPhaseC]
  exact Complex.continuous_exp.comp (continuous_const.mul ((continuous_apply y).comp
    ((LinearMap.continuous_of_finiteDimensional _).comp
      (continuous_pi fun c ↦ (continuous_apply _).comp hB))))

/-- **The outgoing phases of a step are continuous in the terminal field**: for every charge
and site `y`, the map `A' ↦ e^{i e_k ω_k(A')(x_y)}` (`chamberStepOutgoingPhase`) is continuous:
the gauge function `ω_k(A')` of the background is linear in `A'`. -/
theorem continuous_coe_chamberStepOutgoingPhase (q : ℝ) (y : Fin 3 → ZMod N) :
    Continuous fun A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((chamberStepOutgoingPhase L k N q A' y : ℂˣ) : ℂ) := by
  have hω : Continuous fun A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A') :=
    ((siteTransport (ι := Fin 3) (towerSize_eq (L := L) (N := L * N) k)).toLinearMap ∘ₗ
      chamberBackgroundGauge L N k).continuous_of_finiteDimensional
  simp only [chamberStepOutgoingPhase, chamberOutgoingPhase, Circle.toUnits_apply,
    Units.val_mk0, Circle.coe_exp]
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_apply _).comp hω))).mul continuous_const)

end Step

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.continuous_coe_chamberStepBlockPhase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_coe_chamberStepBlockPhase

/-- info:
'AbelianGauge.continuous_coe_chamberStepOutgoingPhase'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_coe_chamberStepOutgoingPhase
