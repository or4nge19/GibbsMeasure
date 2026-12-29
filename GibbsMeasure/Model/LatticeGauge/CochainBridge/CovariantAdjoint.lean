/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Covariant
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion

/-!
# Background divergences as covariant cubical codifferentials

The background divergence uses the incoming covariant codifferential.
The plaquette divergence is the degree-one codifferential of plaquette holonomy, with
its stated inverse-spacing factor.
-/

@[expose] public section

open CubicalCell CubicalCochain Finset

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [CStarAlgebra A]

/-- The background divergence is the incoming cubical codifferential. -/
theorem backgroundDivergence_eq_covariantCodiff (e : ι → X)
    (U : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A) (x : X) :
    backgroundDivergence e U Y x = covariantCodiff e
      (fun c ↦ (Unitary.conjStarAlgAut ℂ A
        (U (LatticeLink.equivCubicalCell.symm c))).toAlgEquiv.toLinearEquiv) 0
      ((fun l ↦ (Y l : A)) ∘ LatticeLink.equivCubicalCell.symm) (vertexEquiv x) := by
  rw [backgroundDivergence_apply, covariantCodiff_zero_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, LatticeLink.equivCubicalCell_symm_linkEquiv,
    inv_conjStarAlgAut_smul]

/-- The nonlinear plaquette divergence is the covariant codifferential of its holonomy field. -/
theorem plaquetteDivergence_eq_covariantCodiff (e : ι → X) (η : ℝ)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    plaquetteDivergence e η U l = η⁻¹ • covariantCodiff e
      (fun c ↦ (Unitary.conjStarAlgAut ℂ A
        (U (LatticeLink.equivCubicalCell.symm c))).toAlgEquiv.toLinearEquiv) 1
      (fun c ↦ ((plaquetteHolonomy e U (LatticePlaquette.equivCubicalCell.symm c) : unitary A) : A))
      l.equivCubicalCell := rfl

end LatticeGauge
