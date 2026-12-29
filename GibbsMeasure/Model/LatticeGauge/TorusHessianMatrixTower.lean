/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrection
public import GibbsMeasure.Model.LatticeGauge.TowerRegulated
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnRowSum

/-!
# The Hessian matrix of the torus is that of the tower at zero multipliers

On the finest torus `(ℤ/L^K N)^ι` of the tower, `torusHessianMatrix b τ U` (the matrix of
`backgroundHessianOp` over all plaquettes in the coordinates `δ_l b_c` of all links) is the
tower's `towerHessianMatrix b τ univ U m 0` (the second derivative at `0` of the Lagrangian of
depth `m` at zero multipliers, i.e. of the plaquette action in the twist chart, at the basis
`levelBasis b K`), reindexed by `((x, μ), c) ↦ (⟨x, μ⟩, c)` and cast to `ℂ`, at every depth `m`
(`torusHessianMatrix_eq_map_submatrix_towerHessianMatrix`). Both are the second derivative at `0`
of `Y ↦ ∑_p τ (1 - U_p (exp (i Y) U))` in the directions `δ_l b_c` (`torusHessianMatrix_apply`,
`levelBasis_apply`): one object, two index types.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The Hessian matrix of the torus is that of the tower at zero multipliers**: on the finest
torus of the tower, at every depth `m`, `torusHessianMatrix b τ U` is
`towerHessianMatrix b τ univ U m 0` reindexed by `((x, μ), c) ↦ (⟨x, μ⟩, c)` and cast to `ℂ`;
both are the second derivative at `0` of the plaquette action over all plaquettes in the twist
chart, in the directions `δ_l b_c`. -/
theorem torusHessianMatrix_eq_map_submatrix_towerHessianMatrix
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ) :
    torusHessianMatrix b τ U =
      ((towerHessianMatrix b τ univ U m 0).submatrix
        (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
        (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
        (algebraMap ℝ ℂ) := by
  have hL : towerLagrangian τ univ U m 0 =
      fun Y ↦ plaquetteAction (Pi.single · 1) τ univ (twistField U Y) := by
    funext Y
    simp [towerLagrangian]
  ext p q
  rw [torusHessianMatrix_apply]
  simp only [Matrix.map_apply, Matrix.submatrix_apply, towerHessianMatrix, Matrix.of_apply,
    levelBasis_apply, hL, Complex.coe_algebraMap]

end LatticeGauge
