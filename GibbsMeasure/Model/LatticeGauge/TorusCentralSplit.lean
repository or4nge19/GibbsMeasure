/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerCentralSplit
public import GibbsMeasure.Model.LatticeGauge.TorusHessianMatrixTower

/-!
# The centre and `su(2)` in the Hessian matrix of the torus

At backgrounds on `SU(2)` the torus Hessian (CMP 99 (1985), 389, (3.10)) has no entry between a
traceless and a central basis vector.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The torus Hessian does not couple the centre and `su(2)`** at backgrounds on `SU(2)`, for
`τ = α re tr`: its entries between a traceless `b a` and a central `b a'` vanish. -/
theorem torusHessianMatrix_eq_zero_of_traceless_of_central {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype κ] [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hU : ∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) {a a' : κ}
    (ha : Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0) (ha' : ∃ c : ℝ, b a' = c • 1)
    (x y : (ι → ZMod (towerSize L N K)) × ι) :
    torusHessianMatrix (n := towerSize L N K) b τ U (x, a) (y, a') = 0 ∧
      torusHessianMatrix (n := towerSize L N K) b τ U (y, a') (x, a) = 0 := by
  have key := towerHessianMatrix_eq_zero_of_traceless_of_central (ι := ι) (L := L) (N := N)
    (K := K) b hτ (Finset.univ : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι)) U hU 0
    ha ha' (⟨x.1, x.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (⟨y.1, y.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι)
  have e := torusHessianMatrix_eq_map_submatrix_towerHessianMatrix b τ U 0
  refine ⟨?_, ?_⟩
  · rw [e, Matrix.map_apply, Matrix.submatrix_apply]
    exact (congrArg (algebraMap ℝ ℂ) key.1).trans (map_zero _)
  · rw [e, Matrix.map_apply, Matrix.submatrix_apply]
    exact (congrArg (algebraMap ℝ ℂ) key.2).trans (map_zero _)

end LatticeGauge

/-- info:
'LatticeGauge.torusHessianMatrix_eq_zero_of_traceless_of_central' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusHessianMatrix_eq_zero_of_traceless_of_central
