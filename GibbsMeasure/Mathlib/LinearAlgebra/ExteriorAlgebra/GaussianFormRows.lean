/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The weighted norm of a bilinear form with few nonzero rows

`ExteriorAlgebra.weightedCoeffNorm_gaussianForm_le_of_rows`: if the rows of `M` outside `R`
vanish and the others have sums at most `ρ`, the weighted coefficient norm of `ψ̄ M ψ` with every
generator weight at most `w` is at most `w² #R ρ`.

`ExteriorAlgebra.differentiableOn_repr_gaussianForm`: the coefficients of `ψ̄ M ψ` are linear in
the entries of `M`, hence holomorphic when the entries are.
-/

@[expose] public section

open Finset Matrix

namespace ExteriorAlgebra

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The bilinear form of a matrix supported on few rows**: if the rows of `M` outside `R`
vanish and the others have sums at most `ρ`, the weighted norm of `ψ̄ M ψ` with every generator
weight at most `w` is at most `w² #R ρ`. -/
theorem weightedCoeffNorm_gaussianForm_le_of_rows (M : Matrix κ κ ℂ) {wt : κ ×ₗ Fin 2 → ℝ}
    (hwt : 0 ≤ wt) {w ρ : ℝ} (hw : ∀ q, wt q ≤ w) (R : Finset κ) (hR : ∀ i ∉ R, ∀ j, M i j = 0)
    (hrow : ∀ i ∈ R, ∑ j, ‖M i j‖ ≤ ρ) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) wt (gaussianForm M) ≤ w ^ 2 * (#R * ρ) := by
  refine (weightedCoeffNorm_gaussianForm_le M hwt).trans ?_
  calc ∑ i, ∑ j, ‖M i j‖ * (wt (toLex (i, 1)) * wt (toLex (j, 0)))
      ≤ ∑ i, ∑ j, ‖M i j‖ * w ^ 2 := by
        gcongr with i _ j _
        rw [sq]
        exact mul_le_mul (hw _) (hw _) (hwt _) ((hwt (toLex (i, 1))).trans (hw _))
    _ = w ^ 2 * ∑ i ∈ R, ∑ j, ‖M i j‖ := by
        rw [mul_sum, ← sum_subset (subset_univ R) fun i _ hi ↦ by simp [hR i hi]]
        simp only [← sum_mul, mul_comm]
    _ ≤ w ^ 2 * ∑ _i ∈ R, ρ := mul_le_mul_of_nonneg_left (sum_le_sum hrow) (sq_nonneg _)
    _ = w ^ 2 * (#R * ρ) := by rw [sum_const, nsmul_eq_mul]


/-- **The coefficients of `ψ̄ M ψ` are linear in the entries**: if the entries of `M s` are
differentiable on `U`, so are the coefficients of `gaussianForm (M s)`. -/
theorem differentiableOn_repr_gaussianForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {M : E → Matrix κ κ ℂ} (hM : ∀ i j, DifferentiableOn ℂ (fun s ↦ M s i j) U)
    (S : Finset (κ ×ₗ Fin 2)) :
    DifferentiableOn ℂ
      (fun s ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (gaussianForm (M s)) S) U := by
  simp only [gaussianForm, map_neg, map_sum, map_smul, Finsupp.neg_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact (DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.fun_sum fun j _ ↦
    (hM i j).mul_const _).neg

end ExteriorAlgebra
