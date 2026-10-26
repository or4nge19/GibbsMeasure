/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedAnalytic

/-!
# Weighted bounds for quadratic Grassmann forms

Diagonal forms retain their measure weights under substitution. Their bound is the sum of the
absolute diagonal weights times the two generator weights, so a normalized fine-site measure
contributes its total volume. For analytic matrix families, the Schwarz estimate controls the
quadratic difference with a gain inverse to the analyticity radius.
-/

@[expose] public section

noncomputable section

open Module Matrix Finset Metric

namespace ExteriorAlgebra

variable {κ κ' : Type*} [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

/-- A diagonal quadratic form is bounded by the sum of its weighted diagonal entries. -/
theorem weightedCoeffNorm_gaussianForm_diagonal_le (ν : κ → ℂ) {w : κ ×ₗ Fin 2 → ℝ}
    (hw : 0 ≤ w) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w (gaussianForm (diagonal ν)) ≤
      ∑ i, ‖ν i‖ * (w (toLex (i, 1)) * w (toLex (i, 0))) := by
  simpa [Matrix.diagonal_apply, apply_ite norm, ite_mul] using
    weightedCoeffNorm_gaussianForm_le (diagonal ν) hw

/-- Substitution preserves the diagonal measure bound whenever its two weighted column sums
are bounded by the source generator weights. -/
theorem weightedCoeffNorm_map_pairMap_gaussianForm_diagonal_le
    (ν : κ → ℂ) (P Q : Matrix κ' κ ℂ) {w : κ ×ₗ Fin 2 → ℝ} {v : κ' ×ₗ Fin 2 → ℝ}
    (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hP : ∀ i, ∑ j, ‖P j i‖ * v (toLex (j, 0)) ≤ w (toLex (i, 0)))
    (hQ : ∀ i, ∑ j, ‖Q j i‖ * v (toLex (j, 1)) ≤ w (toLex (i, 1))) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ' ×ₗ Fin 2)) v
      (map (pairMap P Q) (gaussianForm (diagonal ν))) ≤
        ∑ i, ‖ν i‖ * (w (toLex (i, 1)) * w (toLex (i, 0))) :=
  (weightedCoeffNorm_map_pairMap_le P Q hv hP hQ _).trans
    (weightedCoeffNorm_gaussianForm_diagonal_le ν hw)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Entrywise holomorphic matrices have coefficientwise holomorphic quadratic forms. -/
theorem differentiableOn_coeff_gaussianForm {D : E → Matrix κ κ ℂ} {U : Set E}
    (hD : ∀ i j, DifferentiableOn ℂ (fun x ↦ D x i j) U) (S : Finset (κ ×ₗ Fin 2)) :
    DifferentiableOn ℂ (fun x ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
      (gaussianForm (D x)) S) U := by
  simp only [gaussianForm, map_neg, map_sum, map_smul, Finsupp.neg_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact (DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.fun_sum fun j _ ↦
    (hD i j).mul_const _).neg

/-- A uniform weighted entry bound on an analytic matrix family controls its quadratic
difference without an extra factor for the number of entries. -/
theorem weightedCoeffNorm_gaussianForm_sub_le_of_differentiableOn
    {D : E → Matrix κ κ ℂ} {w : κ ×ₗ Fin 2 → ℝ} (hw : 0 ≤ w) {c z : E} {R K : ℝ}
    (hD : ∀ i j, DifferentiableOn ℂ (fun x ↦ D x i j) (ball c R))
    (hK : ∀ x ∈ ball c R,
      ∑ i, ∑ j, ‖D x i j‖ * (w (toLex (i, 1)) * w (toLex (j, 0))) ≤ K)
    (hz : z ∈ ball c R) :
    weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w (gaussianForm (D z - D c)) ≤
      2 * K / R * dist z c := by
  have heq : gaussianForm (D z - D c) = gaussianForm (D z) - gaussianForm (D c) := by
    simp only [gaussianForm, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [heq]
  exact weightedCoeffNorm_sub_le_of_differentiableOn _ hw
    (differentiableOn_coeff_gaussianForm hD)
    (fun x hx ↦ (weightedCoeffNorm_gaussianForm_le (D x) hw).trans (hK x hx)) hz

end ExteriorAlgebra
