/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperatorCoercive

/-!
# A nonconstant two-site witness for the harmonic coercivity of the coarse operator

The fine operator `diag(1, 2)` is accretive with constant `1` and not a multiple of the identity;
the average `(1/2, 1/2)` with reverse `2 Qᴴ` is normalized. The hypotheses of
`ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps` are discharged at these data
and the bound `(1 + 1)⁻¹ = 1/2` follows for the coarse vector `1`; the coarse operator's value
there is `4/7` (`ChamberCoarseOperatorEnergyWitness`), so the bound is not attained.
-/

@[expose] public section

noncomputable section

open Matrix

-- The accretivity of `diag(1, 2)` with constant one.
example (x : Fin 2 → ℂ) :
    1 * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ ((!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x)).re := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply]
  norm_num [Complex.mul_re, Complex.add_re, Complex.star_def]
  nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]

-- The normalization `Q (2 Qᴴ) = 1` of the two-site average.
example : (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ) *
    (((2 : ℝ) : ℂ) • (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ) = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.conjTranspose_apply,
    map_ofNat]

-- The harmonic bound at the nonconstant fine operator, penalty one and fiber scale two.
example : ((1 : ℝ)⁻¹ + (1 : ℝ)⁻¹)⁻¹ * ∑ i, ‖(![1] : Fin 1 → ℂ) i‖ ^ 2 ≤
    (star (![1] : Fin 1 → ℂ) ⬝ᵥ (ChamberDirac.terminalCoarseMaps
      (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)
      (((2 : ℝ) : ℂ) • (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ) 1 *ᵥ ![1])).re := by
  refine ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps _ _ one_pos two_pos
    one_pos (fun x ↦ ?_) ?_ ![1]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply]
    norm_num [Complex.mul_re, Complex.add_re, Complex.star_def]
    nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.conjTranspose_apply,
      map_ofNat]

-- The bound `1/2` is strictly below the value `4/7` of the coarse quadratic form there.
example : ((1 : ℝ)⁻¹ + (1 : ℝ)⁻¹)⁻¹ = 1 / 2 ∧ (1 / 2 : ℝ) < 4 / 7 := by
  norm_num
