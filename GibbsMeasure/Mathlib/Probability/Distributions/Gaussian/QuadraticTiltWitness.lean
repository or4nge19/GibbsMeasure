/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.QuadraticTilt

/-!
# Witnesses for complex quadratic Gaussian tilts

A nonzero imaginary quadratic source at unit positive precision gives the exact complex
normalizer and reciprocal covariance. At the accretivity boundary the normalizer vanishes;
the zero-dimensional integral is also evaluated.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Complex Set
open scoped Real ENNReal Matrix.Norms.L2Operator

/-- A nonzero imaginary source, a nondegenerate precision and a nonconstant quadratic test. -/
theorem quadratic_precision_witness :
    (1 : Matrix Unit Unit ℝ).PosDef ∧ (I / 2 : ℂ) ≠ 0 ∧
      (fun x : Unit → ℝ ↦ x () ^ 2) 0 ≠ (fun x : Unit → ℝ ↦ x () ^ 2) 1 ∧
      (∫ x : Unit → ℝ, cexp (((I / 2 : ℂ) / 2) *
        ((x ⬝ᵥ (1 : Matrix Unit Unit ℝ) *ᵥ x : ℝ) : ℂ))
        ∂multivariateGaussianPi 1 0) =
        (1 - I / 2 : ℂ) ^ (-(Fintype.card Unit : ℂ) / 2) := by
  refine ⟨PosDef.one, by simp, by norm_num, ?_⟩
  exact integral_cexp_quadratic_smul_eq_cpow PosDef.one (by norm_num)

/-- At the boundary the positive quadratic insertion cancels all real Gaussian decay.
The Bochner integral is then zero, so the nonvanishing conclusion fails. -/
theorem quadratic_precision_boundary :
    (∫ x : Unit → ℝ, cexp ((1 / 2) *
      ((ofReal ∘ x) ⬝ᵥ (1 : Matrix Unit Unit ℂ) *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi (1 : Matrix Unit Unit ℝ) 0) = 0 := by
  rw [integral_cexp_quadratic_multivariateGaussianPi]
  have hv : volume (univ : Set (Unit → ℝ)) = ∞ := by
    change (Measure.pi fun _ : Unit ↦ (volume : Measure ℝ)) univ = ∞
    simp
  simp [Matrix.map_one ofReal ofReal_zero ofReal_one, integral_const, Measure.real, hv]

/-- The formula includes the zero-dimensional real fluctuation space. -/
theorem quadratic_precision_empty :
    (∫ x : Empty → ℝ, cexp ((1 / 2) *
      ((ofReal ∘ x) ⬝ᵥ (0 : Matrix Empty Empty ℂ) *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi (1 : Matrix Empty Empty ℝ) 0) = 1 := by
  have := isProbabilityMeasure_multivariateGaussianPi
    (PosDef.one : (1 : Matrix Empty Empty ℝ).PosDef) (0 : Empty → ℝ)
  simp

/-- The nonzero imaginary tilt changes the variance by its exact complex reciprocal. -/
theorem quadratic_covariance_witness :
    (∫ x : Unit → ℝ, cexp ((1 / 2) *
      ((ofReal ∘ x) ⬝ᵥ ((I / 2) • (1 : Matrix Unit Unit ℂ)) *ᵥ (ofReal ∘ x))) *
      (((1 : Unit → ℂ) ⬝ᵥ (ofReal ∘ x)) * ((1 : Unit → ℂ) ⬝ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi (1 : Matrix Unit Unit ℝ) 0) /
      (∫ x : Unit → ℝ, cexp ((1 / 2) *
        ((ofReal ∘ x) ⬝ᵥ ((I / 2) • (1 : Matrix Unit Unit ℂ)) *ᵥ (ofReal ∘ x)))
        ∂multivariateGaussianPi (1 : Matrix Unit Unit ℝ) 0) = (1 - I / 2)⁻¹ := by
  simpa using integral_cexp_quadratic_smul_mul_dotProduct_div
    (K := (1 : Matrix Unit Unit ℝ)) PosDef.one (z := I / 2) (by norm_num) 1 1
