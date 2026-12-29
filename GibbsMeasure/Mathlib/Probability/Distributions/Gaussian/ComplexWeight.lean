/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.MultivariateComplex
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Density

/-!
# Normalized complex Gaussian weights against the real Gaussian measure

For a complex symmetric `A : Matrix ι ι ℂ` with positive definite real part `B = re A`, the
normalized complex Gaussian weight
```
F ↦ Z(A)⁻¹ ∫ exp (-(1/2) xᵀ A x) F(x) dx,   Z(A) = ∫ exp (-(1/2) xᵀ A x) dx,
```
is dominated by the real Gaussian measure `N(0, B⁻¹)`
(`ProbabilityTheory.multivariateGaussianPi B 0`) times the determinant ratio
`(‖det A‖ / det B)^{1/2}`:

* `ProbabilityTheory.norm_inv_integral_cexp_smul_le`:
  `‖Z(A)⁻¹ ∫ exp (-(1/2) xᵀ A x) F(x) dx‖ ≤ (‖det A‖ / det B)^{1/2} ∫ ‖F‖ dN(0, B⁻¹)`.
* `ProbabilityTheory.norm_inv_integral_cexp_smul_le_exp`: the same with the ratio bounded by
  `exp ((1/4) tr ((B⁻¹ im A)²))` (`Matrix.norm_det_le_det_map_re_mul_exp`).

The total variation of the complex Gaussian measure is the real Gaussian measure scaled by the
determinant ratio: `‖exp (-(1/2) xᵀ A x)‖ = exp (-(1/2) xᵀ B x)`
(`Matrix.norm_cexp_neg_half_ofReal_comp_dotProduct_mulVec`) and `‖Z(A)‖ = √((2π)ⁿ / ‖det A‖)`
(`Matrix.norm_integral_cexp_neg_half_dotProduct_mulVec`). No integrability of `F` is assumed:
when `‖F‖` is not `N(0, B⁻¹)`-integrable both Bochner integrals vanish.
-/

@[expose] public section

open MeasureTheory Complex Matrix
open scoped Real

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- The precision density gives the test integral for every real normed target space. -/
theorem integral_multivariateGaussianPi_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Matrix ι ι ℝ) (F : (ι → ℝ) → E) :
    ∫ x, F x ∂multivariateGaussianPi K 0 =
      Real.sqrt (K.det / (2 * π) ^ Fintype.card ι) •
        ∫ x, Real.exp (-(1 / 2) * (x ⬝ᵥ K *ᵥ x)) • F x := by
  rw [multivariateGaussianPi, integral_withDensity_eq_integral_toReal_smul
    (measurable_multivariateGaussianPDF K 0)
    (ae_of_all _ (multivariateGaussianPDF_lt_top K 0)), ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [toReal_multivariateGaussianPDF, multivariateGaussianPDFReal, sub_zero,
      smul_smul])

/-- Integration against the centred Gaussian density measure with precision `B`. -/
theorem integral_norm_multivariateGaussianPi_zero {E : Type*} [NormedAddCommGroup E]
    {B : Matrix ι ι ℝ} (F : (ι → ℝ) → E) :
    ∫ x, ‖F x‖ ∂multivariateGaussianPi B 0 =
      Real.sqrt (B.det / (2 * π) ^ Fintype.card ι) *
        ∫ x, Real.exp (-(1 / 2) * (x ⬝ᵥ B *ᵥ x)) * ‖F x‖ := by
  rw [multivariateGaussianPi, integral_withDensity_eq_integral_toReal_smul
    (measurable_multivariateGaussianPDF B 0)
    (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDF_lt_top B 0 x),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [toReal_multivariateGaussianPDF, multivariateGaussianPDFReal, sub_zero, smul_eq_mul]
  ring

/-- **The determinant-ratio bound for a normalized complex Gaussian weight.** For a complex
symmetric `A` with positive definite real part `B = re A` and any `F`,
`‖Z(A)⁻¹ ∫ exp (-(1/2) xᵀ A x) F(x) dx‖ ≤ (‖det A‖ / det B)^{1/2} ∫ ‖F‖ dN(0, B⁻¹)`. -/
theorem norm_inv_integral_cexp_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hA : A.IsSymm) (hre : (A.map re).PosDef) (F : (ι → ℝ) → E) :
    ‖(∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))))⁻¹ •
        ∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))) • F x‖ ≤
      Real.sqrt (‖A.det‖ / (A.map re).det) * ∫ x, ‖F x‖ ∂multivariateGaussianPi (A.map re) 0 := by
  have hdetB : 0 < (A.map re).det := hre.det_pos
  have hdetA : 0 < ‖A.det‖ :=
    norm_pos_iff.mpr (isUnit_det_of_isSymm_of_posDef_map_re hA hre).ne_zero
  rw [norm_smul, norm_inv, norm_integral_cexp_neg_half_dotProduct_mulVec hA hre,
    integral_norm_multivariateGaussianPi_zero]
  have hle : ‖∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))) • F x‖ ≤
      ∫ x, Real.exp (-(1 / 2) * (x ⬝ᵥ A.map re *ᵥ x)) * ‖F x‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ ?_))
    simp only
    rw [norm_smul, norm_cexp_neg_half_ofReal_comp_dotProduct_mulVec]
  have hconst : (Real.sqrt ((2 * π) ^ Fintype.card ι / ‖A.det‖))⁻¹ =
      Real.sqrt (‖A.det‖ / (A.map re).det) *
        Real.sqrt ((A.map re).det / (2 * π) ^ Fintype.card ι) := by
    rw [← Real.sqrt_inv, inv_div, ← Real.sqrt_mul (div_nonneg hdetA.le hdetB.le)]
    congr 1
    field_simp
  rw [hconst, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- **The determinant-ratio bound, quantitative form.** Under the hypotheses of
`norm_inv_integral_cexp_smul_le`, the ratio `(‖det A‖ / det B)^{1/2}` is at most
`exp ((1/4) tr ((B⁻¹ im A)²))`. -/
theorem norm_inv_integral_cexp_smul_le_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hA : A.IsSymm) (hre : (A.map re).PosDef) (F : (ι → ℝ) → E) :
    ‖(∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))))⁻¹ •
        ∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))) • F x‖ ≤
      Real.exp ((1 / 4) * (((A.map re)⁻¹ * A.map im) ^ 2).trace) *
        ∫ x, ‖F x‖ ∂multivariateGaussianPi (A.map re) 0 := by
  refine (norm_inv_integral_cexp_smul_le hA hre F).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ norm_nonneg _))
  have hdetB : 0 < (A.map re).det := hre.det_pos
  rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul, div_le_iff₀ hdetB,
    mul_comm]
  convert norm_det_le_det_map_re_mul_exp hA hre using 3
  push_cast
  ring

end ProbabilityTheory
