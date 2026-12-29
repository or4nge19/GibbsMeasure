/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Density

/-!
# Lebesgue integrals as Gaussian expectations: the exact Gaussian change

* `ProbabilityTheory.lintegral_eq_mul_lintegral_multivariateGaussianPi`: for a positive definite
  `A`, `∫⁻ φ = √((2π)^n / det A) ∫⁻ e^{½ (k - m) ⬝ A (k - m)} φ(k) dN(k)`, `N` the Gaussian
  `multivariateGaussianPi A m` of mean `m` and precision `A`;
* `ProbabilityTheory.lintegral_mul_exp_neg_div_sq_eq` (rs19 (R4-21)): **the exact Gaussian
  change** of a fibre integral around a critical point `k₀` with positive definite Hessian `B`,
  `∫⁻ W e^{-S/g²} = g^n √((2π)^n / det B) e^{-S(k₀)/g²} 𝔼[W e^{-R}]`, the expectation under the
  Gaussian of mean `k₀` and covariance `g² B⁻¹` (the law of `k₀ + g B^{-1/2} a`, `a ~ N(0, I)`),
  `R` the non-Gaussian remainder of the action.

With `GibbsMeasure.Mathlib.MeasureTheory.Integral.LinearizingChange`
(`lintegral_image_linearizingChange_constraint_eq_fibre`, rs19 (R4-17)) this is the fluctuation
identity of CMP 99b (3.109)–(3.128) on a fixed chart. The identification of the chart, the
Hessian and the weights with the history terms of CMP 119 (rs19 T1a–T1c) is not here.

Searched (pin d13f23b7): Mathlib's `ProbabilityTheory.stdGaussian`/`multivariateGaussian` are
push-forwards without a stated Lebesgue density; the carrier's `multivariateGaussianPi` is the
density-side Gaussian and has no change-of-variables statement for Lebesgue integrals.
-/

@[expose] public section

open MeasureTheory Measure Matrix Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Substitution

/-- **Lebesgue integrals as Gaussian expectations**: for a positive definite `A`, any mean `m`
and `φ ≥ 0`, `∫⁻ φ = √((2π)^n / det A) ∫⁻ e^{½ (k - m) ⬝ A (k - m)} φ(k) dN(k)`, `N` the
Gaussian of mean `m` and precision `A`. -/
theorem lintegral_eq_mul_lintegral_multivariateGaussianPi {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (m : ι → ℝ) (φ : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ k, φ k = ENNReal.ofReal √((2 * π) ^ Fintype.card ι / A.det) *
      ∫⁻ k, ENNReal.ofReal (exp ((1 / 2) * ((k - m) ⬝ᵥ A *ᵥ (k - m)))) * φ k
        ∂multivariateGaussianPi A m := by
  rw [multivariateGaussianPi, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_multivariateGaussianPDF A m) (ae_of_all _ (multivariateGaussianPDF_lt_top A m)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun k ↦ ?_
  have hd : 0 < A.det := hA.det_pos
  have hP : (0 : ℝ) < (2 * π) ^ Fintype.card ι := by positivity
  set q := (k - m) ⬝ᵥ A *ᵥ (k - m)
  have h1 : √((2 * π) ^ Fintype.card ι / A.det) * (√(A.det / (2 * π) ^ Fintype.card ι) *
      exp (-(1 / 2) * q) * exp ((1 / 2) * q)) = 1 := by
    rw [mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.sqrt_mul (by positivity),
      div_mul_div_comm, mul_comm ((2 * π) ^ Fintype.card ι), div_self (by positivity)]
    simp
  simp only [Pi.mul_apply, multivariateGaussianPDF, multivariateGaussianPDFReal]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc _ _ (exp _), h1, ENNReal.ofReal_one, one_mul]

/-- **The exact Gaussian change** (rs19 (R4-21)): for a positive definite fibre Hessian `B`, a
coupling `g > 0`, a centre `k₀`, an action `S` and a weight `W ≥ 0`,
`∫⁻ W(k) e^{-S(k)/g²} dk = g^n √((2π)^n / det B) e^{-S(k₀)/g²} 𝔼[W e^{-R}]`, the expectation
under the Gaussian of mean `k₀` and covariance `g² B⁻¹` (the law of `k₀ + g B^{-1/2} a`,
`a ~ N(0, I)`), with the non-Gaussian remainder
`R(k) = (S(k) - S(k₀))/g² - ½ (k - k₀) ⬝ B (k - k₀)/g²`. -/
theorem lintegral_mul_exp_neg_div_sq_eq {B : Matrix ι ι ℝ} (hB : B.PosDef) {g : ℝ} (hg : 0 < g)
    (k₀ : ι → ℝ) (S : (ι → ℝ) → ℝ) (W : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ k, W k * ENNReal.ofReal (exp (-S k / g ^ 2)) =
      ENNReal.ofReal (g ^ Fintype.card ι * √((2 * π) ^ Fintype.card ι / B.det) *
        exp (-S k₀ / g ^ 2)) *
      ∫⁻ k, W k * ENNReal.ofReal (exp (-((S k - S k₀) / g ^ 2 -
        (1 / 2) * ((k - k₀) ⬝ᵥ B *ᵥ (k - k₀)) / g ^ 2)))
        ∂multivariateGaussianPi ((g ^ 2)⁻¹ • B) k₀ := by
  have hA : ((g ^ 2)⁻¹ • B).PosDef := hB.smul (by positivity)
  have hd : 0 < B.det := hB.det_pos
  have hc : √((2 * π) ^ Fintype.card ι / ((g ^ 2)⁻¹ • B).det) =
      g ^ Fintype.card ι * √((2 * π) ^ Fintype.card ι / B.det) := by
    have e : (2 * π) ^ Fintype.card ι / ((g ^ 2)⁻¹ • B).det =
        (g ^ Fintype.card ι) ^ 2 * ((2 * π) ^ Fintype.card ι / B.det) := by
      rw [det_smul, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 (Fintype.card ι)]
      field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [lintegral_eq_mul_lintegral_multivariateGaussianPi hA k₀, hc,
    ENNReal.ofReal_mul (p := g ^ Fintype.card ι * √((2 * π) ^ Fintype.card ι / B.det))
      (by positivity), mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun k ↦ ?_
  have hq : (k - k₀) ⬝ᵥ ((g ^ 2)⁻¹ • B) *ᵥ (k - k₀) = (g ^ 2)⁻¹ * ((k - k₀) ⬝ᵥ B *ᵥ (k - k₀)) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have he : exp ((1 / 2) * ((k - k₀) ⬝ᵥ ((g ^ 2)⁻¹ • B) *ᵥ (k - k₀))) * exp (-S k / g ^ 2) =
      exp (-S k₀ / g ^ 2) * exp (-((S k - S k₀) / g ^ 2 -
        (1 / 2) * ((k - k₀) ⬝ᵥ B *ᵥ (k - k₀)) / g ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, hq]
    congr 1
    field_simp
    ring
  calc ENNReal.ofReal (exp ((1 / 2) * ((k - k₀) ⬝ᵥ ((g ^ 2)⁻¹ • B) *ᵥ (k - k₀)))) *
        (W k * ENNReal.ofReal (exp (-S k / g ^ 2)))
      = W k * ENNReal.ofReal (exp ((1 / 2) * ((k - k₀) ⬝ᵥ ((g ^ 2)⁻¹ • B) *ᵥ (k - k₀))) *
          exp (-S k / g ^ 2)) := by
        rw [ENNReal.ofReal_mul (exp_pos _).le]
        ring
    _ = _ := by
        rw [he, ENNReal.ofReal_mul (exp_pos _).le]
        ring

end Substitution

end ProbabilityTheory
