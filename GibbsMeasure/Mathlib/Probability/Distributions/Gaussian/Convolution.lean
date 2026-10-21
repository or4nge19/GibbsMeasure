/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Convolution of centred Gaussian densities

Mathlib's `ProbabilityTheory.gaussianReal_conv_gaussianReal` is the convolution identity for the
Gaussian *measures*. This file proves its pointwise form for the densities `gaussianPDFReal 0 v`,
the heat kernels `g_v(x) = (2πv)^{-1/2} e^{-x²/(2v)}`:

`∫ g_s(x - y) g_t(y - z) dy = g_{s+t}(x - z)` (`integral_gaussianPDFReal_mul_gaussianPDFReal`),

and its product form on `L → ℝ` for a finite type `L`
(`integral_prod_gaussianPDFReal_mul_prod_gaussianPDFReal`). These are the kernels of the
operators `e^{-v|E|²/2}` of a transfer-matrix construction on the links of a slice: the kernel of
`e^{-|E|²/2}` is `∏ g_1`, and `e^{-|E|²/2} = e^{-|E|²/4} e^{-|E|²/4}` is `g_1 = g_{1/2} * g_{1/2}`.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), Section "Coordinate slices and the all-flux trace": `g_s`, (slab-electric-square-root).
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

theorem gaussianPDFReal_le (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (√(2 * π * v))⁻¹ := by
  refine mul_le_of_le_one_right (inv_nonneg.2 (sqrt_nonneg _)) ?_
  rw [exp_le_one_iff, neg_div]
  exact neg_nonpos.2 (by positivity)

theorem continuous_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) : Continuous (gaussianPDFReal μ v) := by
  rw [gaussianPDFReal_def]
  fun_prop

theorem gaussianPDFReal_zero_neg (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
  simp [gaussianPDFReal]

/-- **The convolution semigroup of the centred Gaussian densities**:
`∫ g_s(x - y) g_t(y - z) dy = g_{s+t}(x - z)`, by completing the square in `y`. The measure form
is `gaussianReal_conv_gaussianReal`. -/
theorem integral_gaussianPDFReal_mul_gaussianPDFReal {v₁ v₂ : ℝ≥0} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (x z : ℝ) :
    ∫ y, gaussianPDFReal 0 v₁ (x - y) * gaussianPDFReal 0 v₂ (y - z) =
      gaussianPDFReal 0 (v₁ + v₂) (x - z) := by
  have hs : 0 < (v₁ : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₁)
  have ht : 0 < (v₂ : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₂)
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_add]
  set s : ℝ := (v₁ : ℝ)
  set t : ℝ := (v₂ : ℝ)
  set a : ℝ := (s + t) / (2 * s * t) with ha
  set c : ℝ := (t * x + s * z) / (s + t) with hc
  have hst : 0 < s + t := by positivity
  have hsq : ∀ y : ℝ, -(x - y) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t) =
      -a * (y - c) ^ 2 + -(x - z) ^ 2 / (2 * (s + t)) := fun y ↦ by
    rw [ha, hc]
    field_simp
    ring
  have hint : ∫ y : ℝ, exp (-a * (y - c) ^ 2) = √(π / a) := by
    rw [integral_sub_right_eq_self (fun y ↦ exp (-a * y ^ 2)) c, integral_gaussian]
  calc ∫ y, (√(2 * π * s))⁻¹ * exp (-(x - y) ^ 2 / (2 * s)) *
        ((√(2 * π * t))⁻¹ * exp (-(y - z) ^ 2 / (2 * t)))
      = ∫ y, ((√(2 * π * s))⁻¹ * (√(2 * π * t))⁻¹ * exp (-(x - z) ^ 2 / (2 * (s + t)))) *
          exp (-a * (y - c) ^ 2) := by
        congr 1
        funext y
        rw [show (√(2 * π * s))⁻¹ * exp (-(x - y) ^ 2 / (2 * s)) *
            ((√(2 * π * t))⁻¹ * exp (-(y - z) ^ 2 / (2 * t))) =
            (√(2 * π * s))⁻¹ * (√(2 * π * t))⁻¹ *
              exp (-(x - y) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t)) by
          rw [exp_add]; ring, hsq, exp_add]
        ring
    _ = (√(2 * π * (s + t)))⁻¹ * exp (-(x - z) ^ 2 / (2 * (s + t))) := by
        rw [integral_const_mul, hint]
        have h1 : π / a = 2 * π * s * t / (s + t) := by rw [ha]; field_simp
        have h2 : √(2 * π * s * t / (s + t)) * √(2 * π * (s + t)) =
            √(2 * π * s) * √(2 * π * t) := by
          rw [← sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π * s * t / (s + t)),
            ← sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π * s)]
          congr 1
          field_simp
        have hs' : 0 < √(2 * π * s) := sqrt_pos.2 (by positivity)
        have ht' : 0 < √(2 * π * t) := sqrt_pos.2 (by positivity)
        have hst' : 0 < √(2 * π * (s + t)) := sqrt_pos.2 (by positivity)
        have h3 : √(π / a) = √(2 * π * s) * √(2 * π * t) / √(2 * π * (s + t)) := by
          rw [h1, eq_div_iff hst'.ne', h2]
        rw [h3]
        field_simp

/-- **The lattice sums of a Gaussian density are bounded**: for `v ≠ 0` and `r > 0`,
`∑_{j ∈ ℤ} g_v(y + r j) ≤ (2πv)^{-1/2} (2 + √(2πv) / r)` for every `y`. -/
theorem tsum_ofReal_gaussianPDFReal_add_mul_le {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (y : ℝ) :
    ∑' j : ℤ, ENNReal.ofReal (gaussianPDFReal 0 v (y + r * j)) ≤
      ENNReal.ofReal ((√(2 * π * v))⁻¹ * (2 + √(2 * π * v) / r)) := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have h := ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le
    (ε := 1 / (2 * v)) (by positivity) hr y
  have hπ : π / (1 / (2 * (v : ℝ))) = 2 * π * v := by field_simp
  rw [hπ] at h
  have e : ∀ j : ℤ, ENNReal.ofReal (gaussianPDFReal 0 v (y + r * j)) =
      ENNReal.ofReal (√(2 * π * v))⁻¹ * ENNReal.ofReal (exp (-(1 / (2 * v)) * (y + r * j) ^ 2)) :=
    fun j ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), gaussianPDFReal, sub_zero]
      congr 3
      ring
  simp only [e, ENNReal.tsum_mul_left]
  rw [ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right h _

/-! ### Products over a finite set of links -/

variable {L : Type*} [Fintype L]

theorem prod_gaussianPDFReal_le (v : ℝ≥0) (x : L → ℝ) :
    ∏ l, gaussianPDFReal 0 v (x l) ≤ (√(2 * π * v))⁻¹ ^ Fintype.card L := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun l _ ↦ gaussianPDFReal_nonneg 0 v _)
    fun l _ ↦ gaussianPDFReal_le 0 v _

/-- **The product density integrates to one** on `L → ℝ`. -/
theorem integral_prod_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : L → ℝ, ∏ l, gaussianPDFReal 0 v (x l) = 1 := by
  rw [integral_fintype_prod_volume_eq_prod (fun _ ↦ gaussianPDFReal 0 v)]
  simp [integral_gaussianPDFReal_eq_one 0 hv]

/-- **The convolution semigroup on `L → ℝ`**:
`∫ ∏_l g_s(x_l - y_l) ∏_l g_t(y_l - z_l) dy = ∏_l g_{s+t}(x_l - z_l)`. -/
theorem integral_prod_gaussianPDFReal_mul_prod_gaussianPDFReal {v₁ v₂ : ℝ≥0} (h₁ : v₁ ≠ 0)
    (h₂ : v₂ ≠ 0) (x z : L → ℝ) :
    ∫ y : L → ℝ, (∏ l, gaussianPDFReal 0 v₁ (x l - y l)) * ∏ l, gaussianPDFReal 0 v₂ (y l - z l) =
      ∏ l, gaussianPDFReal 0 (v₁ + v₂) (x l - z l) := by
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun l y ↦ gaussianPDFReal 0 v₁ (x l - y) * gaussianPDFReal 0 v₂ (y - z l))]
  simp only [integral_gaussianPDFReal_mul_gaussianPDFReal h₁ h₂]

/-- **The convolution semigroup on `L → ℝ`, in `ℝ≥0∞`**:
`∫ g_s^{⊗L}(y - x) g_t^{⊗L}(x) dx = g_{s+t}^{⊗L}(y)`. -/
theorem lintegral_ofReal_prod_gaussianPDFReal_mul {v₁ v₂ : ℝ≥0} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (y : L → ℝ) :
    ∫⁻ x : L → ℝ, ENNReal.ofReal (∏ l, gaussianPDFReal 0 v₁ (y l - x l)) *
        ENNReal.ofReal (∏ l, gaussianPDFReal 0 v₂ (x l)) =
      ENNReal.ofReal (∏ l, gaussianPDFReal 0 (v₁ + v₂) (y l)) := by
  have hnn : ∀ (v : ℝ≥0) (x : L → ℝ), 0 ≤ ∏ l, gaussianPDFReal 0 v (x l) :=
    fun v x ↦ Finset.prod_nonneg fun l _ ↦ gaussianPDFReal_nonneg 0 v _
  have hint : Integrable (fun x : L → ℝ ↦
      (∏ l, gaussianPDFReal 0 v₁ (y l - x l)) * ∏ l, gaussianPDFReal 0 v₂ (x l)) := by
    refine (Integrable.fintype_prod (f := fun _ ↦ gaussianPDFReal 0 v₂)
      fun _ ↦ integrable_gaussianPDFReal 0 v₂).bdd_mul (c := (√(2 * π * v₁))⁻¹ ^ Fintype.card L)
      ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (Finset.measurable_prod _ fun l _ ↦ (measurable_gaussianPDFReal 0 v₁).comp
        (measurable_const.sub (measurable_pi_apply l))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hnn v₁ _)]
      exact prod_gaussianPDFReal_le v₁ (fun l ↦ y l - x l)
  simp only [← ENNReal.ofReal_mul (hnn v₁ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦
    mul_nonneg (hnn v₁ _) (hnn v₂ _))]
  congr 1
  have h := integral_prod_gaussianPDFReal_mul_prod_gaussianPDFReal h₁ h₂ y 0
  simp only [Pi.zero_apply, sub_zero] at h
  exact h

end ProbabilityTheory
