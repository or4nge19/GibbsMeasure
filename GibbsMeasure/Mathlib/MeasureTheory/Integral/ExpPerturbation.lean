/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Integrals of a positive measure against a small complex exponential

Let `μ` be a finite positive measure and `σ` a measurable complex function with `‖σ‖ ≤ s`. Then

* `norm_integral_cexp_mul_le`: `‖∫ e^σ F dμ‖ ≤ e^s sup ‖F‖ μ(univ)`;
* `exp_neg_two_mul_le_norm_integral_cexp`: for `s ≤ 1`, `e^{-2s} μ(univ) ≤ ‖∫ e^σ dμ‖`; in
  particular the integral does not vanish when `μ ≠ 0`;
* `norm_inv_integral_cexp_mul_integral_cexp_mul_le`: for `s ≤ 1` and `μ ≠ 0`,
  `‖(∫ e^σ dμ)⁻¹ ∫ e^σ F dμ‖ ≤ e^{3s} sup ‖F‖`.

These are T. Bałaban's bounds (1.73)–(1.75) of CMP 122 (1989) 355, p. 380 (checked on the
original), for the integral operation `𝐓′_k(X, (𝐔, 𝐉))` of a large-field island at a complex
configuration, written as the positive operation `𝐓′_k(X, (U, 0))` at the real configuration with
the small complex term `σ` in the exponent; the measure `μ` is that positive operation. The
lower bound (1.74) needs `sup |σ| ≤ 1` (Bałaban "estimates `|σ|` by `1`", p. 388), which keeps
`cos (Im σ) ≥ e^{-|σ|}`: it fails for large imaginary `σ`, where `∫ e^σ dμ` may vanish.
-/

@[expose] public section

open MeasureTheory Set

/-- `cos t ≥ e^{-t}` on `[0, 1]`. -/
theorem Real.exp_neg_le_cos {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : Real.exp (-t) ≤ Real.cos t := by
  have hinv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
  refine hinv.trans ?_
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {σ F : α → ℂ}
  {s M : ℝ}

/-- **CMP 122b (1.73)**: `‖∫ e^σ F dμ‖ ≤ e^s M μ(univ)` for `‖σ‖ ≤ s`, `‖F‖ ≤ M`. -/
theorem norm_integral_cexp_mul_le (hσ : ∀ x, ‖σ x‖ ≤ s) (hF : ∀ x, ‖F x‖ ≤ M) :
    ‖∫ x, Complex.exp (σ x) * F x ∂μ‖ ≤ Real.exp s * M * μ.real univ := by
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  exact mul_le_mul (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hσ x))) (hF x)
    (norm_nonneg _) (Real.exp_pos _).le

/-- **CMP 122b (1.74)**: for `‖σ‖ ≤ s ≤ 1`, `e^{-2s} μ(univ) ≤ ‖∫ e^σ dμ‖`. -/
theorem exp_neg_two_mul_le_norm_integral_cexp (hσm : AEStronglyMeasurable σ μ)
    (hσ : ∀ x, ‖σ x‖ ≤ s) (hs : s ≤ 1) :
    Real.exp (-(2 * s)) * μ.real univ ≤ ‖∫ x, Complex.exp (σ x) ∂μ‖ := by
  by_cases hμ : μ univ = 0
  · rw [measureReal_def, hμ, ENNReal.toReal_zero, mul_zero]
    exact norm_nonneg _
  obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero hμ
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans (hσ x₀)
  have hpi : s ≤ Real.pi / 2 := hs.trans Real.one_le_pi_div_two
  have hint : Integrable (fun x ↦ Complex.exp (σ x)) μ :=
    Integrable.of_bound (Complex.continuous_exp.comp_aestronglyMeasurable hσm) (Real.exp s)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hσ x)))
  have hpt : ∀ x, Real.exp (-s) * Real.cos s ≤ (Complex.exp (σ x)).re := fun x ↦ by
    rw [Complex.exp_re]
    have hre : -s ≤ (σ x).re := by
      have := Complex.abs_re_le_norm (σ x)
      rw [abs_le] at this
      linarith [hσ x]
    have him : |(σ x).im| ≤ s := (Complex.abs_im_le_norm _).trans (hσ x)
    have hcos : Real.cos s ≤ Real.cos (σ x).im := by
      rw [← Real.cos_abs (σ x).im]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) him
    exact mul_le_mul (Real.exp_le_exp.2 hre) hcos
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hpi) (Real.exp_pos _).le
  calc Real.exp (-(2 * s)) * μ.real univ
      ≤ Real.exp (-s) * Real.cos s * μ.real univ := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        rw [show -(2 * s) = -s + -s by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_neg_le_cos hs₀ hs) (Real.exp_pos _).le
    _ = ∫ _, Real.exp (-s) * Real.cos s ∂μ := by rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x, (Complex.exp (σ x)).re ∂μ :=
        integral_mono (integrable_const _) hint.re hpt
    _ = (∫ x, Complex.exp (σ x) ∂μ).re := integral_re hint
    _ ≤ ‖∫ x, Complex.exp (σ x) ∂μ‖ := Complex.re_le_norm _

/-- **CMP 122b (1.75)**: for `‖σ‖ ≤ s ≤ 1`, `‖F‖ ≤ M` and `μ ≠ 0`, the normalised integral obeys
`‖(∫ e^σ dμ)⁻¹ ∫ e^σ F dμ‖ ≤ e^{3s} M`. -/
theorem norm_inv_integral_cexp_mul_integral_cexp_mul_le (hσm : AEStronglyMeasurable σ μ)
    (hσ : ∀ x, ‖σ x‖ ≤ s) (hs : s ≤ 1) (hF : ∀ x, ‖F x‖ ≤ M) (hμ : μ univ ≠ 0) :
    ‖(∫ x, Complex.exp (σ x) ∂μ)⁻¹ * ∫ x, Complex.exp (σ x) * F x ∂μ‖ ≤ Real.exp (3 * s) * M := by
  have hμr : 0 < μ.real univ := ENNReal.toReal_pos hμ (measure_ne_top μ univ)
  have hlow := exp_neg_two_mul_le_norm_integral_cexp hσm hσ hs
  have hpos : 0 < ‖∫ x, Complex.exp (σ x) ∂μ‖ := (mul_pos (Real.exp_pos _) hμr).trans_le hlow
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ hpos]
  calc ‖∫ x, Complex.exp (σ x) * F x ∂μ‖ ≤ Real.exp s * M * μ.real univ :=
        norm_integral_cexp_mul_le hσ hF
    _ = Real.exp (3 * s) * M * (Real.exp (-(2 * s)) * μ.real univ) := by
        rw [show s = 3 * s + -(2 * s) by ring, Real.exp_add]
        ring_nf
    _ ≤ Real.exp (3 * s) * M * ‖∫ x, Complex.exp (σ x) ∂μ‖ := by
        have hM : 0 ≤ M := by
          obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero hμ
          exact (norm_nonneg _).trans (hF x₀)
        exact mul_le_mul_of_nonneg_left hlow (mul_nonneg (Real.exp_pos _).le hM)
    _ = ‖∫ x, Complex.exp (σ x) ∂μ‖ * (Real.exp (3 * s) * M) := by ring

end MeasureTheory
