/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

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

**The relative denominator** (research note RS18, round 2, (3.9)–(3.10), (12.7); the normalizing
integral of CMP 122 (1989) 355, p. 358, after analytic continuation):

* `norm_integral_cexp_div_sub_one_le` (3.9): `‖∫ e^σ dμ / μ(univ) - 1‖ ≤ e^s - 1`;
* `integral_cexp_ne_zero_and_norm_log_le` (3.10): for `s < log 2` the integral does not vanish and
  the principal logarithm of the normalised integral is at most `-log (2 - e^s)` (the series
  bound `Complex.norm_log_one_add_le_neg_log_one_sub`); this is sharper than (1.74) in the
  relative error and reaches `s < log 2` instead of `s ≤ 1` for the nonvanishing;
* `norm_half_mul_apply_apply_add_add_le` (12.7): the budget of the relative exponent
  `½ (K(z) - K(0))(B, B) + (ℓ(z) - ℓ(0)) B + (r_z - r_0)(B)` on the ball `‖B‖ ≤ R_B`,
  `½ d_K R_B² + d_ℓ R_B + d_r`.

The physical bounds `d_K`, `d_ℓ`, `d_r` of the actual analytic chart (RS18 R4, after R1–R2) are not
proved here.
-/

@[expose] public section

open MeasureTheory Set

/-- **The logarithm series bound**: `‖log (1 + z)‖ ≤ -log (1 - ‖z‖)` for `‖z‖ < 1`. -/
theorem Complex.norm_log_one_add_le_neg_log_one_sub {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 + z)‖ ≤ -Real.log (1 - ‖z‖) := by
  have hc := Complex.hasSum_taylorSeries_log hz
  have hr0 := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖z‖) (by rwa [abs_norm])
  have hr : HasSum (fun n : ℕ ↦ ‖z‖ ^ n / n) (-Real.log (1 - ‖z‖)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
      sub_zero]
    convert hr0 using 2 with n
    push_cast
    ring
  refine hc.norm_le_of_bounded hr fun n ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]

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

/-- **The relative denominator** (RS18 (3.9)): for `‖σ‖ ≤ s` and `μ ≠ 0`,
`‖∫ e^σ dμ / μ(univ) - 1‖ ≤ e^s - 1`. -/
theorem norm_integral_cexp_div_sub_one_le (hσm : AEStronglyMeasurable σ μ)
    (hσ : ∀ x, ‖σ x‖ ≤ s) (hμ : μ univ ≠ 0) :
    ‖(∫ x, Complex.exp (σ x) ∂μ) / (μ.real univ : ℂ) - 1‖ ≤ Real.exp s - 1 := by
  have hμr : 0 < μ.real univ := ENNReal.toReal_pos hμ (measure_ne_top μ univ)
  have hμc : (μ.real univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμr.ne'
  have hint : Integrable (fun x ↦ Complex.exp (σ x)) μ :=
    Integrable.of_bound (Complex.continuous_exp.comp_aestronglyMeasurable hσm) (Real.exp s)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hσ x)))
  have hsub : (∫ x, Complex.exp (σ x) ∂μ) / (μ.real univ : ℂ) - 1 =
      (∫ x, (Complex.exp (σ x) - 1) ∂μ) / (μ.real univ : ℂ) := by
    rw [integral_sub hint (integrable_const _), integral_const, Complex.real_smul, mul_one,
      sub_div, div_self hμc]
  have hpt : ∀ x, ‖Complex.exp (σ x) - 1‖ ≤ Real.exp s - 1 := fun x ↦ by
    have h := NormedSpace.norm_exp_sub_one_le (𝔸 := ℂ) (σ x)
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.trans (by linarith [Real.exp_le_exp.2 (hσ x)])
  rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg hμr.le, div_le_iff₀ hμr]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hpt)

/-- **The denominator does not vanish and has a bounded logarithm** (RS18 (3.10)): for
`‖σ‖ ≤ s < log 2` and `μ ≠ 0`, `∫ e^σ dμ ≠ 0` and
`‖log (∫ e^σ dμ / μ(univ))‖ ≤ -log (2 - e^s)`. -/
theorem integral_cexp_ne_zero_and_norm_log_le (hσm : AEStronglyMeasurable σ μ)
    (hσ : ∀ x, ‖σ x‖ ≤ s) (hs : s < Real.log 2) (hμ : μ univ ≠ 0) :
    ∫ x, Complex.exp (σ x) ∂μ ≠ 0 ∧
      ‖Complex.log ((∫ x, Complex.exp (σ x) ∂μ) / (μ.real univ : ℂ))‖ ≤
        -Real.log (2 - Real.exp s) := by
  have hu := norm_integral_cexp_div_sub_one_le hσm hσ hμ
  set w := (∫ x, Complex.exp (σ x) ∂μ) / (μ.real univ : ℂ) with hw
  have hes : Real.exp s < 2 := by
    calc Real.exp s < Real.exp (Real.log 2) := Real.exp_lt_exp.2 hs
      _ = 2 := Real.exp_log two_pos
  have hu1 : ‖w - 1‖ < 1 := by linarith
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [hw, h0, zero_div, zero_sub, norm_neg, norm_one] at hu1
    exact lt_irrefl _ hu1
  · have hlog := Complex.norm_log_one_add_le_neg_log_one_sub hu1
    rw [add_sub_cancel] at hlog
    refine hlog.trans (neg_le_neg (Real.log_le_log (by linarith) (by linarith)))

/-- **The budget of the relative exponent** (RS18 (12.7)): for a bilinear form `q`, a linear form
`ℓ` and `‖B‖ ≤ R`, `‖½ q(B, B) + ℓ B + ρ‖ ≤ ½ ‖q‖ R² + ‖ℓ‖ R + ‖ρ‖`, with `q = K(z) - K(0)`,
`ℓ = ℓ(z) - ℓ(0)`, `ρ = r_z(B) - r_0(B)` the differences of the continued exponent from the real
one. -/
theorem norm_half_mul_apply_apply_add_add_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (q : E →L[ℝ] E →L[ℝ] ℂ) (ℓ : E →L[ℝ] ℂ) (ρ : ℂ) {B : E} {R : ℝ}
    (hB : ‖B‖ ≤ R) :
    ‖(1 / 2 : ℂ) * q B B + ℓ B + ρ‖ ≤ ‖q‖ * R ^ 2 / 2 + ‖ℓ‖ * R + ‖ρ‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hB
  have hq : ‖q B B‖ ≤ ‖q‖ * R ^ 2 := by
    calc ‖q B B‖ ≤ ‖q B‖ * ‖B‖ := (q B).le_opNorm B
      _ ≤ ‖q‖ * ‖B‖ * ‖B‖ := by gcongr; exact q.le_opNorm B
      _ ≤ ‖q‖ * R * R := by gcongr
      _ = ‖q‖ * R ^ 2 := by ring
  have hl : ‖ℓ B‖ ≤ ‖ℓ‖ * R := (ℓ.le_opNorm B).trans (by gcongr)
  calc ‖(1 / 2 : ℂ) * q B B + ℓ B + ρ‖
      ≤ ‖(1 / 2 : ℂ) * q B B‖ + ‖ℓ B‖ + ‖ρ‖ := norm_add₃_le
    _ = ‖q B B‖ / 2 + ‖ℓ B‖ + ‖ρ‖ := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_two]
        ring
    _ ≤ ‖q‖ * R ^ 2 / 2 + ‖ℓ‖ * R + ‖ρ‖ := by linarith

end MeasureTheory
