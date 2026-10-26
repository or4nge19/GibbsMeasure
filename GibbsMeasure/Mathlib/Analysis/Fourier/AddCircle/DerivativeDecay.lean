/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.StripDecay
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Periodic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Fourier decay from a bounded analytic derivative on a strip

For any positive period `T`, a bound `M` on the `r`-th derivative on `|Im z| ≤ κ` gives
`‖f̂(n)‖ ≤ M (T / (2π|n|))^r exp (-2πκ|n| / T)` for `n ≠ 0`. The coefficient is Mathlib's
`fourierCoeffOn`, normalized by the interval length. No bound on the lower derivatives is needed.
-/

@[expose] public section

open Complex Real MeasureTheory Set intervalIntegral
open scoped Interval

namespace Complex

/-- Contour-shift decay for the normalized Fourier coefficients of any positive-period function. -/
theorem norm_fourierCoeffOn_le_of_strip {f : ℂ → ℂ} {T κ M : ℝ} (hT : 0 < T) (hκ : 0 ≤ κ)
    (hper : Function.Periodic f (T : ℂ))
    (hd : DifferentiableOn ℂ f {z | |z.im| ≤ κ})
    (hM : ∀ z, |z.im| ≤ κ → ‖f z‖ ≤ M) (n : ℤ) :
    ‖fourierCoeffOn hT (fun x : ℝ ↦ f x) n‖ ≤
      M * rexp (-(2 * π * κ * |(n : ℝ)| / T)) := by
  have hstrip {z : ℂ} (hz : |z.im| ≤ κ / T) : |((T : ℂ) * z).im| ≤ κ := by
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul,
      abs_of_pos hT, mul_comm T] using (le_div_iff₀ hT).mp hz
  have h := norm_integral_exp_mul_le_of_strip (f := fun z ↦ f (T * z))
    (κ := κ / T) (div_nonneg hκ hT.le)
    (fun z ↦ by simpa only [mul_add, mul_one] using hper ((T : ℂ) * z))
    (hd.comp (differentiable_const _ |>.mul differentiable_id).differentiableOn
      fun _ hz ↦ hstrip hz)
    (fun z hz ↦ hM _ (hstrip hz)) n
  have heq : fourierCoeffOn hT (fun x : ℝ ↦ f x) n =
      ∫ x : ℝ in (0 : ℝ)..1, cexp (-2 * π * I * n * x) * f (T * x) := by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, one_div, smul_eq_mul]
    have hscale := integral_comp_mul_left
      (fun x : ℝ ↦ fourier (-n) (x : AddCircle T) * f x) hT.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at hscale
    simp only [fourier_coe_apply, real_smul, ofReal_inv, sub_zero] at hscale ⊢
    rw [← hscale]
    apply integral_congr
    intro x _
    push_cast
    congr 2
    field_simp [ofReal_ne_zero.mpr hT.ne']
  rw [heq]
  convert h using 1
  congr 2
  ring

/-- Integration by parts and a contour shift give polynomial times exponential Fourier decay. -/
theorem norm_fourierCoeffOn_le_of_iteratedDeriv_strip {f : ℂ → ℂ} {T κ M : ℝ}
    (hT : 0 < T) (hκ : 0 ≤ κ) (hper : Function.Periodic f (T : ℂ))
    (hf : AnalyticOnNhd ℂ f {z | |z.im| ≤ κ}) (r : ℕ)
    (hM : ∀ z, |z.im| ≤ κ → ‖iteratedDeriv r f z‖ ≤ M) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn hT (fun x : ℝ ↦ f x) n‖ ≤
      (T / (2 * π * |(n : ℝ)|)) ^ r * M * rexp (-(2 * π * κ * |(n : ℝ)| / T)) := by
  have ha (j : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv j f) {z | |z.im| ≤ κ} := by
    simpa only [iteratedDeriv_eq_iterate] using hf.iterated_deriv j
  have hreal (j : ℕ) (x : ℝ) : AnalyticAt ℂ (iteratedDeriv j f) x :=
    ha j x (by simpa using hκ)
  have hc (j : ℕ) : Continuous (fun x : ℝ ↦ iteratedDeriv j f x) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hreal j x).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hstep (j : ℕ) :
      fourierCoeffOn hT (fun x : ℝ ↦ iteratedDeriv j f x) n =
        ((T : ℂ) / (2 * π * I * n)) *
          fourierCoeffOn hT (fun x : ℝ ↦ iteratedDeriv (j + 1) f x) n := by
    have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ iteratedDeriv j f x)
        (iteratedDeriv (j + 1) f x) x := by
      simpa only [iteratedDeriv_succ] using (hreal j x).differentiableAt.hasDerivAt.comp_ofReal
    have hp := hper.iteratedDeriv j 0
    simp only [zero_add] at hp
    rw [fourierCoeffOn_of_hasDerivAt hT hn (fun x _ ↦ hd x) ((hc (j + 1)).intervalIntegrable _ _),
      ofReal_zero, hp, sub_self, mul_zero, zero_sub, sub_zero]
    ring
  have heq : ∀ j, fourierCoeffOn hT (fun x : ℝ ↦ f x) n =
      ((T : ℂ) / (2 * π * I * n)) ^ j *
        fourierCoeffOn hT (fun x : ℝ ↦ iteratedDeriv j f x) n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [ih, hstep j, pow_succ]; ring
  rw [heq r, norm_mul, norm_pow]
  have hnorm : ‖(T : ℂ) / (2 * π * I * n)‖ = T / (2 * π * |(n : ℝ)|) := by
    simp [abs_of_pos hT, abs_of_pos pi_pos]
  rw [hnorm, mul_assoc ((T / (2 * π * |(n : ℝ)|)) ^ r)]
  exact mul_le_mul_of_nonneg_left
    (norm_fourierCoeffOn_le_of_strip hT hκ (hper.iteratedDeriv r)
      (ha r).differentiableOn hM n) (by positivity)

end Complex
