/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircle.Coeff
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircle.DerivativeDecay
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import GibbsMeasure.Mathlib.Analysis.Calculus.LogDeriv

/-!
# Fourier decay of the logarithm of a norm

The real logarithm of the norm of a nonvanishing complex function gains one power of Fourier
decay from its logarithmic derivative. This follows from `(log ‖f‖)' = Re (f'/f)` and conjugate
symmetry of Fourier coefficients, without requiring the principal logarithm to be periodic.
-/

@[expose] public section

open Real MeasureTheory

namespace Complex

/-- A bound at opposite frequencies of the logarithmic derivative bounds the log-norm coefficient.
Only equality of the endpoint norms is needed for the boundary term to vanish. -/
theorem norm_fourierCoeffOn_log_norm_le {f : ℂ → ℂ} {T C : ℝ} (hT : 0 < T)
    (hf : ∀ x : ℝ, DifferentiableAt ℂ f x) (h0 : ∀ x : ℝ, f x ≠ 0)
    (hper : ‖f T‖ = ‖f 0‖)
    (hint : IntervalIntegrable (fun x : ℝ ↦ logDeriv f x) volume 0 T)
    {n : ℤ} (hn : n ≠ 0)
    (hpos : ‖fourierCoeffOn hT (fun x : ℝ ↦ logDeriv f x) n‖ ≤ C)
    (hneg : ‖fourierCoeffOn hT (fun x : ℝ ↦ logDeriv f x) (-n)‖ ≤ C) :
    ‖fourierCoeffOn hT (fun x : ℝ ↦ (Real.log ‖f x‖ : ℂ)) n‖ ≤
      T / (2 * π * |(n : ℝ)|) * C := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ (Real.log ‖f x‖ : ℂ))
      ((logDeriv f x).re : ℂ) x := by
    simpa only [logDeriv_apply] using
      ((hf x).hasDerivAt.comp_ofReal.log_norm (h0 x)).ofReal_comp
  have hi : IntervalIntegrable (fun x : ℝ ↦ ((logDeriv f x).re : ℂ)) volume 0 T :=
    ⟨hint.1.re.ofReal, hint.2.re.ofReal⟩
  have heq := fourierCoeffOn_of_hasDerivAt hT hn (fun x _ ↦ hd x) hi
  simp only [ofReal_zero, hper, sub_self, mul_zero, zero_sub, sub_zero] at heq
  have hscalar : (1 : ℂ) / (-2 * π * I * n) * -((T : ℂ) *
      fourierCoeffOn hT (fun x : ℝ ↦ ((logDeriv f x).re : ℂ)) n) =
      ((T : ℂ) / (2 * π * I * n)) *
        fourierCoeffOn hT (fun x : ℝ ↦ ((logDeriv f x).re : ℂ)) n := by ring
  rw [heq, hscalar, norm_mul]
  have hnorm : ‖(T : ℂ) / (2 * π * I * n)‖ = T / (2 * π * |(n : ℝ)|) := by
    simp [abs_of_pos hT, abs_of_pos pi_pos]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (norm_fourierCoeffOn_re_le hT hint n hpos hneg) (by positivity)

/-- A bounded iterated logarithmic derivative on a zero-free strip gives one further power of
Fourier decay for the real logarithm of the norm. -/
theorem norm_fourierCoeffOn_log_norm_le_of_iteratedDeriv_logDeriv_strip
    {f : ℂ → ℂ} {T κ M : ℝ} (hT : 0 < T) (hκ : 0 ≤ κ)
    (hper : Function.Periodic f (T : ℂ)) (hf : AnalyticOnNhd ℂ f {z | |z.im| ≤ κ})
    (h0 : ∀ z, |z.im| ≤ κ → f z ≠ 0) (r : ℕ)
    (hM : ∀ z, |z.im| ≤ κ → ‖iteratedDeriv r (logDeriv f) z‖ ≤ M)
    {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn hT (fun x : ℝ ↦ (Real.log ‖f x‖ : ℂ)) n‖ ≤
      (T / (2 * π * |(n : ℝ)|)) ^ (r + 1) * M *
        Real.exp (-(2 * π * κ * |(n : ℝ)| / T)) := by
  have ha := hf.logDeriv h0
  have hc : Continuous (fun x : ℝ ↦ logDeriv f x) :=
    continuous_iff_continuousAt.mpr fun x ↦ (ha x (by simpa using hκ)).continuousAt.comp
      continuous_ofReal.continuousAt
  have hb (m : ℤ) (hm : m ≠ 0) := norm_fourierCoeffOn_le_of_iteratedDeriv_strip
    hT hκ hper.logDeriv ha r hM hm
  have h := norm_fourierCoeffOn_log_norm_le hT
    (fun x ↦ (hf x (by simpa using hκ)).differentiableAt)
    (fun x ↦ h0 x (by simpa using hκ)) (by simpa using congrArg norm (hper 0))
    (hc.intervalIntegrable _ _) hn (hb n hn)
    (by simpa only [Int.cast_neg, abs_neg] using hb (-n) (neg_ne_zero.mpr hn))
  exact h.trans_eq (by rw [pow_succ]; ring)

end Complex
