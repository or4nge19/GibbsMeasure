/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Complex.ExpCompJet

/-!
# The logarithm of the terminal ratio

The normalized terminal ratio of the response argument is a product
`R(t) = exp 𝔓(t) · Z(t) / Z(0)` of the exponential of the accumulated determinant activities
and the terminal integral `Z = f · δ`, `δ(t)` a nonvanishing determinant and `f` a factor close to
one. On a ball (a polydisc of the probe parameters in the sup norm) this file gives:

* `AbelianGauge.TerminalLog.exists_log_terminalRatio` (RRM1 Proposition 6.1, last assertions):
  if `Z` and `𝔓` are analytic on the ball, `|Z/δ - 1| < 1` (which forces `Z, δ ≠ 0`) and
  `𝔓(0) = 0`, then `R` is analytic and nonvanishing, `R(0) = 1`, and `R` has a unique continuous
  logarithm vanishing at the centre; it is analytic.
* `AbelianGauge.TerminalLog.eqOn_log_terminalRatio` and
  `AbelianGauge.TerminalLog.norm_log_terminalRatio_sub_le` (RRM1 Proposition 7.1, the last step):
  if `exp G = exp 𝔓 · f(t)/f(0) · exp g^θ` on the ball with `G`, `g^θ`, `𝔓` continuous and
  vanishing at the centre and `|f - 1| ≤ ε ≤ 1/2`, then
  `G - (𝔓 + g⁰) = (g^θ - g⁰) + log f(t) - log f(0)` and
  `|G - (𝔓 + g⁰)| ≤ |g^θ - g⁰| + 3 ε` (principal logarithms, `|log (1 + z)| ≤ (3/2) |z|`).
* `AbelianGauge.TerminalLog.freeJet_bounds` (RRM1 (interacting-free-jet)): Cauchy's estimate for
  `N₀` with `|N₀ - 1| ≤ 1/2` on `|t| = 4r`; with `Complex.iteratedDeriv_four_eq_of_even`
  (`ℓ₀^{(4)}(0) = c₄ - 3 c₂²` for `N₀ = exp ℓ₀`, `ℓ₀` even) this is the free jet of the response.

The one-cell free logarithm `ℓ₀ = 𝔓 + g⁰` and its twisted counterpart `g^θ` are the
determinant activities (`Model/AbelianGauge/Renormalization/DeterminantFlow`) and the trace of the
matrix logarithm (`Matrix.exp_tsum_trace_log_inv_mul`); the size of `|g^θ - g⁰|` is the twist
suppression of RRM1 (interacting-twist-suppression)
(`Complex.norm_sub_le_of_two_pi_polystrip_three`), and that of `|f - 1|` the crude Gaussian
bound (`ExteriorAlgebra.WeightedEven.norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le`,
and at the terminal scale `AffineSignedPerm.exists_constant_contour_terminal_interaction_bounds`).

## References

* RRM1: *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`),
  Propositions 6.1 (`prop:interacting-factor`) and 7.1 (`prop:interacting-one-cell`).
-/

@[expose] public section

open Set Filter Topology Complex

namespace AbelianGauge.TerminalLog

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x₀ : E} {r : ℝ}

/-- A number within distance `< 1` of `1` lies in the slit plane. -/
theorem mem_slitPlane_of_norm_sub_one_lt {z : ℂ} (h : ‖z - 1‖ < 1) : z ∈ slitPlane := by
  simpa using mem_slitPlane_of_norm_lt_one h

/-- **The terminal ratio has a unique analytic logarithm** (RRM1 Proposition 6.1): on a ball,
for `Z`, `𝔓` analytic with `|Z/δ - 1| < 1` (so `Z` and `δ` do not vanish) and `𝔓(x₀) = 0`, the
ratio `R = exp 𝔓 · Z / Z(x₀)` is analytic and nonvanishing with `R(x₀) = 1`, and it has a
continuous logarithm vanishing at `x₀`, analytic, and unique among continuous logarithms
vanishing at `x₀`. -/
theorem exists_log_terminalRatio {Z δ 𝔓 : E → ℂ} (hr : 0 < r)
    (hZ : AnalyticOnNhd ℂ Z (Metric.ball x₀ r)) (h𝔓 : AnalyticOnNhd ℂ 𝔓 (Metric.ball x₀ r))
    (hf : ∀ x ∈ Metric.ball x₀ r, ‖Z x / δ x - 1‖ < 1) (h𝔓0 : 𝔓 x₀ = 0) :
    let R := fun x ↦ exp (𝔓 x) * (Z x / Z x₀)
    AnalyticOnNhd ℂ R (Metric.ball x₀ r) ∧ (∀ x ∈ Metric.ball x₀ r, R x ≠ 0) ∧ R x₀ = 1 ∧
      ∃ G : E → ℂ, ContinuousOn G (Metric.ball x₀ r) ∧ AnalyticOnNhd ℂ G (Metric.ball x₀ r) ∧
        EqOn (exp ∘ G) R (Metric.ball x₀ r) ∧ G x₀ = 0 ∧
        ∀ G' : E → ℂ, ContinuousOn G' (Metric.ball x₀ r) →
          EqOn (exp ∘ G') R (Metric.ball x₀ r) → G' x₀ = 0 → EqOn G' G (Metric.ball x₀ r) := by
  intro R
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hZ0 : ∀ x ∈ Metric.ball x₀ r, Z x ≠ 0 := fun x hx h0 ↦ by
    have := hf x hx
    rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this
    exact lt_irrefl _ this
  have hR : AnalyticOnNhd ℂ R (Metric.ball x₀ r) := fun x hx ↦
    ((h𝔓 x hx).cexp).mul ((hZ x hx).div analyticAt_const (hZ0 x₀ hx₀))
  have hR0 : ∀ x ∈ Metric.ball x₀ r, R x ≠ 0 := fun x hx ↦
    mul_ne_zero (exp_ne_zero _) (div_ne_zero (hZ0 x hx) (hZ0 x₀ hx₀))
  have hR1 : R x₀ = 1 := by
    simp only [R, h𝔓0, exp_zero, one_mul, div_self (hZ0 x₀ hx₀)]
  exact ⟨hR, hR0, hR1, exists_analyticOnNhd_eqOn_exp_comp_ball hR hR0 hr hR1⟩

/-- **The logarithm of the terminal ratio splits** (RRM1 Proposition 7.1, the last step): if
`exp G = exp 𝔓 · f(x)/f(x₀) · exp g^θ` on a ball with `G`, `𝔓`, `g^θ` continuous there and
vanishing at `x₀`, and `|f - 1| < 1`, then `G = 𝔓 + g^θ + log f(x) - log f(x₀)` on the ball
(principal logarithms). -/
theorem eqOn_log_terminalRatio {G 𝔓 gθ f : E → ℂ} (hr : 0 < r)
    (hG : ContinuousOn G (Metric.ball x₀ r)) (h𝔓 : ContinuousOn 𝔓 (Metric.ball x₀ r))
    (hgθ : ContinuousOn gθ (Metric.ball x₀ r)) (hfc : ContinuousOn f (Metric.ball x₀ r))
    (hf : ∀ x ∈ Metric.ball x₀ r, ‖f x - 1‖ < 1) (hG0 : G x₀ = 0) (h𝔓0 : 𝔓 x₀ = 0)
    (hgθ0 : gθ x₀ = 0)
    (hexp : ∀ x ∈ Metric.ball x₀ r, exp (G x) = exp (𝔓 x) * (f x / f x₀) * exp (gθ x)) :
    EqOn G (fun x ↦ 𝔓 x + gθ x + log (f x) - log (f x₀)) (Metric.ball x₀ r) := by
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hslit : ∀ x ∈ Metric.ball x₀ r, f x ∈ slitPlane := fun x hx ↦
    mem_slitPlane_of_norm_sub_one_lt (hf x hx)
  have hlog : ContinuousOn (fun x ↦ log (f x)) (Metric.ball x₀ r) := fun x hx ↦
    ((continuousAt_clog (hslit x hx)).comp_continuousWithinAt (hfc x hx))
  refine eqOn_of_exp_comp_eqOn (convex_ball x₀ r).isPreconnected hG
    (((h𝔓.add hgθ).add hlog).sub continuousOn_const) (fun x hx ↦ ?_) hx₀ ?_
  · have hf0 : f x ≠ 0 := slitPlane_ne_zero (hslit x hx)
    have hf00 : f x₀ ≠ 0 := slitPlane_ne_zero (hslit x₀ hx₀)
    simp only [Function.comp_apply, exp_sub, exp_add, exp_log hf0, exp_log hf00, hexp x hx]
    ring
  · simp [hG0, h𝔓0, hgθ0]

/-- **The one-cell error** (RRM1 (interacting-one-cell-error)): under the hypotheses of
`eqOn_log_terminalRatio` with `|f - 1| ≤ ε ≤ 1/2`, the difference of `G` from the free logarithm
`𝔓 + g⁰` is at most `|g^θ - g⁰| + 3 ε`. -/
theorem norm_log_terminalRatio_sub_le {G 𝔓 gθ g₀ f : E → ℂ} {ε : ℝ} (hr : 0 < r)
    (hG : ContinuousOn G (Metric.ball x₀ r)) (h𝔓 : ContinuousOn 𝔓 (Metric.ball x₀ r))
    (hgθ : ContinuousOn gθ (Metric.ball x₀ r)) (hfc : ContinuousOn f (Metric.ball x₀ r))
    (hε : ε ≤ 1 / 2) (hf : ∀ x ∈ Metric.ball x₀ r, ‖f x - 1‖ ≤ ε) (hG0 : G x₀ = 0)
    (h𝔓0 : 𝔓 x₀ = 0) (hgθ0 : gθ x₀ = 0)
    (hexp : ∀ x ∈ Metric.ball x₀ r, exp (G x) = exp (𝔓 x) * (f x / f x₀) * exp (gθ x))
    {x : E} (hx : x ∈ Metric.ball x₀ r) :
    ‖G x - (𝔓 x + g₀ x)‖ ≤ ‖gθ x - g₀ x‖ + 3 * ε := by
  have hx₀ : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  have hf' : ∀ y ∈ Metric.ball x₀ r, ‖f y - 1‖ < 1 := fun y hy ↦ (hf y hy).trans_lt (by linarith)
  have hsplit := eqOn_log_terminalRatio hr hG h𝔓 hgθ hfc hf' hG0 h𝔓0 hgθ0 hexp hx
  have hlog : ∀ y ∈ Metric.ball x₀ r, ‖log (f y)‖ ≤ 3 / 2 * ε := fun y hy ↦ by
    have h := norm_log_one_add_half_le_self ((hf y hy).trans hε)
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hf y hy) (by norm_num))
  rw [hsplit]
  calc ‖𝔓 x + gθ x + log (f x) - log (f x₀) - (𝔓 x + g₀ x)‖
      = ‖(gθ x - g₀ x) + log (f x) - log (f x₀)‖ := by ring_nf
    _ ≤ ‖gθ x - g₀ x‖ + ‖log (f x)‖ + ‖log (f x₀)‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ ‖gθ x - g₀ x‖ + 3 / 2 * ε + 3 / 2 * ε := by
        gcongr
        · exact hlog x hx
        · exact hlog x₀ hx₀
    _ = ‖gθ x - g₀ x‖ + 3 * ε := by ring

/-- **The free jet** (RRM1 (interacting-free-jet)): if `N` is holomorphic on the disc
`|t| < 4r`, continuous on its closure and `|N - 1| ≤ 1/2` on its boundary, then the coefficients
`c₂ = N''(0)`, `c₄ = N^{(4)}(0)` obey `|c₂| ≤ r⁻²/16`, `|c₄| ≤ r⁻⁴/16`, and the even jet
`φ(t) = 1 + c₂ t²/2 + c₄ t⁴/24` has `|φ(t) - 1| ≤ 1/6` and `|φ(t)| ≤ 2` for `|t| ≤ r`. -/
theorem freeJet_bounds {N : ℂ → ℂ} (hr : 0 < r) (hN : DiffContOnCl ℂ N (Metric.ball 0 (4 * r)))
    (hC : ∀ z ∈ Metric.sphere (0 : ℂ) (4 * r), ‖N z - 1‖ ≤ 1 / 2) :
    ‖iteratedDeriv 2 N 0‖ ≤ (r ^ 2)⁻¹ / 16 ∧ ‖iteratedDeriv 4 N 0‖ ≤ (r ^ 4)⁻¹ / 16 ∧
      ∀ t : ℂ, ‖t‖ ≤ r →
        ‖iteratedDeriv 2 N 0 * t ^ 2 / 2 + iteratedDeriv 4 N 0 * t ^ 4 / 24‖ ≤ 1 / 6 ∧
        ‖1 + iteratedDeriv 2 N 0 * t ^ 2 / 2 + iteratedDeriv 4 N 0 * t ^ 4 / 24‖ ≤ 2 := by
  have h4r : 0 < 4 * r := by linarith
  have h2 := norm_iteratedDeriv_le_of_norm_sub_one_le h4r hN hC (n := 2) two_ne_zero
  have h4 := norm_iteratedDeriv_le_of_norm_sub_one_le h4r hN hC (n := 4) four_ne_zero
  have hr2 : 0 < r ^ 2 := by positivity
  have hr4 : 0 < r ^ 4 := by positivity
  have hc2 : ‖iteratedDeriv 2 N 0‖ ≤ (r ^ 2)⁻¹ / 16 := by
    refine h2.trans (le_of_eq ?_)
    simp only [Nat.factorial]
    field_simp
    norm_num
  have hc4 : ‖iteratedDeriv 4 N 0‖ ≤ (r ^ 4)⁻¹ / 16 := by
    refine h4.trans ?_
    simp only [Nat.factorial, Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_mul]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_pow]
    rw [show (4 : ℝ) ^ 4 = 256 by norm_num]
    push_cast
    field_simp
    nlinarith
  refine ⟨hc2, hc4, fun t ht ↦ ?_⟩
  have ht0 := norm_nonneg t
  have hjet : ‖iteratedDeriv 2 N 0 * t ^ 2 / 2 + iteratedDeriv 4 N 0 * t ^ 4 / 24‖ ≤ 1 / 6 := by
    have e2 : ‖iteratedDeriv 2 N 0 * t ^ 2 / 2‖ ≤ 1 / 32 := by
      rw [norm_div, norm_mul, norm_pow, RCLike.norm_ofNat]
      have : ‖t‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht0 ht 2
      calc ‖iteratedDeriv 2 N 0‖ * ‖t‖ ^ 2 / 2 ≤ (r ^ 2)⁻¹ / 16 * r ^ 2 / 2 := by gcongr
        _ = 1 / 32 := by field_simp; norm_num
    have e4 : ‖iteratedDeriv 4 N 0 * t ^ 4 / 24‖ ≤ 1 / 384 := by
      rw [norm_div, norm_mul, norm_pow, RCLike.norm_ofNat]
      have : ‖t‖ ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ ht0 ht 4
      calc ‖iteratedDeriv 4 N 0‖ * ‖t‖ ^ 4 / 24 ≤ (r ^ 4)⁻¹ / 16 * r ^ 4 / 24 := by gcongr
        _ = 1 / 384 := by field_simp; norm_num
    calc _ ≤ ‖iteratedDeriv 2 N 0 * t ^ 2 / 2‖ + ‖iteratedDeriv 4 N 0 * t ^ 4 / 24‖ :=
          norm_add_le _ _
      _ ≤ 1 / 32 + 1 / 384 := add_le_add e2 e4
      _ ≤ 1 / 6 := by norm_num
  refine ⟨hjet, ?_⟩
  rw [add_assoc]
  calc _ ≤ ‖(1 : ℂ)‖ + ‖iteratedDeriv 2 N 0 * t ^ 2 / 2 + iteratedDeriv 4 N 0 * t ^ 4 / 24‖ :=
        norm_add_le _ _
    _ ≤ 1 + 1 / 6 := by rw [norm_one]; linarith
    _ ≤ 2 := by norm_num

end AbelianGauge.TerminalLog
