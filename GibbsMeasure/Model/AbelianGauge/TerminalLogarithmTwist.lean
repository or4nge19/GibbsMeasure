/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.TerminalLogarithm
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PolystripOscillation

/-!
# The one-cell interacting error from the twist suppression

QED3.tex 31a47c5 prop:interacting-one-cell l.18210–18216: "The one-cell interacting error
`w_c(t) = 𝒢(t e_c; θ, A) - ℓ₀(t)` is analytic, vanishes at zero, and obeys
`|w_c(t)| ≤ 3 e_*^{1/4-9ε}` (`|t| < t_x^+`)". Its proof (l.18354–18408) has three inputs: the
normalized logarithm identity `w_c = g_D^θ - g_D^0 + log f_int(t e_c) - log f_int(0)`
(l.18396–18401, with eq:interacting-factor-definition l.18068–18070), the factor bound
`|f_int - 1| ≤ e_*^{1/4-9ε}/2` (prop:interacting-factor, l.18088–18091), and the twist
suppression `|g_D^θ - g_D^0| ≤ 52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}` (eq:interacting-twist-suppression,
l.18376–18393, from a `2π`-periodic holomorphic `θ ↦ g_D^θ` bounded by `B_1` on the strip
`|Im θ_μ| ≤ τ_s`, l.18354–18374, and the condition `52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}` of l.18190).

Here the three sentences as ONE statement at the generality of
`AbelianGauge.TerminalLog.norm_log_terminalRatio_sub_le` (a ball of a complex normed space of
probe parameters), a REDUCTION on those inputs, composed with
`Complex.norm_sub_le_of_two_pi_polystrip_three`, and a witness at a nonconstant periodic family.

* `AbelianGauge.TerminalLog.analyticOnNhd_sub_and_norm_sub_le_of_polystrip`: the reduction.
* `AbelianGauge.TerminalLog.analyticOnNhd_sub_and_norm_sub_le_of_polystrip_witness`: its witness.

Not here, said first: the carrier's `𝒢`, `f_int` and `g_D^θ` at the chamber data with a twist
`θ ≠ 0` (the twisted coarse logarithm, its periodicity and its strip bound `B_1` are not formed);
the factor bound at the terminal interaction.
-/

@[expose] public section

open Set Filter Topology Complex

namespace AbelianGauge.TerminalLog

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x₀ : E} {r : ℝ}

/-- **eq:interacting-one-cell-error from the twist suppression: a REDUCTION** (QED3.tex 31a47c5
prop:interacting-one-cell l.18210–18216, proof l.18354–18408). PREMISES, named first: the
normalized logarithm identity `exp G = exp 𝔓 · f/f(x₀) · exp g^θ` on the ball (l.18396–18401);
the factor bound `|f - 1| ≤ δ/2` (prop:interacting-factor l.18088–18091 with
`δ = e_*^{1/4-9ε}`); the twisted family `w ↦ g(w, x)`, `2π`-periodic in each twist, holomorphic on
the open strip `|Im w_μ| < τ` and bounded there by `B` at every point of the ball (l.18354–18374),
equal to `g₀` at the zero twist; the condition `52 B e^{-τ} ≤ δ` (l.18190); `τ ≥ 1`, `δ ≤ 1`.
WEAKER than the print, said first: abstract (the carrier's `𝒢`, `f_int` and `g_D^θ` at the chamber
data are not formed at `θ ≠ 0`); the strip is open (the print: a closed strip, an interior width
and its limit, l.18380); one real twist `θ` against `θ = 0` (the print: two real values).
STRONGER: the oscillation constant `50` (the print's `52`); `δ ≤ 1` for `e_*^{1/4-9ε} ≤ 1/8`.
Shown, for `G`, `𝔓`, `g₀` analytic and `f` continuous on the ball, all of them except `f`
vanishing at its centre, and `g(θ, ·)` continuous there and vanishing at the centre: the error
`G - (𝔓 + g₀)` is analytic on the ball, vanishes at the centre, and has modulus at most `3 δ`. -/
theorem analyticOnNhd_sub_and_norm_sub_le_of_polystrip {G 𝔓 f g₀ : E → ℂ}
    {g : (Fin 3 → ℂ) → E → ℂ} (θ : Fin 3 → ℝ) {τ B δ : ℝ} (hr : 0 < r) (hτ : 1 ≤ τ)
    (hδ1 : δ ≤ 1) (hGa : AnalyticOnNhd ℂ G (Metric.ball x₀ r))
    (h𝔓a : AnalyticOnNhd ℂ 𝔓 (Metric.ball x₀ r)) (hg₀a : AnalyticOnNhd ℂ g₀ (Metric.ball x₀ r))
    (hgθ : ContinuousOn (g fun i ↦ (θ i : ℂ)) (Metric.ball x₀ r))
    (hfc : ContinuousOn f (Metric.ball x₀ r)) (hf : ∀ x ∈ Metric.ball x₀ r, ‖f x - 1‖ ≤ δ / 2)
    (hG0 : G x₀ = 0) (h𝔓0 : 𝔓 x₀ = 0) (hgθ0 : g (fun i ↦ (θ i : ℂ)) x₀ = 0) (hg₀0 : g₀ x₀ = 0)
    (hexp : ∀ x ∈ Metric.ball x₀ r,
      exp (G x) = exp (𝔓 x) * (f x / f x₀) * exp (g (fun i ↦ (θ i : ℂ)) x))
    (hg₀ : ∀ x ∈ Metric.ball x₀ r, g₀ x = g 0 x)
    (hper : ∀ x ∈ Metric.ball x₀ r, ∀ μ w, g (w + Pi.single μ (2 * Real.pi : ℂ)) x = g w x)
    (hd : ∀ x ∈ Metric.ball x₀ r,
      DifferentiableOn ℂ (fun w ↦ g w x) {w | ∀ μ, |(w μ).im| < τ})
    (hB : ∀ x ∈ Metric.ball x₀ r, ∀ w, (∀ μ, |(w μ).im| < τ) → ‖g w x‖ ≤ B)
    (hcond : 52 * B * Real.exp (-τ) ≤ δ) :
    AnalyticOnNhd ℂ (fun x ↦ G x - (𝔓 x + g₀ x)) (Metric.ball x₀ r) ∧
      G x₀ - (𝔓 x₀ + g₀ x₀) = 0 ∧
      ∀ x ∈ Metric.ball x₀ r, ‖G x - (𝔓 x + g₀ x)‖ ≤ 3 * δ := by
  refine ⟨hGa.sub (h𝔓a.add hg₀a), by simp [hG0, h𝔓0, hg₀0], fun x hx ↦ ?_⟩
  have h1 := norm_log_terminalRatio_sub_le (g₀ := g₀) hr hGa.continuousOn h𝔓a.continuousOn hgθ
    hfc (by linarith) hf hG0 h𝔓0 hgθ0 hexp hx
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (hB x hx 0 fun μ ↦ by simpa using zero_lt_one.trans_le hτ)
  have h0 : (fun i ↦ ((0 : Fin 3 → ℝ) i : ℂ)) = 0 := by
    funext i
    simp
  have h2 : ‖g (fun i ↦ (θ i : ℂ)) x - g₀ x‖ ≤ 50 * B * Real.exp (-τ) := by
    have h := Complex.norm_sub_le_of_two_pi_polystrip_three (G := fun w ↦ g w x) hτ (hper x hx)
      (hd x hx) (hB x hx) θ 0
    rw [hg₀ x hx, ← h0]
    exact h
  have hBe : 0 ≤ B * Real.exp (-τ) := mul_nonneg hB0 (Real.exp_pos _).le
  linarith

/-- **The one-cell error statement APPLIED at a nonconstant periodic family** (witness of
`analyticOnNhd_sub_and_norm_sub_le_of_polystrip`). NOT shown, said first: anything about the
carrier's `𝒢`, `f_int` and `g_D^θ` at the chamber data; the datum is a model one on `E = ℂ`.
Shown: at the centre `0`, radius `1`, strip width `τ = 1`, `δ = 1`, `B = (e + 1)/400`, the factor
`f = 1`, `𝔓 = 0`, the zero-twist value `g₀ = 0` and the `2π`-periodic family
`g(w, x) = x (e^{i w_0} - 1)/400`, at the twist `θ = (π, π, π)` with `G = g(θ, ·)`: every premise
holds, the three conclusions hold, and the error is `G(x) - (𝔓(x) + g₀(x)) = -x/200`, nonzero
off `x = 0`. -/
theorem analyticOnNhd_sub_and_norm_sub_le_of_polystrip_witness :
    (AnalyticOnNhd ℂ (fun x : ℂ ↦ x * (exp (I * Real.pi) - 1) / 400 - (0 + 0))
        (Metric.ball 0 1) ∧
      (0 : ℂ) * (exp (I * Real.pi) - 1) / 400 - (0 + 0) = 0 ∧
      ∀ x ∈ Metric.ball (0 : ℂ) 1, ‖x * (exp (I * Real.pi) - 1) / 400 - (0 + 0)‖ ≤ 3 * 1) ∧
    ∀ x : ℂ, x * (exp (I * Real.pi) - 1) / 400 - (0 + 0) = -(x / 200) := by
  have hdiff : ∀ x : ℂ,
      Differentiable ℂ (fun w : Fin 3 → ℂ ↦ x * (exp (I * w 0) - 1) / 400) := by
    intro x
    fun_prop
  have hGd : Differentiable ℂ (fun x : ℂ ↦ x * (exp (I * Real.pi) - 1) / 400) := by fun_prop
  have hGa : AnalyticOnNhd ℂ (fun x : ℂ ↦ x * (exp (I * Real.pi) - 1) / 400)
      (Metric.ball 0 1) :=
    hGd.differentiableOn.analyticOnNhd Metric.isOpen_ball
  have hpi : exp (I * Real.pi) = -1 := by
    rw [mul_comm]
    exact exp_pi_mul_I
  have hcond : 52 * ((Real.exp 1 + 1) / 400) * Real.exp (-1) ≤ 1 := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have h3 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have h4 : (Real.exp 1 + 1) * Real.exp (-1) ≤ 4 * 1 :=
      mul_le_mul (by linarith) h2 h3 (by norm_num)
    linarith
  have hper : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ (μ : Fin 3) (w : Fin 3 → ℂ),
      (fun (w : Fin 3 → ℂ) (x : ℂ) ↦ x * (exp (I * w 0) - 1) / 400)
          (w + Pi.single μ (2 * Real.pi : ℂ)) x =
        (fun (w : Fin 3 → ℂ) (x : ℂ) ↦ x * (exp (I * w 0) - 1) / 400) w x := by
    intro x _ μ w
    have h : exp (I * ((w + Pi.single μ (2 * Real.pi : ℂ) : Fin 3 → ℂ) 0)) =
        exp (I * w 0) := by
      rcases eq_or_ne μ 0 with rfl | hμ
      · rw [Pi.add_apply, Pi.single_eq_same, mul_add, exp_add,
          show I * (2 * Real.pi : ℂ) = 2 * Real.pi * I by ring, exp_two_pi_mul_I, mul_one]
      · rw [Pi.add_apply, Pi.single_eq_of_ne' hμ, add_zero]
    simp only [h]
  have hB : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ w : Fin 3 → ℂ, (∀ μ, |(w μ).im| < 1) →
      ‖(fun (w : Fin 3 → ℂ) (x : ℂ) ↦ x * (exp (I * w 0) - 1) / 400) w x‖ ≤
        (Real.exp 1 + 1) / 400 := by
    intro x hx w hw
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    have he : ‖exp (I * w 0)‖ ≤ Real.exp 1 := by
      rw [norm_exp, I_mul_re]
      have h0 := abs_lt.1 (hw 0)
      exact Real.exp_le_exp.2 (by linarith [h0.1])
    have h1 : ‖exp (I * w 0) - 1‖ ≤ Real.exp 1 + 1 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    change ‖x * (exp (I * w 0) - 1) / 400‖ ≤ (Real.exp 1 + 1) / 400
    rw [norm_div, norm_mul, show ‖(400 : ℂ)‖ = 400 by norm_num,
      div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 400)]
    calc ‖x‖ * ‖exp (I * w 0) - 1‖ ≤ 1 * (Real.exp 1 + 1) :=
          mul_le_mul hx1.le h1 (norm_nonneg _) zero_le_one
      _ = Real.exp 1 + 1 := one_mul _
  refine ⟨analyticOnNhd_sub_and_norm_sub_le_of_polystrip (x₀ := (0 : ℂ)) (r := 1)
    (G := fun x : ℂ ↦ x * (exp (I * Real.pi) - 1) / 400) (𝔓 := fun _ ↦ 0) (f := fun _ ↦ 1)
    (g₀ := fun _ ↦ 0) (g := fun (w : Fin 3 → ℂ) (x : ℂ) ↦ x * (exp (I * w 0) - 1) / 400)
    (fun _ ↦ Real.pi) (τ := 1) (B := (Real.exp 1 + 1) / 400) (δ := 1) one_pos le_rfl le_rfl
    hGa analyticOnNhd_const analyticOnNhd_const hGa.continuousOn continuousOn_const
    (fun x _ ↦ by norm_num) (by simp) rfl (by simp) rfl (fun x _ ↦ by simp)
    (fun x _ ↦ by simp) hper (fun x _ ↦ (hdiff x).differentiableOn) hB hcond,
    fun x ↦ ?_⟩
  rw [hpi]
  ring

end AbelianGauge.TerminalLog
