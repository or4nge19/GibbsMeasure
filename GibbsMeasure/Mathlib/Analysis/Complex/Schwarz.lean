/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The Schwarz lemma at a critical point

The generalised Schwarz lemma `Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO` bounds
`f z - f c` by `R₂ (|z - c| / R₁)^(n + 1)` when `f w - f c = o(|w - c|^n)`. Its case `n = 1` is
the quadratic gain at a critical point, and in particular for an even function:

* `Complex.dist_le_mul_div_sq_of_mapsTo_ball_of_deriv_eq_zero`: if `f'(c) = 0`,
  `|f z - f c| ≤ R₂ (|z - c| / R₁)²`;
* `Complex.deriv_eq_zero_of_eventuallyEq_comp_neg`: an even function has `f'(0) = 0`;
* `Complex.norm_le_mul_div_sq_of_mapsTo_ball_of_even`: if `f` is even on the ball `|w| < R₁`,
  `f 0 = 0` and `|f| ≤ R₂` there, then `|f z| ≤ R₂ (|z| / R₁)²`.

On a disk of radius `ρ = L^{7/4}` these are the Cauchy gains of the normalized activity in
[RN1, §6]: the vacuum kernel, even in the connection and zero at zero connection, is at most
`N / ρ²` at `t = 1` (eq:rg-vacuum-cauchy-gain, which states `N / (ρ (ρ - 1))`), and the
quadratic kernel, zero at zero connection, at most `N / ρ`
(`Complex.dist_le_div_mul_dist_of_mapsTo_ball`, eq:rg-quadratic-cauchy-gain).

## References

* [RN1] *Relevant extraction and normalized contraction* (`RNM1.tex` of the paper host),
  Proposition `prop:rg-activity-contraction`.
-/

@[expose] public section

open Metric Set Filter

open scoped Topology

namespace Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {R₁ R₂ : ℝ} {f : ℂ → F} {c z : ℂ}

/-- **The Schwarz lemma at a critical point**: a holomorphic map of the disk `|w - c| < R₁` into
the closed ball of radius `R₂` about `f c`, with `f'(c) = 0`, satisfies
`|f z - f c| ≤ R₂ (|z - c| / R₁)²`. -/
theorem dist_le_mul_div_sq_of_mapsTo_ball_of_deriv_eq_zero (hd : DifferentiableOn ℂ f (ball c R₁))
    (h_maps : MapsTo f (ball c R₁) (closedBall (f c) R₂)) (h0 : deriv f c = 0)
    (hz : z ∈ ball c R₁) : dist (f z) (f c) ≤ R₂ * (dist z c / R₁) ^ 2 := by
  have hR₁ : 0 < R₁ := nonempty_ball.mp ⟨_, hz⟩
  have hc : HasDerivAt f 0 c := by
    rw [← h0]
    exact (hd.differentiableAt (ball_mem_nhds c hR₁)).hasDerivAt
  have h := hasDerivAt_iff_isLittleO.1 hc
  refine dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) hd h_maps ?_ hz
  simp only [smul_zero, sub_zero] at h
  simpa only [pow_one] using h.norm_right

/-- **A derivative of an even function vanishes at `0`.** -/
theorem deriv_eq_zero_of_eventuallyEq_comp_neg (h : (fun w ↦ f (-w)) =ᶠ[𝓝 0] f) :
    deriv f 0 = 0 := by
  have h1 : deriv (fun w ↦ f (-w)) 0 = deriv f 0 := h.deriv_eq
  rw [deriv_comp_neg, neg_zero] at h1
  have h2 : (2 : ℂ) • deriv f 0 = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **The quadratic Cauchy gain of an even function** ([RN1, eq:rg-vacuum-cauchy-gain]): a
holomorphic function on the disk `|w| < R₁`, even there, vanishing at `0` and bounded by `R₂`,
satisfies `|f z| ≤ R₂ (|z| / R₁)²`. -/
theorem norm_le_mul_div_sq_of_mapsTo_ball_of_even (hd : DifferentiableOn ℂ f (ball 0 R₁))
    (h_maps : MapsTo f (ball 0 R₁) (closedBall 0 R₂)) (hf0 : f 0 = 0)
    (heven : ∀ w ∈ ball (0 : ℂ) R₁, f (-w) = f w) (hz : z ∈ ball 0 R₁) :
    ‖f z‖ ≤ R₂ * (‖z‖ / R₁) ^ 2 := by
  have hR₁ : 0 < R₁ := nonempty_ball.mp ⟨_, hz⟩
  have h0 :=
    deriv_eq_zero_of_eventuallyEq_comp_neg (eventually_of_mem (ball_mem_nhds 0 hR₁) heven)
  have h := dist_le_mul_div_sq_of_mapsTo_ball_of_deriv_eq_zero hd (hf0 ▸ h_maps) h0 hz
  rwa [hf0, dist_zero_right, dist_zero_right] at h

end Complex
