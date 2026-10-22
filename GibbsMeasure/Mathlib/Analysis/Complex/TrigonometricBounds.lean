/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Elementary bounds for the complex sine and exponential

* `Complex.re_sin`, `Complex.im_sin`: `sin (x + i y) = sin x cosh y + i cos x sinh y`.
* `Complex.abs_sin_re_le_norm_sin`: `|sin (re z)| ≤ ‖sin z‖`;
  `Complex.norm_sin_le_exp_abs_im`: `‖sin z‖ ≤ e^{|im z|}`;
  `Complex.sin_sq_sub_sinh_sq_le_re_sin_sq`: `sin² (re z) - sinh² (im z) ≤ re (sin² z)`.
* `Complex.norm_exp_sub_one_le_mul_exp`: `‖e^z - 1‖ ≤ ‖z‖ e^{‖z‖}`.
* `Real.abs_sinh_le_two_mul_abs`: `|sinh y| ≤ 2 |y|` for `|y| ≤ 1`.
* `Real.div_mul_le_sin`: `(sin θ / θ) x ≤ sin x` on `[0, θ]` for `θ ≤ π`, by concavity.
* `Differentiable.eventually_ne_zero`: an entire function that does not vanish identically has
  isolated zeros.

Searched (pin `d13f23b7`): Mathlib has `Real.mul_le_sin` (the case `θ = π / 2`),
`Complex.norm_exp_sub_one_le` (for `‖z‖ ≤ 1`) and `Complex.norm_exp_sub_sum_le_norm_mul_exp`, of
which `norm_exp_sub_one_le_mul_exp` is the first-order case; no norm bounds of `Complex.sin`.
-/

@[expose] public section

open Filter Topology Set

namespace Real

/-- `|sinh y| ≤ 2 |y|` for `|y| ≤ 1`. -/
theorem abs_sinh_le_two_mul_abs {y : ℝ} (hy : |y| ≤ 1) : |sinh y| ≤ 2 * |y| := by
  have h1 := Real.abs_exp_sub_one_le hy
  have h2 := Real.abs_exp_sub_one_le (x := -y) (by rwa [abs_neg])
  rw [abs_neg] at h2
  rw [Real.sinh_eq, abs_div, abs_two,
    show exp y - exp (-y) = (exp y - 1) - (exp (-y) - 1) by ring]
  have := abs_sub (exp y - 1) (exp (-y) - 1)
  linarith

/-- **Concavity of `sin`**: `(sin θ / θ) x ≤ sin x` for `0 ≤ x ≤ θ ≤ π`. -/
theorem div_mul_le_sin {θ x : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ π) (hx : 0 ≤ x) (hxθ : x ≤ θ) :
    sin θ / θ * x ≤ sin x := by
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hθm : θ ∈ Icc 0 π := ⟨hθ.le, hθπ⟩
  have h := strictConcaveOn_sin_Icc.concaveOn.2 h0 hθm
    (show 0 ≤ 1 - x / θ by rw [sub_nonneg, div_le_one hθ]; exact hxθ)
    (show 0 ≤ x / θ by positivity) (show 1 - x / θ + x / θ = 1 by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h
  rw [div_mul_cancel₀ x hθ.ne'] at h
  calc sin θ / θ * x = x / θ * sin θ := by ring
    _ ≤ sin x := h

end Real

namespace Complex

theorem re_sin (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
  rw [sin_eq z]
  simp [← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh]

theorem im_sin (z : ℂ) : (sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [sin_eq z]
  simp [← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh]

/-- `|sin (re z)| ≤ ‖sin z‖`. -/
theorem abs_sin_re_le_norm_sin (z : ℂ) : |Real.sin z.re| ≤ ‖sin z‖ := by
  refine le_trans ?_ (abs_re_le_norm (sin z))
  rw [re_sin, abs_mul, abs_of_pos (Real.cosh_pos _)]
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh _)

/-- `‖sin z‖ ≤ e^{|im z|}`. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖exp (-z * I)‖ = Real.exp z.im := by rw [norm_exp]; simp
  have h2 : ‖exp (z * I)‖ = Real.exp (-z.im) := by rw [norm_exp]; simp
  have h3 := Real.exp_le_exp.2 (le_abs_self z.im)
  have h4 := Real.exp_le_exp.2 (neg_le_abs z.im)
  have h5 := norm_sub_le (exp (-z * I)) (exp (z * I))
  rw [sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_two]
  linarith

/-- `sin² (re z) - sinh² (im z) ≤ re (sin² z)`. -/
theorem sin_sq_sub_sinh_sq_le_re_sin_sq (z : ℂ) :
    Real.sin z.re ^ 2 - Real.sinh z.im ^ 2 ≤ (sin z ^ 2).re := by
  rw [sq (sin z), mul_re, re_sin, im_sin]
  have hc := Real.cosh_sq z.im
  have hs := Real.cos_sq' z.re
  have e : Real.sin z.re * Real.cosh z.im * (Real.sin z.re * Real.cosh z.im) -
      Real.cos z.re * Real.sinh z.im * (Real.cos z.re * Real.sinh z.im) =
      Real.sin z.re ^ 2 - Real.sinh z.im ^ 2 + 2 * (Real.sin z.re * Real.sinh z.im) ^ 2 := by
    linear_combination (Real.sin z.re ^ 2) * hc - (Real.sinh z.im ^ 2) * hs
  rw [e]
  nlinarith [sq_nonneg (Real.sin z.re * Real.sinh z.im)]

/-- `‖e^z - 1‖ ≤ ‖z‖ e^{‖z‖}`. -/
theorem norm_exp_sub_one_le_mul_exp (z : ℂ) : ‖exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using norm_exp_sub_sum_le_norm_mul_exp z 1

end Complex

/-- **Isolated zeros**: an entire function that does not vanish identically has no zero in a
punctured neighbourhood of any point. -/
theorem Differentiable.eventually_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) (z₀ : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := by
  rcases (hf.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have hU : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
    exact absurd (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z₀) h (mem_univ w)) hw
  · exact h
