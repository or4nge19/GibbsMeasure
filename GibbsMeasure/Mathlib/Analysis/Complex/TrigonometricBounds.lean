/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Elementary bounds for the complex sine and exponential

* `Complex.re_sin`, `Complex.im_sin`: `sin (x + i y) = sin x cosh y + i cos x sinh y`.
* `Complex.abs_sin_re_le_norm_sin`: `|sin (re z)| ≤ ‖sin z‖`;
  `Complex.norm_sin_le_exp_abs_im`: `‖sin z‖ ≤ e^{|im z|}`;
  `Complex.sin_sq_sub_sinh_sq_le_re_sin_sq`: `sin² (re z) - sinh² (im z) ≤ re (sin² z)`.
* `Complex.norm_exp_sub_one_le_mul_exp`: `‖e^z - 1‖ ≤ ‖z‖ e^{‖z‖}`;
  `Complex.norm_exp_sub_one_le_rpow`: `‖e^z - 1‖ ≤ 2 e^{|re z|} ‖z‖^θ` for `0 ≤ θ ≤ 1`.
* `Real.abs_sinh_le_two_mul_abs`: `|sinh y| ≤ 2 |y|` for `|y| ≤ 1`;
  `Real.sinh_sq_le_sq_mul_one_add_sq`: `sinh² y ≤ y² (1 + y²)` for `|y| ≤ 1`.
* `Real.div_mul_le_sin`: `(sin θ / θ) x ≤ sin x` on `[0, θ]` for `θ ≤ π`, by concavity.

Searched (pin `d13f23b7`): Mathlib has `Real.mul_le_sin` (the case `θ = π / 2`),
`Complex.norm_exp_sub_one_le` (for `‖z‖ ≤ 1`) and `Complex.norm_exp_sub_sum_le_norm_mul_exp`, of
which `norm_exp_sub_one_le_mul_exp` is the first-order case; no norm bounds of `Complex.sin`.
-/

@[expose] public section

open Set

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

/-- `sinh² y ≤ y² (1 + y²)` for `|y| ≤ 1` (`cosh y ≤ e^{y²/2}` and `e^t - 1 - t ≤ t²`). -/
theorem sinh_sq_le_sq_mul_one_add_sq {y : ℝ} (hy : |y| ≤ 1) :
    sinh y ^ 2 ≤ y ^ 2 * (1 + y ^ 2) := by
  have h1 : cosh y ^ 2 ≤ exp (y ^ 2) := by
    calc cosh y ^ 2 ≤ exp (y ^ 2 / 2) ^ 2 :=
          pow_le_pow_left₀ (cosh_pos y).le (cosh_le_exp_half_sq y) 2
      _ = exp (y ^ 2) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hy2 : |y ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg y), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg y) hy
  have h2 := (abs_le.1 (abs_exp_sub_one_sub_id_le hy2)).2
  rw [sinh_sq]
  nlinarith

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

/-- **Hölder bound for `e^z - 1`**: `‖e^z - 1‖ ≤ 2 e^{|re z|} ‖z‖^θ` for `0 ≤ θ ≤ 1`. -/
theorem norm_exp_sub_one_le_rpow (z : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ‖exp z - 1‖ ≤ 2 * Real.exp |z.re| * ‖z‖ ^ θ := by
  have he : 1 ≤ Real.exp |z.re| := Real.one_le_exp (abs_nonneg _)
  have hz0 : 0 ≤ ‖z‖ ^ θ := Real.rpow_nonneg (norm_nonneg z) θ
  rcases le_total ‖z‖ 1 with hz | hz
  · have h := norm_exp_sub_one_le hz
    have h2 : ‖z‖ ≤ ‖z‖ ^ θ := Real.self_le_rpow_of_le_one (norm_nonneg z) hz h1
    nlinarith
  · have h := norm_sub_le (exp z) 1
    rw [norm_exp, norm_one] at h
    have h2 : 1 ≤ ‖z‖ ^ θ := Real.one_le_rpow hz h0
    have h3 : Real.exp z.re ≤ Real.exp |z.re| := Real.exp_le_exp.2 (le_abs_self _)
    nlinarith

end Complex
