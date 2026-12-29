/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Elementary upper bounds for `e^x ± e^{-x}` and `y^k e^{-y}`

* `Real.exp_add_exp_neg_le_two_add_two_mul_sq`: `e^x + e^{-x} ≤ 2 + 2 x²` for `|x| ≤ 1`, from
  Mathlib's `Real.cosh_le_exp_half_sq` and `e^y ≤ 1 + 2 y` on `[0, 1/2]`; the upper counterpart
  of `Real.two_add_sq_le_exp_add_exp_neg`.
* `Real.exp_sub_exp_neg_le_four_mul`: `e^x - e^{-x} ≤ 4 x` for `0 ≤ x ≤ 1`.
* `Real.pow_mul_exp_neg_le_factorial`: `y^k e^{-y} ≤ k!` for `y ≥ 0`
  (`Real.pow_div_factorial_le_exp`).
-/

@[expose] public section

open scoped Nat

namespace Real

/-- `e^x + e^{-x} ≤ 2 + 2 x²` for `|x| ≤ 1`: `cosh x ≤ e^{x²/2}` (`Real.cosh_le_exp_half_sq`) and
`e^y (1 - y) ≤ 1 ≤ (1 + 2 y) (1 - y)` for `0 ≤ y ≤ 1/2`. -/
theorem exp_add_exp_neg_le_two_add_two_mul_sq {x : ℝ} (hx : |x| ≤ 1) :
    exp x + exp (-x) ≤ 2 + 2 * x ^ 2 := by
  have hc := cosh_le_exp_half_sq x
  rw [cosh_eq] at hc
  have hx2 : x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  set y := x ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by linarith
  have h1 := add_one_le_exp (-y)
  have h2 : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 : exp y ≤ 1 + 2 * y := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (exp_pos y).le, exp_pos y]
  linarith

/-- `e^x - e^{-x} ≤ 4 x` for `0 ≤ x ≤ 1`: `e^x - 1 ≤ x e^x ≤ 3 x` and `1 - e^{-x} ≤ x`. -/
theorem exp_sub_exp_neg_le_four_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exp x - exp (-x) ≤ 4 * x := by
  have h1 := add_one_le_exp (-x)
  have h2 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 : exp x ≤ 3 := (exp_le_exp.2 hx1).trans exp_one_lt_three.le
  nlinarith [mul_le_mul_of_nonneg_left h1 (exp_pos x).le, exp_pos x]

/-- `y^k e^{-y} ≤ k!` for `y ≥ 0` (`Real.pow_div_factorial_le_exp`). -/
theorem pow_mul_exp_neg_le_factorial {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    y ^ k * exp (-y) ≤ k ! := by
  have h := pow_div_factorial_le_exp (x := y) hy k
  rw [div_le_iff₀ (by positivity)] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos y)]
  linarith

end Real
