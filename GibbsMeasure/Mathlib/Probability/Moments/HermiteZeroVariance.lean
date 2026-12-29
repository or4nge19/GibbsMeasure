/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.Hermite

/-!
# The scaled Hermite polynomial at zero variance

At variance `v = 0` the variance-scaled Hermite polynomial is the monomial, `Hₙ(x; 0) = xⁿ`:
the generating function `t ↦ exp (t x - 0 · t² / 2) = exp (x t)` has `n`-th derivative `xⁿ` at
`t = 0`.

* `ProbabilityTheory.scaledHermite_zero_variance`: `Hₙ(x; 0) = xⁿ`.
-/

@[expose] public section

namespace ProbabilityTheory

/-- **The scaled Hermite polynomial at zero variance is the monomial**: `Hₙ(x; 0) = xⁿ`
(`scaledHermite_eq_iteratedDeriv`, `iteratedDeriv_exp_const_mul`). -/
theorem scaledHermite_zero_variance (n : ℕ) (x : ℝ) : scaledHermite n 0 x = x ^ n := by
  rw [scaledHermite_eq_iteratedDeriv]
  have h : (fun t : ℝ ↦ Real.exp (t * x - 0 * t ^ 2 / 2)) = fun t ↦ Real.exp (x * t) := by
    funext t
    congr 1
    ring
  rw [h]
  simp only [iteratedDeriv_exp_const_mul, mul_zero, Real.exp_zero, mul_one]

end ProbabilityTheory

/-- info: 'ProbabilityTheory.scaledHermite_zero_variance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.scaledHermite_zero_variance
