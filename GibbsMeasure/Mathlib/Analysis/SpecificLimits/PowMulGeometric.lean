/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A bound for `∑ (n + 1)^d qⁿ`

For `0 ≤ q < 1`, `∑_{n ≥ 0} (n + 1)^d qⁿ ≤ d! / (1 - q)^{d + 1}`
(`tsum_add_one_pow_mul_geometric_le`): `(n + 1)^d ≤ (n + 1)(n + 2)⋯(n + d) = d! C(n + d, d)` and
`∑ C(n + d, d) qⁿ = (1 - q)^{-(d + 1)}` (`tsum_choose_mul_geometric_of_norm_lt_one`).
-/

@[expose] public section

open Nat

theorem add_one_pow_le_factorial_mul_choose (n d : ℕ) :
    (n + 1) ^ d ≤ d ! * (n + d).choose d := by
  rw [← ascFactorial_eq_factorial_mul_choose]
  exact pow_succ_le_ascFactorial (n + 1) d

theorem summable_add_one_pow_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * q ^ n := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_choose_mul_geometric_of_norm_lt_one d hq).mul_left (d ! : ℝ))
  rw [← mul_assoc]
  gcongr
  exact_mod_cast add_one_pow_le_factorial_mul_choose n d

/-- **`∑ (n + 1)^d qⁿ ≤ d! / (1 - q)^{d + 1}`** for `0 ≤ q < 1`. -/
theorem tsum_add_one_pow_mul_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ d * q ^ n ≤ d ! / (1 - q) ^ (d + 1) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hs := summable_choose_mul_geometric_of_norm_lt_one d hq
  calc ∑' n : ℕ, ((n : ℝ) + 1) ^ d * q ^ n
      ≤ ∑' n : ℕ, (d ! : ℝ) * ((n + d).choose d * q ^ n) := by
        refine (summable_add_one_pow_mul_geometric hq0 hq1 d).tsum_le_tsum (fun n ↦ ?_)
          (hs.mul_left _)
        rw [← mul_assoc]
        gcongr
        exact_mod_cast add_one_pow_le_factorial_mul_choose n d
    _ = d ! / (1 - q) ^ (d + 1) := by
        rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one d hq, mul_one_div]

end
