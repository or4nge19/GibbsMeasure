/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary inequalities for real powers

* `Real.rpow_le_add_one`: `x^β ≤ x + 1` for `x ≥ 0`, `0 ≤ β ≤ 1`;
* `Real.mul_one_add_log_div_le`: `r (1 + log (s / r)) ≤ 2 / (1 - α) · s^{1-α} r^α` for
  `0 < r ≤ s`, `0 ≤ α < 1` (the logarithmic interpolation of research note rs17 §15.2).
-/

@[expose] public section

namespace Real

/-- For `0 ≤ β ≤ 1`, `x^β ≤ x + 1` on `x ≥ 0`. -/
theorem rpow_le_add_one {x β : ℝ} (hx : 0 ≤ x) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    x ^ β ≤ x + 1 := by
  rcases le_or_gt x 1 with h | h
  · exact (Real.rpow_le_one hx h hβ0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le h.le hβ1).trans (by rw [Real.rpow_one]; linarith)

/-- **The logarithmic interpolation** of rs17 §15.2: for `0 < r ≤ s` and `0 ≤ α < 1`,
`r (1 + log (s / r)) ≤ 2 / (1 - α) · s^{1-α} r^α`, from `x^q log (1/x) ≤ 1/q`, `q = 1 - α`
(`log y ≤ y - 1`). -/
theorem mul_one_add_log_div_le {r s α : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hα0 : 0 ≤ α)
    (hα1 : α < 1) : r * (1 + Real.log (s / r)) ≤ 2 / (1 - α) * s ^ (1 - α) * r ^ α := by
  set q := 1 - α with hqdef
  have hq : 0 < q := by linarith
  have hs : 0 < s := hr.trans_le hrs
  have hsplit : r ^ α * r ^ q = r := by
    rw [← Real.rpow_add hr, hqdef, add_sub_cancel, Real.rpow_one]
  have hrq : r ^ q ≤ s ^ q := Real.rpow_le_rpow hr.le hrs hq.le
  have hrq0 : 0 < r ^ q := Real.rpow_pos_of_pos hr q
  have hra0 : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hsq0 : 0 < s ^ q := Real.rpow_pos_of_pos hs q
  have hlog : q * Real.log (s / r) ≤ s ^ q / r ^ q := by
    rw [← Real.log_rpow (div_pos hs hr), ← Real.div_rpow hs.le hr.le]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos hs hr) q)]
  have hkey : r ^ q * Real.log (s / r) ≤ s ^ q / q := by
    rw [le_div_iff₀ hq]
    have h := mul_le_mul_of_nonneg_left hlog hrq0.le
    rw [mul_div_cancel₀ _ hrq0.ne'] at h
    linarith
  have hsq : s ^ q ≤ s ^ q / q := by
    rw [le_div_iff₀ hq]
    nlinarith
  calc r * (1 + Real.log (s / r)) = r ^ α * r ^ q * (1 + Real.log (s / r)) := by
        rw [hsplit]
    _ = r ^ α * (r ^ q + r ^ q * Real.log (s / r)) := by ring
    _ ≤ r ^ α * (s ^ q / q + s ^ q / q) :=
        mul_le_mul_of_nonneg_left (add_le_add (hrq.trans hsq) hkey) hra0.le
    _ = 2 / q * s ^ q * r ^ α := by ring

end Real
