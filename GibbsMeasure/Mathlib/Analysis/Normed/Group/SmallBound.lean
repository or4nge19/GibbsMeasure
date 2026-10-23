/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity

/-!
# A vector bounded by `C t²` for all small `t` is zero

`norm_eq_zero_of_le_mul_sq`: if `‖a‖ ≤ C t²` for every `t ∈ (0, 1]`, then `‖a‖ = 0`. This is the
uniqueness step of an asymptotic expansion `f(t) = tⁿ a + O(t^{n+2})`.

Intended home: `Mathlib/Analysis/Normed/Group/Basic.lean`.

## Searches

Mathlib `d13f23b7` has `le_of_forall_pos_le_add`-type lemmas and `norm_le_zero_iff`; no form with
a quadratic bound on `(0, 1]`.
-/

@[expose] public section

theorem norm_eq_zero_of_le_mul_sq {E : Type*} [SeminormedAddCommGroup E] {a : E} {C : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖a‖ ≤ C * t ^ 2) : ‖a‖ = 0 := by
  by_contra hne
  have hpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm hne)
  have hC : 0 ≤ C := by
    by_contra hC
    push Not at hC
    have := h 1 one_pos le_rfl
    nlinarith
  set s := min 1 (‖a‖ / (2 * (C + 1)))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ ‖a‖ / (2 * (C + 1)) := min_le_right _ _
  have h1 : C * s ^ 2 ≤ (C + 1) * s := by
    have : C * s ^ 2 ≤ C * s := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs0.le hs1) hC
    nlinarith
  have h2 : (C + 1) * s ≤ ‖a‖ / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    rw [le_div_iff₀ (by positivity)] at hs2
    nlinarith
  have := h s hs0 hs1
  linarith
