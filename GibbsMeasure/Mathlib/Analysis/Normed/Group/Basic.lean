/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Ring.Basic

/-!
# Squared triangle inequalities in seminormed groups

* `norm_sub_sq_le_two_mul_add`: `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`.
* `norm_add_add_sq_le`: `‖a + b + c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)`.

Searched (pin `d13f23b7`): `add_sq_le` (`(a + b)² ≤ 2 (a² + b²)` in ordered rings,
`Mathlib/Algebra/Order/Ring/Basic.lean`), `rg "‖ ^ 2 ≤ 2 \*"`: no normed version.
-/

@[expose] public section

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
theorem norm_sub_sq_le_two_mul_add (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := mul_self_le_mul_self (norm_nonneg _) (norm_sub_le a b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- `‖a + b + c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)`. -/
theorem norm_add_add_sq_le (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le a b])
  have h2 := mul_self_le_mul_self (norm_nonneg _) h
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
