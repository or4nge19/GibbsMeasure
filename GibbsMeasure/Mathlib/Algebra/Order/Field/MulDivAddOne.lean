/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# `k (ρ / (k + 1)) < ρ`

In a linearly ordered field, for `k ≥ 0` and `ρ > 0`, `k * (ρ / (k + 1)) < ρ`: on the ball of
radius `ρ / (k + 1)` a map with Lipschitz constant `k` at a fixed point `0` stays in the ball of
radius `ρ`.
-/

@[expose] public section

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- `k (ρ / (k + 1)) < ρ` for `k ≥ 0` and `ρ > 0`. -/
theorem mul_div_add_one_lt_self {k ρ : α} (hk : 0 ≤ k) (hρ : 0 < ρ) :
    k * (ρ / (k + 1)) < ρ := by
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith
