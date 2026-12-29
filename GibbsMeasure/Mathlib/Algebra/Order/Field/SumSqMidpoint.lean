/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Strict convexity of a sum of squares at the midpoint

`Fintype.eq_of_sum_sq_le_sum_sq_midpoint`: if two families have the same sum of squares and the
sum of squares of their midpoint is at least that value, they are equal. This is the form in which
uniqueness of minimisers of a quadratic energy on a convex constraint set is used: two minimisers
of equal energy whose midpoint is admissible coincide.
-/

@[expose] public section

open Finset

namespace Fintype

variable {P R : Type*} [Fintype P] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Equal energies and a minimal value at the midpoint force equal fields**: if
`∑ a² = ∑ b²` and `∑ b² ≤ ∑ ((a + b)/2)²`, then `a = b`. -/
theorem eq_of_sum_sq_le_sum_sq_midpoint {a b : P → R} (hab : ∑ p, a p ^ 2 = ∑ p, b p ^ 2)
    (hmid : ∑ p, b p ^ 2 ≤ ∑ p, ((a p + b p) / 2) ^ 2) : a = b := by
  have e : ∑ p, ((a p + b p) / 2) ^ 2 =
      (∑ p, a p ^ 2 + ∑ p, b p ^ 2) / 2 - (∑ p, (a p - b p) ^ 2) / 4 := by
    rw [← sum_add_distrib, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    ring
  have h0 : ∑ p, (a p - b p) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
  funext p
  have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg (a p - b p)).1 h0 p (mem_univ p)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end Fintype
