/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Products of geometric sums

* `geom_sum_pow_mul_geom_sum`: `(∑_{t < b} (x ^ a) ^ t) (∑_{s < a} x ^ s) = ∑_{u < b a} x ^ u`, the
  geometric sum of `b a` terms split into `b` blocks of `a` terms.
-/

@[expose] public section

open Finset

/-- **A geometric sum split into blocks**:
`(∑_{t < b} (x ^ a) ^ t) (∑_{s < a} x ^ s) = ∑_{u < b a} x ^ u`. -/
theorem geom_sum_pow_mul_geom_sum {R : Type*} [CommSemiring R] (x : R) (a b : ℕ) :
    (∑ t ∈ range b, (x ^ a) ^ t) * ∑ s ∈ range a, x ^ s = ∑ u ∈ range (b * a), x ^ u := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, add_mul, ih, Nat.succ_mul, sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← pow_mul, ← pow_add, mul_comm a b]
