/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Finite products of nilpotent exponentials

The exponential of a sum of nilpotent elements in a commutative ring is the product of their
exponentials. For square-zero summands, this is the finite subset expansion.
-/

@[expose] public section

namespace IsNilpotent

variable {A : Type*} [Ring A] [Module ℚ A]

/-- The exponential series of a square-zero element has only two terms. -/
theorem exp_eq_one_add_of_sq_eq_zero {a : A} (ha : a ^ 2 = 0) :
    exp a = 1 + a := by
  rw [exp_eq_sum ha]
  simp [Finset.sum_range_succ]

variable {B I : Type*} [CommRing B] [Module ℚ B]

/-- Finite sums of nilpotent elements exponentiate to products. -/
theorem exp_sum (s : Finset I) (f : I → B) (hf : ∀ i ∈ s, IsNilpotent (f i)) :
    exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      exp_add_of_commute (Commute.all _ _) (hf a (by simp))
        (isNilpotent_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- The exponential of a sum of square-zero elements is a sum over all subsets. -/
theorem exp_sum_eq_sum_powerset (s : Finset I) (f : I → B)
    (hf : ∀ i ∈ s, f i ^ 2 = 0) :
    exp (∑ i ∈ s, f i) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i := by
  rw [exp_sum s f (fun i hi ↦ ⟨2, hf i hi⟩)]
  simp_rw [← Finset.prod_one_add]
  exact Finset.prod_congr rfl fun i hi ↦ exp_eq_one_add_of_sq_eq_zero (hf i hi)

end IsNilpotent
