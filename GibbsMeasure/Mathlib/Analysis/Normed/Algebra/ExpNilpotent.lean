/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Agreement of algebraic and analytic exponentials

For a nilpotent element, the exponential series is the finite algebraic exponential.
-/

@[expose] public section

/-- The finite exponential of a nilpotent element agrees with its analytic exponential. -/
theorem IsNilpotent.exp_eq_normedSpace_exp {A : Type*} [NormedRing A] [Algebra ℚ A]
    {x : A} (hx : IsNilpotent x) : IsNilpotent.exp x = NormedSpace.exp x := by
  obtain ⟨n, hn⟩ := hx
  rw [IsNilpotent.exp_eq_sum hn, NormedSpace.exp_eq_tsum_rat]
  exact (tsum_eq_sum fun k hk ↦ by
    rw [pow_eq_zero_of_le (by simpa using hk) hn, smul_zero]).symm
