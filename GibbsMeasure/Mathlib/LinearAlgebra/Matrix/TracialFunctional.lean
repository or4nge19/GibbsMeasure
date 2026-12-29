/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tracial linear functionals on square matrices

A linear functional `f` on `Matrix n n R` with `f (a * b) = f (b * a)` is the trace times its
value at a diagonal matrix unit (`Matrix.apply_eq_trace_mul_of_mul_comm`).
-/

@[expose] public section

namespace Matrix

/-- A tracial linear functional on square matrices is the trace times its value at any diagonal
matrix unit `single i i 1`. -/
theorem apply_eq_trace_mul_of_mul_comm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (f : Matrix n n R →ₗ[R] R) (hf : ∀ a b, f (a * b) = f (b * a)) (i : n)
    (a : Matrix n n R) : f a = trace a * f (single i i 1) := by
  have hs (j k : n) : f (single j k 1) = if j = k then f (single i i 1) else 0 := by
    split_ifs with h
    · subst h
      have e1 : single j j (1 : R) = single j i 1 * single i j 1 := by
        rw [single_mul_single_same, mul_one]
      have e2 : single i i (1 : R) = single i j 1 * single j i 1 := by
        rw [single_mul_single_same, mul_one]
      rw [e1, hf, ← e2]
    · have e1 : single j k (1 : R) = single j j 1 * single j k 1 := by
        rw [single_mul_single_same, one_mul]
      rw [e1, hf, single_mul_single_of_ne (h := Ne.symm h), map_zero]
  have hsm (j k : n) : f (single j k (a j k)) = a j k * f (single j k 1) := by
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have hrow (j : n) : f (∑ k, single j k (a j k)) = a j j * f (single i i 1) := by
    rw [map_sum, Finset.sum_eq_single j (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · simp only [hsm, hs j j, ↓reduceIte]
    · simp only [hsm, hs j k, Ne.symm hk, ↓reduceIte, mul_zero]
  conv_lhs => rw [matrix_eq_sum_single a]
  rw [map_sum]
  simp only [hrow, trace, diag_apply, Finset.sum_mul]

end Matrix

/-- info:
'Matrix.apply_eq_trace_mul_of_mul_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.apply_eq_trace_mul_of_mul_comm
