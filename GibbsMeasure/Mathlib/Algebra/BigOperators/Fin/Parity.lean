/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity

/-!
# Products with alternating factors

A product over an even number of consecutive indices contains equally many factors
of each parity, regardless of its starting index.
-/

@[expose] public section

namespace Fin

/-- Alternating factors pair over an even number of consecutive indices. -/
@[to_additive /-- Alternating summands pair over an even number of consecutive indices. -/]
theorem prod_ite_even_add {M : Type*} [CommMonoid M] (a b : M) (k N : ℕ) :
    ∏ i : Fin (2 * N), (if Even (k + (i : ℕ)) then a else b) = (a * b) ^ N := by
  have htwo : (∏ i : Fin 2, if Even (k + (i : ℕ)) then a else b) = a * b := by
    rw [Fin.prod_univ_two]
    have hpar : Even (k + 1) ↔ ¬Even k := by simp only [Nat.even_iff]; omega
    by_cases hk : Even k <;> simp [hk, hpar, mul_comm]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Fin.prod_univ_add]
    change (∏ i : Fin (2 * N), if Even (k + (i : ℕ)) then a else b) *
      (∏ i : Fin 2, if Even (k + (2 * N + (i : ℕ))) then a else b) = _
    have hpar (j : ℕ) : Even (k + (2 * N + j)) ↔ Even (k + j) := by
      simp only [Nat.even_iff]
      omega
    simp_rw [hpar]
    rw [ih, htwo, pow_succ]

end Fin
