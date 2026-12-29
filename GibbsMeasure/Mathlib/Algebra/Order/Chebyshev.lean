/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Weighted square estimates for a finite arithmetic mean -/

@[expose] public section

namespace Finset

/-- Splitting a field into its constant part and remainder bounds a weighted square by the
mean weight times the total square and the maximum weight times the variance. -/
theorem sum_mul_sq_le_mean_add_variance {ι R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (S : Finset ι) (f τ : ι → R) {T : R}
    (hτ : ∀ x ∈ S, 0 ≤ τ x) (hT : ∀ x ∈ S, τ x ≤ T) :
    let m := (∑ x ∈ S, f x) / S.card
    ∑ x ∈ S, τ x * (f x) ^ 2 ≤
      2 * ((∑ x ∈ S, τ x) / S.card) * (∑ x ∈ S, f x ^ 2) +
        2 * T * ∑ x ∈ S, (f x - m) ^ 2 := by
  intro m
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hc : (0 : R) < S.card := Nat.cast_pos.2 hS.card_pos
  have hm : m ^ 2 ≤ (∑ x ∈ S, f x ^ 2) / S.card := by
    apply (le_div_iff₀ hc).2
    dsimp only [m]
    rw [div_pow]
    calc
      (∑ x ∈ S, f x) ^ 2 / (S.card : R) ^ 2 * S.card ≤
          ((S.card : R) * ∑ x ∈ S, f x ^ 2) / (S.card : R) ^ 2 * S.card :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (sq_sum_le_card_mul_sum_sq (s := S) (f := f)) (sq_nonneg _)) hc.le
      _ = _ := by field_simp
  calc
    _ ≤ ∑ x ∈ S, ((2 * τ x) * m ^ 2 + 2 * T * (f x - m) ^ 2) := by
      apply sum_le_sum
      intro x hx
      have h1 : (f x) ^ 2 ≤ 2 * m ^ 2 + 2 * (f x - m) ^ 2 := by
        nlinarith only [sq_nonneg (f x - 2 * m)]
      have h2 := mul_le_mul_of_nonneg_left h1 (hτ x hx)
      have h3 := mul_le_mul_of_nonneg_right (hT x hx) (sq_nonneg (f x - m))
      linarith only [h2, h3]
    _ = 2 * (∑ x ∈ S, τ x) * m ^ 2 + 2 * T * ∑ x ∈ S, (f x - m) ^ 2 := by
      simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
    _ ≤ _ := by
      apply add_le_add_left
      have hsum := mul_le_mul_of_nonneg_left hm
        (mul_nonneg (by norm_num : (0 : R) ≤ 2) (sum_nonneg hτ))
      convert hsum using 1
      ring

/-- Concentrating both the weight and the field at one of three points makes the
mean-weight term strictly smaller than the weighted square. -/
example :
    let f : Fin 3 → ℚ := fun i ↦ if i = 0 then 1 else 0
    2 * ((∑ i, f i) / 3) * (∑ i, f i ^ 2) < ∑ i, f i * f i ^ 2 := by
  norm_num [Fin.sum_univ_succ]

end Finset

/-- info: 'Finset.sum_mul_sq_le_mean_add_variance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Finset.sum_mul_sq_le_mean_add_variance
