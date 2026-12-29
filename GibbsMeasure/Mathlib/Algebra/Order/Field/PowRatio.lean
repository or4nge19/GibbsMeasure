/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Powers of comparable positive quantities

If two positive elements `s`, `t` of an ordered field are comparable up to a factor `E`
(`s ≤ E t` and `t ≤ E s`), then `s^m / s^n ≤ E^(m + n) t^m / t^n` for all natural exponents: the
ratio `s / t` lies in `[E⁻¹, E]` and the power `m - n` of either sign costs at most
`E^(m + n)`. (The scale ratios of a multiscale geometry are of this form, with
`E = L e^{θ D}`.)
-/

@[expose] public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Powers of comparable positive quantities**: if `0 < s`, `0 < t`, `s ≤ E t` and `t ≤ E s`,
then `s^m (s^n)⁻¹ ≤ E^(m + n) (t^m (t^n)⁻¹)`. -/
theorem pow_mul_inv_pow_le_of_le_mul_of_le_mul {s t E : K} (hs : 0 < s) (ht : 0 < t)
    (h₁ : s ≤ E * t) (h₂ : t ≤ E * s) (m n : ℕ) :
    s ^ m * (s ^ n)⁻¹ ≤ E ^ (m + n) * (t ^ m * (t ^ n)⁻¹) := by
  have hE : 0 < E := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) ht.le
    linarith
  have h1 : s ^ m ≤ E ^ m * t ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hs.le h₁ m
  have h2 : (s ^ n)⁻¹ ≤ E ^ n * (t ^ n)⁻¹ := by
    have h : t / E ≤ s := by
      rw [div_le_iff₀ hE, mul_comm]
      exact h₂
    calc (s ^ n)⁻¹ ≤ ((t / E) ^ n)⁻¹ :=
          inv_anti₀ (pow_pos (div_pos ht hE) n) (pow_le_pow_left₀ (div_pos ht hE).le h n)
      _ = E ^ n * (t ^ n)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]
  calc s ^ m * (s ^ n)⁻¹ ≤ (E ^ m * t ^ m) * (E ^ n * (t ^ n)⁻¹) :=
        mul_le_mul h1 h2 (inv_nonneg.2 (pow_nonneg hs.le n))
          (mul_nonneg (pow_nonneg hE.le m) (pow_nonneg ht.le m))
    _ = E ^ (m + n) * (t ^ m * (t ^ n)⁻¹) := by rw [pow_add]; ring
