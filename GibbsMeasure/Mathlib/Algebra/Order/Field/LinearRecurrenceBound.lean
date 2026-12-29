/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# A bound for the linear recursion `a_{e+1} = L a_e + b_e`

In a linearly ordered field, for `L > 1` and inputs growing at most like `B L^{2e}`, the solution
of `a_{e+1} = L a_e + b_e` grows at most like `L^e |a_0| + B L^{2e} / (L (L - 1))`
(`abs_le_pow_mul_add_of_eq_mul_add`): the inputs dominate the homogeneous part `L^e a_0`, and
`L / (L (L - 1)) + 1 = L² / (L (L - 1))` closes the induction. `B ≥ 0` is not a hypothesis: it
follows from the bound on `b 0`.
-/

@[expose] public section

/-- **A bound for the linear recursion `a_{e+1} = L a_e + b_e`** in a linearly ordered field: for
`L > 1` and `|b_e| ≤ B L^{2e}`, `|a_e| ≤ L^e |a_0| + B L^{2e} / (L (L - 1))`. -/
theorem abs_le_pow_mul_add_of_eq_mul_add {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L B : K} (hL : 1 < L) {a b : ℕ → K}
    (ha : ∀ e, a (e + 1) = L * a e + b e) (hb : ∀ e, |b e| ≤ B * L ^ (2 * e)) (e : ℕ) :
    |a e| ≤ L ^ e * |a 0| + B * L ^ (2 * e) / (L * (L - 1)) := by
  have hB : 0 ≤ B := by
    have h := (abs_nonneg (b 0)).trans (hb 0)
    rwa [mul_zero, pow_zero, mul_one] at h
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  induction e with
  | zero =>
    simp only [pow_zero, one_mul, mul_zero, mul_one]
    exact le_add_of_nonneg_right (div_nonneg hB (mul_pos hL0 hL1).le)
  | succ e ih =>
    rw [ha e]
    have hne : L * (L - 1) ≠ 0 := (mul_pos hL0 hL1).ne'
    calc |L * a e + b e| ≤ L * |a e| + B * L ^ (2 * e) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (hb e))
          rw [abs_mul, abs_of_pos hL0]
      _ ≤ L * (L ^ e * |a 0| + B * L ^ (2 * e) / (L * (L - 1))) + B * L ^ (2 * e) := by
          gcongr
      _ = L ^ (e + 1) * |a 0| + B * L ^ (2 * (e + 1)) / (L * (L - 1)) := by
          field_simp
          ring

/-! ### Axiom guards -/

/-- info:
'abs_le_pow_mul_add_of_eq_mul_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_le_pow_mul_add_of_eq_mul_add
