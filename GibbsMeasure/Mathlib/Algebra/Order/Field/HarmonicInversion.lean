/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Inverting a harmonic lower bound

For positive `b, μ, s`, the harmonic combinations `(b⁻¹ + s⁻¹)⁻¹` and `(b⁻¹ + μ⁻¹)⁻¹` compare
`s` with `μ`: if `(b⁻¹ + s⁻¹)⁻¹ ≤ (b⁻¹ + μ⁻¹)⁻¹ (1 + t)` with `0 ≤ t`, `3 t ≤ 1/2` and `μ ≤ 2 b`,
then `s ≤ μ (1 + 6 t)`.

* `le_mul_one_add_six_mul_of_inv_add_inv_inv_le`.
-/

@[expose] public section

/-- **Inverting a harmonic lower bound**: for `b, μ, s > 0`, `0 ≤ t`, `3 t ≤ 1/2` and `μ ≤ 2 b`,
`(b⁻¹ + s⁻¹)⁻¹ ≤ (b⁻¹ + μ⁻¹)⁻¹ (1 + t)` gives `s ≤ μ (1 + 6 t)`. -/
theorem le_mul_one_add_six_mul_of_inv_add_inv_inv_le {b μ s t : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hs : 0 < s) (ht : 0 ≤ t) (ht3 : 3 * t ≤ 1 / 2) (hμb : μ ≤ 2 * b)
    (h : (b⁻¹ + s⁻¹)⁻¹ ≤ (b⁻¹ + μ⁻¹)⁻¹ * (1 + t)) : s ≤ μ * (1 + 6 * t) := by
  have e1 : (b⁻¹ + s⁻¹)⁻¹ = b * s / (b + s) := by
    rw [inv_add_inv hb.ne' hs.ne', inv_div]
  have e2 : (b⁻¹ + μ⁻¹)⁻¹ = b * μ / (b + μ) := by
    rw [inv_add_inv hb.ne' hμ.ne', inv_div]
  rw [e1, e2, div_le_iff₀ (by positivity : 0 < b + s), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < b + μ)] at h
  have h2 : s * (b - μ * t) ≤ μ * b * (1 + t) := by nlinarith [h, hb]
  have hμt : μ * t ≤ 2 * b * t := mul_le_mul_of_nonneg_right hμb ht
  have hbt6 : b * (3 * t) ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left ht3 hb.le
  have hbt : 0 < b - μ * t := by nlinarith
  have h5 : 0 ≤ 5 * b - μ - 6 * μ * t := by nlinarith
  have hkey : μ * b * (1 + t) ≤ μ * (1 + 6 * t) * (b - μ * t) := by
    nlinarith [mul_nonneg (mul_nonneg hμ.le ht) h5]
  nlinarith [h2, hkey, hbt]

/-! ### Axiom guards -/

/-- info:
'le_mul_one_add_six_mul_of_inv_add_inv_inv_le' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_mul_one_add_six_mul_of_inv_add_inv_inv_le
