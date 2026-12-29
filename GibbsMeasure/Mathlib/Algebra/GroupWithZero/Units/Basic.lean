/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# `Ring.inverse` of a conjugate

In a monoid with zero, `(u x v)⁻¹ʳ = v⁻¹ x⁻¹ʳ u⁻¹` for units `u`, `v`
(`Ring.inverse_units_mul_mul`), whether or not `x` is a unit; in particular `Ring.inverse`
commutes with conjugation by a unit (`Ring.inverse_units_conj`).
-/

@[expose] public section

variable {M₀ : Type*} [MonoidWithZero M₀]

/-- **`Ring.inverse` of a product with units on both sides**: `(u x v)⁻¹ʳ = v⁻¹ x⁻¹ʳ u⁻¹`. -/
theorem Ring.inverse_units_mul_mul (u v : M₀ˣ) (x : M₀) :
    Ring.inverse ((u : M₀) * x * v) = ↑v⁻¹ * Ring.inverse x * ↑u⁻¹ := by
  rw [Ring.inverse_mul (Or.inr (Units.isUnit _)), Ring.inverse_mul (Or.inl (Units.isUnit _)),
    Ring.inverse_unit, Ring.inverse_unit, mul_assoc]

/-- **`Ring.inverse` commutes with conjugation by a unit**: `(u x u⁻¹)⁻¹ʳ = u x⁻¹ʳ u⁻¹`. -/
theorem Ring.inverse_units_conj (u : M₀ˣ) (x : M₀) :
    Ring.inverse ((u : M₀) * x * ↑u⁻¹) = u * Ring.inverse x * ↑u⁻¹ := by
  rw [Ring.inverse_mul (Or.inr (Units.isUnit _)), Ring.inverse_mul (Or.inl (Units.isUnit _)),
    Ring.inverse_unit, Ring.inverse_unit, inv_inv, mul_assoc]
