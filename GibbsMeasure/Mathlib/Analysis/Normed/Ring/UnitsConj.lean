/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# The distance of a conjugate from `1` in a normed ring

* `Units.norm_mul_mul_inv_sub_one_le`: `‖u a u⁻¹ - 1‖ ≤ ‖u‖ ‖u⁻¹‖ ‖a - 1‖` for a unit `u`.

Intended home: `Mathlib/Analysis/Normed/Ring/Units.lean`.
-/

@[expose] public section

variable {R : Type*} [NormedRing R]

/-- **The distance of a conjugate from `1`**: `‖u a u⁻¹ - 1‖ ≤ ‖u‖ ‖u⁻¹‖ ‖a - 1‖`. -/
theorem Units.norm_mul_mul_inv_sub_one_le (u : Rˣ) (a : R) :
    ‖(u : R) * a * ((u⁻¹ : Rˣ) : R) - 1‖ ≤ ‖(u : R)‖ * ‖((u⁻¹ : Rˣ) : R)‖ * ‖a - 1‖ := by
  have h : (u : R) * a * ((u⁻¹ : Rˣ) : R) - 1 = (u : R) * (a - 1) * ((u⁻¹ : Rˣ) : R) := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [h]
  calc ‖(u : R) * (a - 1) * ((u⁻¹ : Rˣ) : R)‖
      ≤ ‖(u : R) * (a - 1)‖ * ‖((u⁻¹ : Rˣ) : R)‖ := norm_mul_le _ _
    _ ≤ ‖(u : R)‖ * ‖a - 1‖ * ‖((u⁻¹ : Rˣ) : R)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖(u : R)‖ * ‖((u⁻¹ : Rˣ) : R)‖ * ‖a - 1‖ := by ring
