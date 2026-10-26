/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix inverses under intertwining and scalar multiplication

An intertwining map with a left inverse transports a left inverse to the smaller matrix.
For an isometric intertwiner, take its conjugate transpose as the left inverse.
Scalar homogeneity also holds for singular matrices, whose nonsingular inverse is zero.
-/

@[expose] public section

namespace Matrix

/-- If `L V = 1`, `V S = A V` and `B A = 1`, then `S` is invertible with inverse `L B V`.
No orthogonality or inner product is needed. -/
theorem isUnit_and_inv_eq_of_mul_eq_one {R r c : Type*} [CommRing R]
    [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    {L : Matrix c r R} {V : Matrix r c R} (hV : L * V = 1)
    {S : Matrix c c R} {A B : Matrix r r R} (hS : V * S = A * V) (hB : B * A = 1) :
    IsUnit S ∧ S⁻¹ = L * B * V := by
  have hleft : L * B * V * S = 1 := by
    rw [Matrix.mul_assoc, hS, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB,
      Matrix.one_mul, hV]
  exact ⟨(isUnit_iff_isUnit_det S).2 (isUnit_det_of_left_inverse hleft),
    inv_eq_left_inv hleft⟩

/-- Multiplication by a unit commutes with the nonsingular inverse, also for singular matrices. -/
theorem inv_units_smul {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (u : Rˣ) (A : Matrix n n R) : (u • A)⁻¹ = u⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact A.inv_smul' u hA
  · rw [nonsing_inv_apply_not_isUnit A hA, smul_zero]
    apply nonsing_inv_apply_not_isUnit
    rw [Units.smul_def, det_smul]
    intro h
    exact hA (isUnit_of_mul_isUnit_right h)

/-- Over a field the nonsingular inverse is homogeneous of degree minus one, including at zero. -/
theorem nonsing_inv_smul {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (c : K) (A : Matrix n n K) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · simpa only [Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val] using
      inv_units_smul (Units.mk0 c hc) A

end Matrix
