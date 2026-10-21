/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Distances between unitaries in a C⋆-ring

Multiplication by a unitary is an isometry of a C⋆-ring (`CStarRing.norm_coe_unitary_mul`,
`CStarRing.norm_mul_coe_unitary`). Hence the distance between unitaries is unchanged by
multiplying both on the left and on the right by unitaries
(`CStarRing.norm_coe_unitary_mul_mul_sub`). It is the distance of `a b⁻¹` to `1`
(`CStarRing.norm_coe_unitary_sub`), and the distance of a unitary to `1` is that of its inverse
(`CStarRing.norm_coe_unitary_inv_sub_one`) and of its conjugates
(`CStarRing.norm_coe_unitary_inv_mul_mul_sub_one`); inversion is an isometry of the unitaries
(`CStarRing.norm_coe_unitary_inv_sub_inv`), and `‖u⁻¹ v - 1‖ = ‖v - u‖`
(`CStarRing.norm_coe_unitary_inv_mul_sub_one`). The distance of a product of three unitaries to
`1` is at most the sum of the distances of the factors
(`CStarRing.norm_coe_unitary_mul_mul_sub_one_le`).
-/

@[expose] public section

namespace CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

theorem norm_coe_unitary_mul_mul_sub (u v a b : unitary E) :
    ‖((u * a * v : unitary E) : E) - ((u * b * v : unitary E) : E)‖ = ‖(a : E) - b‖ := by
  have h : ((u * a * v : unitary E) : E) - ((u * b * v : unitary E) : E) =
      (u : E) * ((a : E) - b) * v := by
    simp [mul_sub, sub_mul]
  rw [h, mul_assoc, norm_coe_unitary_mul, norm_mul_coe_unitary]

theorem norm_coe_unitary_sub (a b : unitary E) :
    ‖(a : E) - b‖ = ‖((a * b⁻¹ : unitary E) : E) - 1‖ := by
  have h := norm_coe_unitary_mul_mul_sub 1 b⁻¹ a b
  rw [one_mul, one_mul, mul_inv_cancel] at h
  rw [← h]
  rfl

theorem norm_coe_unitary_inv_sub_one (a : unitary E) :
    ‖((a⁻¹ : unitary E) : E) - 1‖ = ‖(a : E) - 1‖ := by
  have h := norm_coe_unitary_mul_mul_sub a⁻¹ 1 1 a
  rw [mul_one, mul_one, mul_one, inv_mul_cancel, OneMemClass.coe_one] at h
  rw [h, norm_sub_rev]

theorem norm_coe_unitary_inv_mul_mul_sub_one (g a : unitary E) :
    ‖((g⁻¹ * a * g : unitary E) : E) - 1‖ = ‖(a : E) - 1‖ := by
  have h := norm_coe_unitary_mul_mul_sub g⁻¹ g a 1
  rwa [mul_one, inv_mul_cancel, OneMemClass.coe_one] at h

theorem norm_coe_unitary_inv_sub_inv (a b : unitary E) :
    ‖((a⁻¹ : unitary E) : E) - ((b⁻¹ : unitary E) : E)‖ = ‖(a : E) - b‖ := by
  have h := norm_coe_unitary_mul_mul_sub a⁻¹ b⁻¹ b a
  rw [mul_inv_cancel_right, inv_mul_cancel, one_mul] at h
  rw [h, norm_sub_rev]

/-- `‖u⁻¹ v - 1‖ = ‖v - u‖` for unitaries. -/
theorem norm_coe_unitary_inv_mul_sub_one (u v : unitary E) :
    ‖((u⁻¹ * v : unitary E) : E) - 1‖ = ‖(v : E) - u‖ := by
  have h := norm_coe_unitary_mul_mul_sub u⁻¹ 1 v u
  rw [mul_one, mul_one, inv_mul_cancel, OneMemClass.coe_one] at h
  exact h

/-- The distance of a product of three unitaries to `1` is at most the sum of the distances of the
factors: `u v w - 1 = (u - 1) (v w) + (v - 1) w + (w - 1)`. -/
theorem norm_coe_unitary_mul_mul_sub_one_le (u v w : unitary E) :
    ‖((u * v * w : unitary E) : E) - 1‖ ≤ ‖(u : E) - 1‖ + ‖(v : E) - 1‖ + ‖(w : E) - 1‖ := by
  have h : ((u * v * w : unitary E) : E) - 1 =
      ((u : E) - 1) * ((v * w : unitary E) : E) + ((v : E) - 1) * w + ((w : E) - 1) := by
    simp only [Submonoid.coe_mul]
    noncomm_ring
  rw [h]
  refine (norm_add₃_le).trans_eq ?_
  rw [norm_mul_coe_unitary, norm_mul_coe_unitary]

/-- `‖x y - x' y'‖ ≤ ‖x - x'‖ + ‖y - y'‖` for unitaries. -/
theorem norm_coe_unitary_mul_sub_mul_le (x x' y y' : unitary E) :
    ‖((x * y : unitary E) : E) - ((x' * y' : unitary E) : E)‖ ≤
      ‖(x : E) - x'‖ + ‖(y : E) - y'‖ := by
  have h : ((x * y : unitary E) : E) - ((x' * y' : unitary E) : E) =
      ((x : E) - x') * (y : E) + (x' : E) * ((y : E) - y') := by
    simp only [Submonoid.coe_mul]
    noncomm_ring
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul_coe_unitary, norm_coe_unitary_mul]

end CStarRing
