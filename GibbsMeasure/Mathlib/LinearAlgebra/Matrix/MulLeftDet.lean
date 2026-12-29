/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The determinant of left and right multiplication on square matrices

On the `n × n` matrices over a commutative ring, right multiplication by `S` acts on every row by
`Sᵀ`, so `det (X ↦ X S) = (det S)^n` (`Matrix.det_mulRight_linearMap`); left multiplication is
its conjugate by the transpose, `det (X ↦ T X) = (det T)^n` (`Matrix.det_mulLeft_linearMap`).
Hence the conjugation `X ↦ T X T⁻¹` by an invertible matrix has determinant one
(`Matrix.det_mulLeft_comp_mulRight_inv`).

## Searches

Mathlib `d13f23b7`: `LinearMap.det_mulLeft` / `LinearMap.det_mulRight` (multiplication on a
commutative ring itself), `LinearMap.det_pi`, `LinearMap.det_conj`, `Matrix.det_toLin'`; no
determinant of multiplication on the matrix algebra.
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Right multiplication acts on the rows**: `det (X ↦ X S) = (det S)^n`. -/
theorem det_mulRight_linearMap (S : Matrix n n R) :
    LinearMap.det (LinearMap.mulRight R S : Matrix n n R →ₗ[R] Matrix n n R) =
      S.det ^ Fintype.card n := by
  have h : (LinearMap.mulRight R S : Matrix n n R →ₗ[R] Matrix n n R) =
      ((ofLinearEquiv R : (n → n → R) ≃ₗ[R] Matrix n n R) : (n → n → R) →ₗ[R] Matrix n n R) ∘ₗ
        LinearMap.pi (fun i : n ↦ (toLin' Sᵀ) ∘ₗ LinearMap.proj i) ∘ₗ
          (((ofLinearEquiv R : (n → n → R) ≃ₗ[R] Matrix n n R).symm :
            Matrix n n R →ₗ[R] (n → n → R))) := by
    refine LinearMap.ext fun X ↦ ?_
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [h, LinearMap.det_conj, LinearMap.det_pi]
  simp [LinearMap.det_toLin', det_transpose, Finset.prod_const, Finset.card_univ]

/-- **Left multiplication**: `det (X ↦ T X) = (det T)^n`, the conjugate of right multiplication by
`Tᵀ` under the transpose. -/
theorem det_mulLeft_linearMap (T : Matrix n n R) :
    LinearMap.det (LinearMap.mulLeft R T : Matrix n n R →ₗ[R] Matrix n n R) =
      T.det ^ Fintype.card n := by
  have h : (LinearMap.mulLeft R T : Matrix n n R →ₗ[R] Matrix n n R) =
      ((transposeLinearEquiv n n R R : Matrix n n R ≃ₗ[R] Matrix n n R) :
          Matrix n n R →ₗ[R] Matrix n n R) ∘ₗ
        LinearMap.mulRight R Tᵀ ∘ₗ
          (((transposeLinearEquiv n n R R : Matrix n n R ≃ₗ[R] Matrix n n R).symm :
            Matrix n n R →ₗ[R] Matrix n n R)) := by
    refine LinearMap.ext fun X ↦ ?_
    simp [transpose_mul]
  rw [h, LinearMap.det_conj, det_mulRight_linearMap, det_transpose]

/-- **The conjugation by an invertible matrix has determinant one** on the matrix algebra:
`det (X ↦ T X T⁻¹) = 1`. -/
theorem det_mulLeft_comp_mulRight_inv (T : (Matrix n n R)ˣ) :
    LinearMap.det ((LinearMap.mulLeft R (T : Matrix n n R)).comp
      (LinearMap.mulRight R ((T⁻¹ : (Matrix n n R)ˣ) : Matrix n n R))) = 1 := by
  rw [LinearMap.det_comp, det_mulLeft_linearMap, det_mulRight_linearMap, ← mul_pow,
    ← det_mul, Units.mul_inv, det_one, one_pow]

end Matrix
