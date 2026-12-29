/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The diagonal of upper-triangular products and powers

For upper-triangular matrices the diagonal is multiplicative: `(A * B).diag = A.diag * B.diag`
and `(A ^ k).diag = A.diag ^ k`. With `Matrix.BlockTriangular.pow` and `det_of_isUpperTriangular`
this is the input to `Matrix.det_exp_of_isUpperTriangular`.

## Main results

* `Matrix.diag_mul_of_isUpperTriangular`
* `Matrix.diag_pow_of_isUpperTriangular`

## Provenance

Ported from physlib `Physlib/Mathematics/DataStructures/Matrix/LieTrace.lean`, where these are
`Matrix.diag_mul_of_blockTriangular_id` and `Matrix.diag_pow_of_blockTriangular_id` over `RCLike`.
Here they hold over any (non-unital non-associative) semiring and are named after the pin's
`Matrix.det_of_isUpperTriangular`. physlib's `Matrix.blockTriangular.pow` is the pin's
`Matrix.BlockTriangular.pow` and is not repeated.
-/

public section

namespace Matrix

variable {m R : Type*} [Fintype m] [LinearOrder m]

/-- For upper-triangular matrices, the diagonal of a product is the product of the diagonals. -/
theorem diag_mul_of_isUpperTriangular [NonUnitalNonAssocSemiring R] {A B : Matrix m m R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A * B).diag = A.diag * B.diag := by
  ext i
  simp only [diag_apply, Matrix.mul_apply, Pi.mul_apply]
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
  rcases lt_or_gt_of_ne hji with h | h
  · rw [hA h, zero_mul]
  · rw [hB h, mul_zero]

/-- For an upper-triangular matrix, the diagonal of a power is the power of the diagonal. -/
theorem diag_pow_of_isUpperTriangular [DecidableEq m] [Semiring R] {A : Matrix m m R}
    (hA : A.IsUpperTriangular) (k : ℕ) : (A ^ k).diag = A.diag ^ k := by
  induction k with
  | zero => ext; simp
  | succ k ih => rw [pow_succ, pow_succ, diag_mul_of_isUpperTriangular (hA.pow k) hA, ih]

end Matrix
