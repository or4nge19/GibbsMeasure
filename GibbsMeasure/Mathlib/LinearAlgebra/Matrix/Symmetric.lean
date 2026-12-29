/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Ring.CharZero

/-!
# A symmetric matrix with vanishing quadratic form is zero

* `Matrix.IsSymm.eq_zero_of_forall_dotProduct_mulVec_self_eq_zero`: over a commutative ring
  without zero divisors and of characteristic zero, a symmetric matrix `M` with `v ⬝ᵥ M v = 0` for
  every vector `v` is `0` (polarisation at `e_i + e_j`).
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Fintype n] [CommRing R] [NoZeroDivisors R] [CharZero R]

/-- **A symmetric matrix with vanishing quadratic form is zero** (polarisation): over a
commutative ring without zero divisors and of characteristic zero. -/
theorem IsSymm.eq_zero_of_forall_dotProduct_mulVec_self_eq_zero {M : Matrix n n R}
    (hM : M.IsSymm) (h : ∀ v : n → R, v ⬝ᵥ (M *ᵥ v) = 0) : M = 0 := by
  classical
  have he (a c : n) : Pi.single a (1 : R) ⬝ᵥ (M *ᵥ Pi.single c 1) = M a c := by
    rw [single_one_dotProduct, mulVec_single_one]
    rfl
  ext i j
  have hii := h (Pi.single i 1)
  have hjj := h (Pi.single j 1)
  have hij := h (Pi.single i 1 + Pi.single j 1)
  rw [he] at hii
  rw [he] at hjj
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, he, he, he, he, hii, hjj,
    hM.apply i j, zero_add, add_zero] at hij
  rw [Matrix.zero_apply]
  exact add_self_eq_zero.1 hij

end Matrix
