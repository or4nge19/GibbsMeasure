/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Products of submatrices through an injection, and columns of `M * diagonal d`

`Matrix.submatrix_mul_submatrix_of_injective`: the form of `Matrix.submatrix_mul` for an injective
middle map, when the second factor vanishes off its range.
-/

@[expose] public section

namespace Matrix

variable {l m n o p q R : Type*}

/-- **`M_{e₁, e} N_{e, e₂} = (M N)_{e₁, e₂}`** for an injective `e`, when `N` vanishes in the
columns `e₂` on the rows outside the range of `e`. -/
theorem submatrix_mul_submatrix_of_injective [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring R] (M : Matrix l m R) (N : Matrix m o R) (e₁ : p → l) {e : n → m}
    (he : Function.Injective e) (e₂ : q → o) (hN : ∀ i j, (∀ k, e k ≠ i) → N i (e₂ j) = 0) :
    M.submatrix e₁ e * N.submatrix e e₂ = (M * N).submatrix e₁ e₂ := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply]
  exact Fintype.sum_of_injective e he _ _
    (fun c hc ↦ mul_eq_zero_of_right _ (hN c j fun k hk ↦ hc ⟨k, hk⟩)) (fun _ ↦ rfl)

/-- A column of `M * diagonal d` is `d c` times the column of `M`. -/
theorem mul_diagonal_mulVec_single [Fintype p] [DecidableEq p] [CommSemiring R]
    (M : Matrix m p R) (d : p → R) (c : p) :
    (M * diagonal d) *ᵥ Pi.single c 1 = d c • (M *ᵥ Pi.single c 1) := by
  ext i
  simp [mul_diagonal, mul_comm]

/-- A column of `M * diagonal d` read by a linear map is `d c` times the column of `M`. -/
theorem map_mul_diagonal_mulVec_single [Fintype p] [DecidableEq p] [CommSemiring R] {E : Type*}
    [AddCommMonoid E] [Module R E] (F : (m → R) →ₗ[R] E) (M : Matrix m p R) (d : p → R) (c : p) :
    F ((M * diagonal d) *ᵥ Pi.single c 1) = d c • F (M *ᵥ Pi.single c 1) := by
  rw [mul_diagonal_mulVec_single, map_smul]

end Matrix

/-- info:
'Matrix.submatrix_mul_submatrix_of_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.submatrix_mul_submatrix_of_injective

/-- info:
'Matrix.mul_diagonal_mulVec_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.mul_diagonal_mulVec_single

/-- info:
'Matrix.map_mul_diagonal_mulVec_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.map_mul_diagonal_mulVec_single
