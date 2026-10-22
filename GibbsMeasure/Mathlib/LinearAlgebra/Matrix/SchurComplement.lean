/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Schur complement relative to a splitting

Let `J : Matrix ι κ R` and `J' : Matrix κ ι R` with `J' J = 1`, so that `P = J J'` is an
idempotent and `R^ι = ran P ⊕ ran Q`, `Q = 1 - P`, with `ran P ≅ R^κ` through `J`. For a matrix
`A` on `R^ι` this file owns the elimination of the `ran Q` block without choosing a basis of
`ran Q`:

* `splitHeavyInverse J J' A = Q (Q A Q + P)⁻¹ Q`, the inverse of the block `Q A Q` on `ran Q`
  when `Q A Q + P` is invertible: `Q A H = Q`, `H A Q = Q`, `H = Q H Q`
  (`one_sub_mul_mul_splitHeavyInverse`, `splitHeavyInverse_mul_mul_one_sub`,
  `mul_splitHeavyInverse`, `splitHeavyInverse_mul`);
* `splitSchur J J' A = J' A J - J' A H A J : Matrix κ κ R`, the Schur complement of the block
  `Q A Q`. With `u = (J - H A J) v`, `J' u = v` and `A u = J (B v)`
  (`mul_sub_splitHeavyInverse_mul`, `mul_mul_sub_splitHeavyInverse_mul`): `B` is the operator of
  `A` on the solutions of `Q A u = 0`, parametrized by `J' u`.

If also `B` is invertible, then `A` is, with `A⁻¹ = (J - H A J) B⁻¹ (J' - J' A H) + H`
(`mul_eq_one_of_splitSchur`); expanded with `L = J B⁻¹ J'`, `R = H A P`, `R' = P A H`:
`A⁻¹ - L = -L R' - R L + R L R' + H` (`inv_sub_eq_of_splitSchur`).

For the block decomposition `A = [[A_ll, A_lh], [A_hl, A_hh]]` in a basis adapted to the splitting
this is the usual Schur complement `A_ll - A_lh A_hh⁻¹ A_hl`.

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean` (Schur complements
of `fromBlocks` matrices over index sums only), `Matrix.invOf_fromBlocks_*`: no splitting by an
idempotent without a basis of its kernel.
-/

@[expose] public section

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]

/-- The **heavy inverse** `H = Q (Q A Q + P)⁻¹ Q` of `A` relative to the splitting of `J` and `J'`,
`P = J J'`, `Q = 1 - P`. -/
noncomputable def splitHeavyInverse (J : Matrix ι κ R) (J' : Matrix κ ι R) (A : Matrix ι ι R) :
    Matrix ι ι R :=
  (1 - J * J') * ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ * (1 - J * J')

/-- The **Schur complement** `B = J' A J - J' A H A J` of the block of `A` on `ran Q`. -/
noncomputable def splitSchur (J : Matrix ι κ R) (J' : Matrix κ ι R) (A : Matrix ι ι R) :
    Matrix κ κ R :=
  J' * A * J - J' * A * splitHeavyInverse J J' A * A * J

variable {J : Matrix ι κ R} {J' : Matrix κ ι R} (A : Matrix ι ι R)

section Split

variable (hJ : J' * J = 1)
include hJ

omit [DecidableEq ι] in
theorem mul_mul_self_eq_of_mul_eq_one : J * J' * (J * J') = J * J' := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc J', hJ, Matrix.one_mul]

theorem mul_one_sub_mul_eq_zero_of_mul_eq_one : J' * (1 - J * J') = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hJ, Matrix.one_mul, sub_self]

theorem one_sub_mul_mul_eq_zero_of_mul_eq_one : (1 - J * J') * J = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJ, Matrix.mul_one, sub_self]

theorem one_sub_mul_mul_one_sub_of_mul_eq_one : (1 - J * J') * (1 - J * J') = 1 - J * J' := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    mul_mul_self_eq_of_mul_eq_one hJ]
  abel

theorem mul_mul_one_sub_eq_zero_of_mul_eq_one : J * J' * (1 - J * J') = 0 := by
  rw [Matrix.mul_assoc, mul_one_sub_mul_eq_zero_of_mul_eq_one hJ, Matrix.mul_zero]

theorem one_sub_mul_mul_mul_eq_zero_of_mul_eq_one : (1 - J * J') * (J * J') = 0 := by
  rw [← Matrix.mul_assoc, one_sub_mul_mul_eq_zero_of_mul_eq_one hJ, Matrix.zero_mul]

theorem mul_splitHeavyInverse : J' * splitHeavyInverse J J' A = 0 := by
  rw [splitHeavyInverse, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_one_sub_mul_eq_zero_of_mul_eq_one hJ,
    Matrix.zero_mul, Matrix.zero_mul]

theorem splitHeavyInverse_mul : splitHeavyInverse J J' A * J = 0 := by
  rw [splitHeavyInverse, Matrix.mul_assoc, one_sub_mul_mul_eq_zero_of_mul_eq_one hJ,
    Matrix.mul_zero]

/-- `J' (J - H A J) = 1`: the vector `u = (J - H A J) v` has light part `v`. -/
theorem mul_sub_splitHeavyInverse_mul :
    J' * (J - splitHeavyInverse J J' A * A * J) = 1 := by
  rw [Matrix.mul_sub, hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_splitHeavyInverse A hJ,
    Matrix.zero_mul, Matrix.zero_mul, sub_zero]

variable {A} (hA : IsUnit ((1 - J * J') * A * (1 - J * J') + J * J').det)
include hA

/-- `P M = P` and `M P = P` for `M = (Q A Q + P)⁻¹`. -/
theorem mul_mul_inv_splitBlock_eq :
    J * J' * ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ = J * J' := by
  have h : J * J' * ((1 - J * J') * A * (1 - J * J') + J * J') = J * J' := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_mul_one_sub_eq_zero_of_mul_eq_one hJ,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, mul_mul_self_eq_of_mul_eq_one hJ]
  calc J * J' * ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ =
        J * J' * ((1 - J * J') * A * (1 - J * J') + J * J') *
          ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ := by rw [h]
    _ = J * J' := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.mul_one]

theorem inv_splitBlock_mul_mul_eq :
    ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ * (J * J') = J * J' := by
  have h : ((1 - J * J') * A * (1 - J * J') + J * J') * (J * J') = J * J' := by
    rw [Matrix.add_mul, Matrix.mul_assoc ((1 - J * J') * A),
      one_sub_mul_mul_mul_eq_zero_of_mul_eq_one hJ,
      Matrix.mul_zero, zero_add, mul_mul_self_eq_of_mul_eq_one hJ]
  calc ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ * (J * J') =
        ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ *
          (((1 - J * J') * A * (1 - J * J') + J * J') * (J * J')) := by rw [h]
    _ = J * J' := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul]

/-- **`H` inverts `Q A Q` on the left of `ran Q`**: `Q A H = Q`. -/
theorem one_sub_mul_mul_splitHeavyInverse :
    (1 - J * J') * A * splitHeavyInverse J J' A = 1 - J * J' := by
  have h1 : (1 - J * J') * A * (1 - J * J') * ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ =
      1 - J * J' := by
    set S := (1 - J * J') * A * (1 - J * J') + J * J' with hS
    have hP : (1 - J * J') * A * (1 - J * J') = S - J * J' := by rw [hS]; abel
    rw [hP, Matrix.sub_mul, mul_nonsing_inv _ hA, mul_mul_inv_splitBlock_eq hJ hA]
  rw [splitHeavyInverse, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
    one_sub_mul_mul_one_sub_of_mul_eq_one hJ]

/-- **`H` inverts `Q A Q` on the right of `ran Q`**: `H A Q = Q`. -/
theorem splitHeavyInverse_mul_mul_one_sub :
    splitHeavyInverse J J' A * A * (1 - J * J') = 1 - J * J' := by
  have h1 : ((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ * ((1 - J * J') * A * (1 - J * J')) =
      1 - J * J' := by
    set S := (1 - J * J') * A * (1 - J * J') + J * J' with hS
    have hP : (1 - J * J') * A * (1 - J * J') = S - J * J' := by rw [hS]; abel
    rw [hP, Matrix.mul_sub, nonsing_inv_mul _ hA, inv_splitBlock_mul_mul_eq hJ hA]
  calc splitHeavyInverse J J' A * A * (1 - J * J') =
        (1 - J * J') * (((1 - J * J') * A * (1 - J * J') + J * J')⁻¹ *
          ((1 - J * J') * A * (1 - J * J'))) := by
        simp only [splitHeavyInverse, Matrix.mul_assoc]
    _ = 1 - J * J' := by rw [h1, one_sub_mul_mul_one_sub_of_mul_eq_one hJ]

/-- **The Schur complement is `A` on the solutions of `Q A u = 0`**:
`A (J - H A J) = J B`, `B = splitSchur J J' A`. -/
theorem mul_mul_sub_splitHeavyInverse_mul :
    A * (J - splitHeavyInverse J J' A * A * J) = J * splitSchur J J' A := by
  have hQ : (1 - J * J') * (A * (J - splitHeavyInverse J J' A * A * J)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, one_sub_mul_mul_splitHeavyInverse hJ hA, sub_self]
  calc A * (J - splitHeavyInverse J J' A * A * J) =
        J * J' * (A * (J - splitHeavyInverse J J' A * A * J)) +
          (1 - J * J') * (A * (J - splitHeavyInverse J J' A * A * J)) := by
        rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
    _ = J * splitSchur J J' A := by
        rw [hQ, add_zero, splitSchur]
        simp only [Matrix.mul_sub, Matrix.mul_assoc]

/-- **The inverse through the Schur complement**: if `Q A Q + P` and `B = splitSchur J J' A` are
invertible, then `A` is, with `A⁻¹ = (J - H A J) B⁻¹ (J' - J' A H) + H`. -/
theorem mul_eq_one_of_splitSchur (hB : IsUnit (splitSchur J J' A).det) :
    A * ((J - splitHeavyInverse J J' A * A * J) * (splitSchur J J' A)⁻¹ *
      (J' - J' * A * splitHeavyInverse J J' A) + splitHeavyInverse J J' A) = 1 := by
  have h1 := mul_mul_sub_splitHeavyInverse_mul hJ hA
  have h2 := one_sub_mul_mul_splitHeavyInverse hJ hA
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc J,
    mul_nonsing_inv _ hB, Matrix.mul_one, Matrix.mul_sub]
  calc J * J' - J * (J' * A * splitHeavyInverse J J' A) + A * splitHeavyInverse J J' A
      = J * J' + (1 - J * J') * A * splitHeavyInverse J J' A := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        abel
    _ = 1 := by rw [h2]; abel

/-- **The inverse through the Schur complement, expanded**: with `P = J J'`, `L = J B⁻¹ J'`,
`R = H A P`, `R' = P A H`, `A⁻¹ - L = -L R' - R L + R L R' + H`. -/
theorem inv_sub_eq_of_splitSchur (hB : IsUnit (splitSchur J J' A).det) :
    A⁻¹ - J * (splitSchur J J' A)⁻¹ * J' =
      -(J * (splitSchur J J' A)⁻¹ * J' * (J * J' * A * splitHeavyInverse J J' A)) -
        splitHeavyInverse J J' A * A * (J * J') * (J * (splitSchur J J' A)⁻¹ * J') +
        splitHeavyInverse J J' A * A * (J * J') * (J * (splitSchur J J' A)⁻¹ * J') *
          (J * J' * A * splitHeavyInverse J J' A) + splitHeavyInverse J J' A := by
  rw [inv_eq_right_inv (mul_eq_one_of_splitSchur hJ hA hB)]
  set H := splitHeavyInverse J J' A
  set Bi := (splitSchur J J' A)⁻¹
  have e1 : J * Bi * J' * (J * J' * A * H) = J * Bi * J' * A * H := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (J * Bi) J' J, hJ, Matrix.mul_one]
  have e2 : H * A * (J * J') * (J * Bi * J') = H * A * J * Bi * J' := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (H * A * J) J' J, hJ, Matrix.mul_one]
  have e3 : H * A * (J * J') * (J * Bi * J') * (J * J' * A * H) =
      H * A * J * Bi * J' * A * H := by
    rw [e2]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (H * A * J * Bi) J' J, hJ, Matrix.mul_one]
  rw [e1, e3, e2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

end Split

end Matrix
