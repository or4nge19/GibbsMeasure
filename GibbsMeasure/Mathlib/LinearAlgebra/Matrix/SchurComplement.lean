/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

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

For invertible `K`, the inverse of its compression is the Schur complement of `K⁻¹`
(`inv_compression_eq_splitSchur_inv`); its embedded inverse is the full covariance minus the
complementary correction (`mul_inv_compression_eq_sub_splitHeavyInverse`). The coordinate
corollary `inv_submatrix_eq_schur_inv` uses the inverse of the actual omitted covariance.
Neither formula identifies compression of the inverse with inverse of the compression.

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

/-- Inverting a compression equals the Schur complement of the inverse.
The complementary covariance is inverted on its range by `splitHeavyInverse`;
no inverse of the compression is assumed. -/
theorem inv_compression_eq_splitSchur_inv {K : Matrix ι ι R}
    (hJ : J' * J = 1) (hK : IsUnit K.det)
    (hG : IsUnit ((1 - J * J') * K⁻¹ * (1 - J * J') + J * J').det) :
    (J' * K * J)⁻¹ = splitSchur J J' K⁻¹ := by
  have h := mul_mul_sub_splitHeavyInverse_mul hJ hG
  have hsolve : J - splitHeavyInverse J J' K⁻¹ * K⁻¹ * J =
      K * J * splitSchur J J' K⁻¹ := by
    calc J - splitHeavyInverse J J' K⁻¹ * K⁻¹ * J =
        K * (K⁻¹ * (J - splitHeavyInverse J J' K⁻¹ * K⁻¹ * J)) := by
          rw [← Matrix.mul_assoc, mul_nonsing_inv K hK, Matrix.one_mul]
      _ = K * J * splitSchur J J' K⁻¹ := by rw [h, Matrix.mul_assoc]
  apply inv_eq_right_inv
  calc J' * K * J * splitSchur J J' K⁻¹ =
      J' * (K * J * splitSchur J J' K⁻¹) := by simp only [Matrix.mul_assoc]
    _ = J' * (J - splitHeavyInverse J J' K⁻¹ * K⁻¹ * J) := by rw [hsolve]
    _ = 1 := by
      rw [Matrix.mul_sub, hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_splitHeavyInverse K⁻¹ hJ, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- The exact zero-extended inverse of a compression. The subtraction cancels
the complementary rows, so differences of the full output retain boundary reads. -/
theorem mul_inv_compression_eq_sub_splitHeavyInverse {K : Matrix ι ι R}
    (hJ : J' * J = 1) (hK : IsUnit K.det)
    (hG : IsUnit ((1 - J * J') * K⁻¹ * (1 - J * J') + J * J').det) :
    J * (J' * K * J)⁻¹ =
      K⁻¹ * J - K⁻¹ * splitHeavyInverse J J' K⁻¹ * K⁻¹ * J := by
  rw [inv_compression_eq_splitSchur_inv hJ hK hG,
    ← mul_mul_sub_splitHeavyInverse_mul hJ hG, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

/-- A principal inverse is the Schur complement of the complementary covariance. -/
theorem inv_toBlocks₁₁_eq_schur_inv {K : Matrix (ι ⊕ κ) (ι ⊕ κ) R}
    (hK : IsUnit K) (hF : IsUnit K⁻¹.toBlocks₂₂) :
    K.toBlocks₁₁⁻¹ = K⁻¹.toBlocks₁₁ - K⁻¹.toBlocks₁₂ * K⁻¹.toBlocks₂₂⁻¹ * K⁻¹.toBlocks₂₁ := by
  have hG : IsUnit K⁻¹ := isUnit_nonsing_inv_iff.2 hK
  have hM : IsUnit (fromBlocks K⁻¹.toBlocks₁₁ K⁻¹.toBlocks₁₂
      K⁻¹.toBlocks₂₁ K⁻¹.toBlocks₂₂) := by
    simpa only [fromBlocks_toBlocks] using hG
  let := hF.nonempty_invertible.some
  let := hM.nonempty_invertible.some
  let := invertibleOfFromBlocks₂₂Invertible K⁻¹.toBlocks₁₁ K⁻¹.toBlocks₁₂
    K⁻¹.toBlocks₂₁ K⁻¹.toBlocks₂₂
  have h := invOf_fromBlocks₂₂_eq K⁻¹.toBlocks₁₁ K⁻¹.toBlocks₁₂
    K⁻¹.toBlocks₂₁ K⁻¹.toBlocks₂₂
  simp only [invOf_eq_nonsing_inv, fromBlocks_toBlocks] at h
  rw [nonsing_inv_nonsing_inv K ((isUnit_iff_isUnit_det K).1 hK)] at h
  have hA := congrArg (fun M : Matrix (ι ⊕ κ) (ι ⊕ κ) R ↦ M.toBlocks₁₁) h
  simp only [toBlocks_fromBlocks₁₁] at hA
  have hS := isUnit_fromBlocks_iff_of_invertible₂₂.1 hM
  simp only [invOf_eq_nonsing_inv] at hS
  rw [hA, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hS)]

/-- The exact inverse of a principal compression, obtained by eliminating the
complementary block of the full covariance. Empty retained or omitted spaces are allowed. -/
theorem inv_submatrix_eq_schur_inv {K : Matrix ι ι R} (p : ι → Prop) [DecidablePred p]
    (hK : IsUnit K)
    (hF : IsUnit (K⁻¹.submatrix
      (Subtype.val : {x // ¬ p x} → ι) (Subtype.val : {x // ¬ p x} → ι))) :
    (K.submatrix (Subtype.val : {x // p x} → ι) (Subtype.val : {x // p x} → ι))⁻¹ =
      K⁻¹.submatrix (Subtype.val : {x // p x} → ι) (Subtype.val : {x // p x} → ι) -
        K⁻¹.submatrix (Subtype.val : {x // p x} → ι) (Subtype.val : {x // ¬ p x} → ι) *
          (K⁻¹.submatrix (Subtype.val : {x // ¬ p x} → ι)
            (Subtype.val : {x // ¬ p x} → ι))⁻¹ *
            K⁻¹.submatrix (Subtype.val : {x // ¬ p x} → ι) (Subtype.val : {x // p x} → ι) := by
  let e := Equiv.sumCompl p
  have h11 (M : Matrix ι ι R) : (M.submatrix e e).toBlocks₁₁ =
      M.submatrix (Subtype.val : {x // p x} → ι) (Subtype.val : {x // p x} → ι) := by
    ext x y
    simp only [toBlocks₁₁, of_apply, submatrix_apply, e, Equiv.sumCompl_apply_inl]
  have h12 (M : Matrix ι ι R) : (M.submatrix e e).toBlocks₁₂ =
      M.submatrix (Subtype.val : {x // p x} → ι) (Subtype.val : {x // ¬ p x} → ι) := by
    ext x y
    simp only [toBlocks₁₂, of_apply, submatrix_apply, e, Equiv.sumCompl_apply_inl,
      Equiv.sumCompl_apply_inr]
  have h21 (M : Matrix ι ι R) : (M.submatrix e e).toBlocks₂₁ =
      M.submatrix (Subtype.val : {x // ¬ p x} → ι) (Subtype.val : {x // p x} → ι) := by
    ext x y
    simp only [toBlocks₂₁, of_apply, submatrix_apply, e, Equiv.sumCompl_apply_inr,
      Equiv.sumCompl_apply_inl]
  have h22 (M : Matrix ι ι R) : (M.submatrix e e).toBlocks₂₂ =
      M.submatrix (Subtype.val : {x // ¬ p x} → ι) (Subtype.val : {x // ¬ p x} → ι) := by
    ext x y
    simp only [toBlocks₂₂, of_apply, submatrix_apply, e, Equiv.sumCompl_apply_inr]
  have hM : IsUnit (K.submatrix e e) := (isUnit_submatrix_equiv e e).2 hK
  have hF' : IsUnit (K.submatrix e e)⁻¹.toBlocks₂₂ := by
    rw [inv_submatrix_equiv, h22]
    exact hF
  have h := inv_toBlocks₁₁_eq_schur_inv hM hF'
  simpa only [inv_submatrix_equiv, h11, h12, h21, h22] using h

end Matrix
