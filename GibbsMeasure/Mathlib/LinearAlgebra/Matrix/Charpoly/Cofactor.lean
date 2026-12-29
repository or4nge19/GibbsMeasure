/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Cofactors of matrices with vanishing row and column sums

If every row of `A` sums to zero, the adjugate `adj A` has constant columns
(`Matrix.adjugate_apply_eq_of_sum_row_eq_zero`); if every column does, it has constant rows
(`Matrix.adjugate_apply_eq_of_sum_col_eq_zero`). For a matrix of both kinds, such as a graph
Laplacian or the Gram matrix `dᵀd` of a coboundary on a connected complex, all cofactors are equal,
so all principal minors of size `n - 1` agree, and the coefficient of `X` in the characteristic
polynomial is `(-1)^{n-1} n` times any of them
(`Matrix.charpoly_coeff_one_eq_card_mul_det_submatrix_compl`): the determinant form of the
matrix-tree theorem.
-/

@[expose] public section

open Finset Polynomial

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {A : Matrix n n R}

/-- If all rows of `B` sum to zero, `B` kills the all-ones vector, so `det B = 0`. -/
theorem det_eq_zero_of_sum_row_eq_zero [Nonempty n] {B : Matrix n n R}
    (h : ∀ i, ∑ j, B i j = 0) : B.det = 0 := by
  have hB : B *ᵥ (fun _ ↦ 1) = 0 := funext fun i ↦ by simp [mulVec, dotProduct, h i]
  have := congrArg (adjugate B *ᵥ ·) hB
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  simpa using congrFun this (Classical.arbitrary n)

/-- **The columns of the adjugate are constant** when all rows sum to zero. -/
theorem adjugate_apply_eq_of_sum_row_eq_zero (h : ∀ i, ∑ j, A i j = 0) (i i' j : n) :
    adjugate A i j = adjugate A i' j := by
  have : Nonempty n := ⟨i⟩
  have hsub : ∀ u v : n → R,
      (A.updateRow j (u - v)).det = (A.updateRow j u).det - (A.updateRow j v).det := by
    intro u v
    rw [sub_eq_add_neg, det_updateRow_add, ← neg_one_smul R v, det_updateRow_smul]
    ring
  rw [adjugate_apply, adjugate_apply, ← sub_eq_zero, ← hsub]
  refine det_eq_zero_of_sum_row_eq_zero fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    simp [Finset.sum_sub_distrib, Pi.single_apply]
  · simp [updateRow_ne hk, h k]

/-- **The rows of the adjugate are constant** when all columns sum to zero. -/
theorem adjugate_apply_eq_of_sum_col_eq_zero (h : ∀ j, ∑ i, A i j = 0) (i j j' : n) :
    adjugate A i j = adjugate A i j' := by
  have := adjugate_apply_eq_of_sum_row_eq_zero (A := Aᵀ) (fun j ↦ by simpa using h j) j j' i
  rwa [← adjugate_transpose, transpose_apply, transpose_apply] at this

/-- **All cofactors are equal** when all rows and all columns sum to zero. -/
theorem adjugate_apply_eq_adjugate_apply_of_sum_eq_zero (hrow : ∀ i, ∑ j, A i j = 0)
    (hcol : ∀ j, ∑ i, A i j = 0) (i j i' j' : n) : adjugate A i j = adjugate A i' j' :=
  (adjugate_apply_eq_of_sum_row_eq_zero hrow i i' j).trans
    (adjugate_apply_eq_of_sum_col_eq_zero hcol i' j j')

/-- The diagonal cofactor is the principal minor of the complement of the index. -/
theorem adjugate_apply_self (A : Matrix n n R) (i : n) :
    adjugate A i i =
      (A.submatrix (Subtype.val : ({i}ᶜ : Finset n) → n) Subtype.val).det := by
  rw [adjugate_apply, ← det_piecewise_one_eq_submatrix_det]
  congr 1
  ext k l
  by_cases hk : k = i
  · subst hk
    simp [Finset.piecewise, Pi.single_apply, Matrix.one_apply, eq_comm]
  · simp [Finset.piecewise, hk]

/-- **The determinant form of the matrix-tree theorem**: if all rows and columns of `A` sum to
zero, then the coefficient of `X` in its characteristic polynomial is `(-1)^{n-1} n` times the
principal minor obtained by deleting any index `i`. -/
theorem charpoly_coeff_one_eq_card_mul_det_submatrix_compl (hrow : ∀ i, ∑ j, A i j = 0)
    (hcol : ∀ j, ∑ i, A i j = 0) (i : n) :
    A.charpoly.coeff 1 = (-1) ^ (Fintype.card n - 1) * Fintype.card n *
      (A.submatrix (Subtype.val : ({i}ᶜ : Finset n) → n) Subtype.val).det := by
  have hn : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨i⟩
  have h := A.charpoly_coeff_eq_sum_minors (Fintype.card n - 1) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hn] at h
  rw [h, mul_assoc]
  congr 1
  -- the `(n - 1)`-subsets are the complements of the singletons
  have hset : Finset.univ.powersetCard (Fintype.card n - 1) =
      Finset.univ.image fun j : n ↦ ({j}ᶜ : Finset n) := by
    ext s
    simp only [mem_powersetCard, subset_univ, true_and, mem_image, mem_univ]
    constructor
    · intro hs
      have : #sᶜ = 1 := by rw [card_compl, hs]; omega
      obtain ⟨j, hj⟩ := card_eq_one.1 this
      exact ⟨j, by rw [← hj, compl_compl]⟩
    · rintro ⟨j, rfl⟩
      rw [card_compl, card_singleton]
  rw [hset, sum_image fun j _ j' _ h ↦ singleton_injective (compl_injective h)]
  have hminor : ∀ j : n, (A.submatrix (Subtype.val : ({j}ᶜ : Finset n) → n) Subtype.val).det =
      (A.submatrix (Subtype.val : ({i}ᶜ : Finset n) → n) Subtype.val).det := fun j ↦ by
    rw [← adjugate_apply_self, ← adjugate_apply_self,
      adjugate_apply_eq_adjugate_apply_of_sum_eq_zero hrow hcol j j i i]
  simp [hminor]

end Matrix
