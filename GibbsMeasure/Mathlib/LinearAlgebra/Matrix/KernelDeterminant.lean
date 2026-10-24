/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The determinant of a form restricted to the kernel of a constraint

Let `F : Matrix n k α` and `Q : Matrix m n α` with `Q F = 0`, `Fᵀ F` and `Q Qᵀ` invertible and
`k ⊕ m ≃ n`: the columns of `F` span the kernel of the constraint `Q`. For an invertible `A`,

  `det (Fᵀ A F) · det (Q Qᵀ) = det A · det (Fᵀ F) · det (Q A⁻¹ Qᵀ)`

(`Matrix.det_transpose_mul_mul_mul_det_eq`): the determinant of the form restricted to `ker Q` is
`det A det (Q A⁻¹ Q*)` up to the Gram factors of the parametrization and of the constraint. This
is the determinant identity behind the constrained Gaussian integral
`∫ δ(Q x) e^{-⟨x, A x⟩/2} dx = (2π)^{(n-m)/2} (det A)^{-1/2} (det Q A⁻¹ Q*)^{-1/2}`.

* `Matrix.det_toBlocks₁₁_eq_det_mul_det_inv_toBlocks₂₂`: **Jacobi's complementary minor**,
  `det M₁₁ = det M · det (M⁻¹)₂₂` for invertible `M`, from
  `M · [[1, N₁₂], [0, N₂₂]] = [[M₁₁, 0], [M₂₁, 1]]`, `N = M⁻¹`.
* `Matrix.det_transpose_mul_mul_eq`: `det (Uᵀ A U) = det (Uᵀ U) det A` for `U : Matrix n p`,
  `p ≃ n`.

The proof takes `U = [F | Qᵀ]`: `Uᵀ U = diag (Fᵀ F, Q Qᵀ)` since `Q F = 0`, `U (Uᵀ U)⁻¹ Uᵀ = 1`,
so `(Uᵀ A U)⁻¹ = (Uᵀ U)⁻¹ Uᵀ A⁻¹ U (Uᵀ U)⁻¹` has the corner `(Q Qᵀ)⁻¹ Q A⁻¹ Qᵀ (Q Qᵀ)⁻¹`, and
Jacobi's identity applies to `M = Uᵀ A U`, `M₁₁ = Fᵀ A F`.

* `Matrix.det_add_transpose_mul_self_mul_det_eq`: **the Faddeev–Popov determinant identity**:
  for a symmetric `A` with `A D = 0` (invariance under the range of a gauge map `D`), a basis `F`
  of the orthogonal complement of the range of `D` and a gauge condition `σ` with `σ D`
  invertible, `det (A + σᵀ σ) det (Dᵀ D) det (Fᵀ F) = det (σ D)² det (Fᵀ A F)`; the gauge-fixed
  determinant over the square of the Faddeev–Popov determinant is independent of `σ` (Schur
  complement in the block `(σ D)ᵀ (σ D)` of `[F | D]ᵀ (A + σᵀ σ) [F | D]`).
* `Matrix.det_mul_det_mul_sq_eq_of_gauge`: **the constrained Faddeev–Popov identity**: for a
  gauge map `D` tangent to the constraint (`Q D = 0`) and two gauge conditions `σ₁`, `σ₂`,
  `det (A_σ) det (Q A_σ⁻¹ Qᵀ) / det (σ D)²`, `A_σ = A + σᵀ σ`, is the same for both: the
  determinant-line isomorphism between two gauge slices of the constrained Gaussian
  normaliser (the two identities above, applied on `ker Q` in the coordinates of `F`).
* `Matrix.det_mul_det_mul_det_mul_det_comp`: the constrained determinants of a tower of
  constraints telescope to the one-shot constrained determinant of the composed constraint.
* `Matrix.mul_inv_transpose_mul_mul_transpose_eq_one`, `Matrix.mul_inv_mul_transpose_add_eq_one`:
  `U (Uᵀ U)⁻¹ Uᵀ = 1` for a square reindexing and `F (Fᵀ F)⁻¹ Fᵀ + Qᵀ (Q Qᵀ)⁻¹ Q = 1`.

Searched: Mathlib at the pin (`Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`: the Schur
determinant formulas `det_fromBlocks₁₁`, `det_fromBlocks₂₂`, the block inverses; no complementary
minor identity and no restriction to a kernel).
-/

@[expose] public section

open Matrix

namespace Matrix

variable {α : Type*} [Field α]

section Jacobi

variable {k m : Type*} [Fintype k] [Fintype m] [DecidableEq k] [DecidableEq m]

/-- **Jacobi's complementary minor**: for an invertible block matrix `M`,
`det M₁₁ = det M · det (M⁻¹)₂₂`. -/
theorem det_toBlocks₁₁_eq_det_mul_det_inv_toBlocks₂₂ (M : Matrix (k ⊕ m) (k ⊕ m) α)
    (hM : IsUnit M.det) : M.toBlocks₁₁.det = M.det * (M⁻¹.toBlocks₂₂).det := by
  have hMN : M * M⁻¹ = 1 := mul_nonsing_inv M hM
  set N := M⁻¹
  have e : M * fromBlocks 1 N.toBlocks₁₂ 0 N.toBlocks₂₂ = fromBlocks M.toBlocks₁₁ 0
      M.toBlocks₂₁ 1 := by
    rw [← fromBlocks_one] at hMN
    have hb := congrArg toBlocks₁₂ hMN
    have hd := congrArg toBlocks₂₂ hMN
    rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, fromBlocks_multiply] at hb hd
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₂] at hb hd
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_multiply, hb, hd]
    simp
  have h := congrArg det e
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, det_one,
    mul_one] at h
  exact h.symm

end Jacobi

section Kernel

variable {n k m : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
  [DecidableEq m]

/-- A square reindexing of `U : Matrix n p` along `p ≃ n`: `det (Uᵀ A U) = det (Uᵀ U) det A`. -/
theorem det_transpose_mul_mul_eq {p : Type*} [Fintype p] [DecidableEq p] (e : p ≃ n)
    (U : Matrix n p α) (A : Matrix n n α) :
    (Uᵀ * A * U).det = (Uᵀ * U).det * A.det := by
  set V := U.submatrix e id
  have h1 : Uᵀ * A * U = Vᵀ * A.submatrix e e * V := by
    simp only [V, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  have h2 : Uᵀ * U = Vᵀ * V := by
    simp only [V, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  rw [h1, h2, det_mul, det_mul, det_mul, det_submatrix_equiv_self]
  ring

/-- **A square reindexing has a two-sided Gram inverse**: for `U : Matrix n p`, `p ≃ n`, with
`Uᵀ U` invertible, `U (Uᵀ U)⁻¹ Uᵀ = 1`. -/
theorem mul_inv_transpose_mul_mul_transpose_eq_one {p : Type*} [Fintype p] [DecidableEq p]
    (e : p ≃ n) (U : Matrix n p α) (hU : IsUnit (Uᵀ * U).det) : U * (Uᵀ * U)⁻¹ * Uᵀ = 1 := by
  set V := U.submatrix e id
  have hV : Vᵀ * V = Uᵀ * U := by
    simp only [V, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  have hVdet : IsUnit V.det := by
    have h := hU
    rw [← hV, det_mul, det_transpose] at h
    exact isUnit_of_mul_isUnit_left h
  have hWU : U * (Uᵀ * U)⁻¹ * Uᵀ * U = U := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hU, Matrix.mul_one]
  have hWV : (U * (Uᵀ * U)⁻¹ * Uᵀ).submatrix e e * V = V := by
    have := congrArg (fun X ↦ X.submatrix e id) hWU
    rwa [submatrix_mul _ _ e e id e.bijective] at this
  have hW1 : (U * (Uᵀ * U)⁻¹ * Uᵀ).submatrix e e = 1 := by
    have := congrArg (· * V⁻¹) hWV
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hVdet, Matrix.mul_one] using this
  have := congrArg (fun X ↦ X.submatrix e.symm e.symm) hW1
  simp only [submatrix_submatrix, Function.comp_def, Equiv.apply_symm_apply,
    submatrix_one_equiv] at this
  exact this

/-- **The orthogonal decomposition along a constraint**: if `Q F = 0`, `Fᵀ F` and `Q Qᵀ` are
invertible and `k ⊕ m ≃ n`, then `F (Fᵀ F)⁻¹ Fᵀ + Qᵀ (Q Qᵀ)⁻¹ Q = 1`. -/
theorem mul_inv_mul_transpose_add_eq_one (e : k ⊕ m ≃ n) {F : Matrix n k α}
    {Q : Matrix m n α} (hQF : Q * F = 0) (hF : IsUnit (Fᵀ * F).det) (hQ : IsUnit (Q * Qᵀ).det) :
    F * (Fᵀ * F)⁻¹ * Fᵀ + Qᵀ * (Q * Qᵀ)⁻¹ * Q = 1 := by
  set U : Matrix n (k ⊕ m) α := fromCols F Qᵀ
  have hFQ : Fᵀ * Qᵀ = 0 := by rw [← transpose_mul, hQF, transpose_zero]
  have hUU : Uᵀ * U = fromBlocks (Fᵀ * F) 0 0 (Q * Qᵀ) := by
    rw [transpose_fromCols, transpose_transpose, fromRows_mul_fromCols, hFQ, hQF]
  have hdetUU : IsUnit (Uᵀ * U).det := by
    rw [hUU, det_fromBlocks_zero₂₁]
    exact hF.mul hQ
  have hP : (Uᵀ * U)⁻¹ = fromBlocks (Fᵀ * F)⁻¹ 0 0 (Q * Qᵀ)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [hUU, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      mul_nonsing_inv _ hF, mul_nonsing_inv _ hQ, fromBlocks_one]
  have h := mul_inv_transpose_mul_mul_transpose_eq_one e U hdetUU
  rw [hP, transpose_fromCols, transpose_transpose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows] at h
  simpa only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] using h

/-- **The restriction of a form to the kernel of a constraint.** Let `F : Matrix n k` and
`Q : Matrix m n` with `Q F = 0`, `Fᵀ F` and `Q Qᵀ` invertible and `k ⊕ m ≃ n` (the columns of `F`
span `ker Q`). For invertible `A`,
`det (Fᵀ A F) · det (Q Qᵀ) = det A · det (Fᵀ F) · det (Q A⁻¹ Qᵀ)`. -/
theorem det_transpose_mul_mul_mul_det_eq (e : k ⊕ m ≃ n) {F : Matrix n k α} {Q : Matrix m n α}
    (hQF : Q * F = 0) (hF : IsUnit (Fᵀ * F).det) (hQ : IsUnit (Q * Qᵀ).det) {A : Matrix n n α}
    (hA : IsUnit A.det) :
    (Fᵀ * A * F).det * (Q * Qᵀ).det = A.det * (Fᵀ * F).det * (Q * A⁻¹ * Qᵀ).det := by
  set U : Matrix n (k ⊕ m) α := fromCols F Qᵀ
  have hFQ : Fᵀ * Qᵀ = 0 := by rw [← transpose_mul, hQF, transpose_zero]
  have hUU : Uᵀ * U = fromBlocks (Fᵀ * F) 0 0 (Q * Qᵀ) := by
    rw [transpose_fromCols, transpose_transpose, fromRows_mul_fromCols, hFQ, hQF]
  have hdetUU : IsUnit (Uᵀ * U).det := by
    rw [hUU, det_fromBlocks_zero₂₁]
    exact hF.mul hQ
  -- `U P Uᵀ = 1`, `P = (Uᵀ U)⁻¹`
  set P := (Uᵀ * U)⁻¹
  have hUP : U * P * Uᵀ = 1 := mul_inv_transpose_mul_mul_transpose_eq_one e U hdetUU
  -- the blocks
  have hP : P = fromBlocks (Fᵀ * F)⁻¹ 0 0 (Q * Qᵀ)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [hUU, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      mul_nonsing_inv _ hF, mul_nonsing_inv _ hQ, fromBlocks_one]
  have hblock (B : Matrix n n α) : Uᵀ * B * U =
      fromBlocks (Fᵀ * B * F) (Fᵀ * B * Qᵀ) (Q * B * F) (Q * B * Qᵀ) := by
    rw [transpose_fromCols, transpose_transpose, fromRows_mul, fromRows_mul_fromCols]
  set M := Uᵀ * A * U
  have hdetM : M.det = (Uᵀ * U).det * A.det := det_transpose_mul_mul_eq e U A
  have hMu : IsUnit M.det := by rw [hdetM]; exact hdetUU.mul hA
  have hMinv : M⁻¹ = P * (Uᵀ * A⁻¹ * U) * P := by
    refine inv_eq_right_inv ?_
    calc M * (P * (Uᵀ * A⁻¹ * U) * P) = Uᵀ * A * (U * P * Uᵀ) * A⁻¹ * U * P := by
          simp only [M, Matrix.mul_assoc]
      _ = 1 := by
          rw [hUP, Matrix.mul_one, Matrix.mul_assoc Uᵀ, mul_nonsing_inv _ hA, Matrix.mul_one,
            mul_nonsing_inv _ hdetUU]
  have h22 : (M⁻¹).toBlocks₂₂ = (Q * Qᵀ)⁻¹ * (Q * A⁻¹ * Qᵀ) * (Q * Qᵀ)⁻¹ := by
    rw [hMinv, hP, hblock, fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₂]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add]
  have h11 : M.toBlocks₁₁ = Fᵀ * A * F := by
    simp only [M]
    rw [hblock, toBlocks_fromBlocks₁₁]
  have hJ := det_toBlocks₁₁_eq_det_mul_det_inv_toBlocks₂₂ M hMu
  rw [h11, h22, hdetM, hUU, det_fromBlocks_zero₂₁, det_mul, det_mul, det_nonsing_inv] at hJ
  have hq : (Q * Qᵀ).det ≠ 0 := hQ.ne_zero
  rw [hJ, Ring.inverse_eq_inv']
  field_simp

/-- **The Faddeev–Popov determinant identity.** Let `A` be symmetric with `A D = 0` (the form is
invariant under the translations by the range of the gauge map `D : Matrix n g`), let the columns
of `F : Matrix n k` span the orthogonal complement of the range of `D` (`Dᵀ F = 0`,
`k ⊕ g ≃ n`), and let `σ : Matrix g n` be a gauge condition with `σ D` invertible. Then
`det (A + σᵀ σ) · det (Dᵀ D) · det (Fᵀ F) = det (σ D)² · det (Fᵀ A F)`: the gauge-fixed
determinant divided by the square of the Faddeev–Popov determinant `det (σ D)` does not depend
on the gauge condition. -/
theorem det_add_transpose_mul_self_mul_det_eq {g : Type*} [Fintype g] [DecidableEq g]
    (e : k ⊕ g ≃ n) {F : Matrix n k α} {D : Matrix n g α} (hDF : Dᵀ * F = 0) {A : Matrix n n α}
    (hA : Aᵀ = A) (hAD : A * D = 0) {σ : Matrix g n α} (hσ : IsUnit (σ * D).det) :
    (A + σᵀ * σ).det * (Dᵀ * D).det * (Fᵀ * F).det = (σ * D).det ^ 2 * (Fᵀ * A * F).det := by
  set U : Matrix n (k ⊕ g) α := fromCols F D
  have hFD : Fᵀ * D = 0 := by rw [← transpose_transpose (Fᵀ * D), transpose_mul,
    transpose_transpose, hDF, transpose_zero]
  have hDA : Dᵀ * A = 0 := by rw [← hA, ← transpose_mul, hAD, transpose_zero]
  have hUU : Uᵀ * U = fromBlocks (Fᵀ * F) 0 0 (Dᵀ * D) := by
    rw [transpose_fromCols, fromRows_mul_fromCols, hFD, hDF]
  have hblock : Uᵀ * (A + σᵀ * σ) * U = fromBlocks (Fᵀ * A * F + (σ * F)ᵀ * (σ * F))
      ((σ * F)ᵀ * (σ * D)) ((σ * D)ᵀ * (σ * F)) ((σ * D)ᵀ * (σ * D)) := by
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
    simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc, hAD,
      Matrix.mul_zero, zero_add]
    rw [← Matrix.mul_assoc Dᵀ A F, hDA, Matrix.zero_mul, zero_add]
  have hσσ : IsUnit ((σ * D)ᵀ * (σ * D)).det := by
    rw [det_mul, det_transpose]; exact hσ.mul hσ
  let := invertibleOfIsUnitDet _ hσσ
  have hS : Fᵀ * A * F + (σ * F)ᵀ * (σ * F) -
      (σ * F)ᵀ * (σ * D) * ⅟((σ * D)ᵀ * (σ * D)) * ((σ * D)ᵀ * (σ * F)) = Fᵀ * A * F := by
    have hP : (σ * D) * ⅟((σ * D)ᵀ * (σ * D)) * (σ * D)ᵀ = 1 := by
      rw [invOf_eq_nonsing_inv, mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hσ,
        Matrix.one_mul, nonsing_inv_mul _ (by rwa [det_transpose])]
    have : (σ * F)ᵀ * (σ * D) * ⅟((σ * D)ᵀ * (σ * D)) * ((σ * D)ᵀ * (σ * F)) =
        (σ * F)ᵀ * ((σ * D) * ⅟((σ * D)ᵀ * (σ * D)) * (σ * D)ᵀ) * (σ * F) := by
      simp only [Matrix.mul_assoc]
    rw [this, hP, Matrix.mul_one, add_sub_cancel_right]
  have h1 := det_transpose_mul_mul_eq e U (A + σᵀ * σ)
  rw [hblock, det_fromBlocks₂₂, hS, hUU, det_fromBlocks_zero₂₁, det_mul, det_transpose] at h1
  rw [sq, h1]
  ring

/-- **The constrained Faddeev–Popov identity: changing the gauge condition on the constraint
surface.** Let `Q` be a constraint and `D` a gauge map tangent to it (`Q D = 0`, the based gauge
directions), `A` symmetric with `A D = 0`, and let `F` be a basis of `ker Q` and `F′` a basis of
the orthogonal complement, inside the coordinates of `F`, of the coordinates
`D′ = (Fᵀ F)⁻¹ Fᵀ D` of `D`. Then for two gauge conditions `σ₁`, `σ₂` with `σᵢ D` and
`A + σᵢᵀ σᵢ` invertible, the constrained Gaussian determinant
`det (A + σᵀ σ) det (Q (A + σᵀ σ)⁻¹ Qᵀ)` divided by the square of the Faddeev–Popov
determinant `det (σ D)` is the same for `σ₁` and `σ₂`. -/
theorem det_mul_det_mul_sq_eq_of_gauge {k' g : Type*} [Fintype k'] [Fintype g] [DecidableEq k']
    [DecidableEq g] (e : k ⊕ m ≃ n) (e' : k' ⊕ g ≃ k) {F : Matrix n k α} {Q : Matrix m n α}
    (hQF : Q * F = 0) (hF : IsUnit (Fᵀ * F).det) (hQ : IsUnit (Q * Qᵀ).det) {D : Matrix n g α}
    (hQD : Q * D = 0) {F' : Matrix k k' α} (hDF' : ((Fᵀ * F)⁻¹ * Fᵀ * D)ᵀ * F' = 0)
    (hD' : IsUnit (((Fᵀ * F)⁻¹ * Fᵀ * D)ᵀ * ((Fᵀ * F)⁻¹ * Fᵀ * D)).det)
    (hF' : IsUnit (F'ᵀ * F').det) {A : Matrix n n α} (hA : Aᵀ = A) (hAD : A * D = 0)
    {σ₁ σ₂ : Matrix g n α} (hσ₁ : IsUnit (σ₁ * D).det) (hσ₂ : IsUnit (σ₂ * D).det)
    (hA₁ : IsUnit (A + σ₁ᵀ * σ₁).det) (hA₂ : IsUnit (A + σ₂ᵀ * σ₂).det) :
    (A + σ₁ᵀ * σ₁).det * (Q * (A + σ₁ᵀ * σ₁)⁻¹ * Qᵀ).det * (σ₂ * D).det ^ 2 =
      (A + σ₂ᵀ * σ₂).det * (Q * (A + σ₂ᵀ * σ₂)⁻¹ * Qᵀ).det * (σ₁ * D).det ^ 2 := by
  set D' := (Fᵀ * F)⁻¹ * Fᵀ * D
  have hFD' : F * D' = D := by
    have h := mul_inv_mul_transpose_add_eq_one e hQF hF hQ
    have h2 := congrArg (· * D) h
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc Qᵀ, Matrix.mul_assoc (Q * Qᵀ)⁻¹,
      hQD, Matrix.mul_zero, add_zero] at h2
    simpa only [D', Matrix.mul_assoc] using h2
  have hA' : (Fᵀ * A * F)ᵀ = Fᵀ * A * F := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]
  have hA'D' : Fᵀ * A * F * D' = 0 := by
    rw [Matrix.mul_assoc, hFD', Matrix.mul_assoc, hAD, Matrix.mul_zero]
  have key (σ : Matrix g n α) (hσ : IsUnit (σ * D).det) (hAσ : IsUnit (A + σᵀ * σ).det) :
      (A + σᵀ * σ).det * (Fᵀ * F).det * (Q * (A + σᵀ * σ)⁻¹ * Qᵀ).det *
        ((D'ᵀ * D').det * (F'ᵀ * F').det) =
      (σ * D).det ^ 2 * (F'ᵀ * (Fᵀ * A * F) * F').det * (Q * Qᵀ).det := by
    have h1 := det_transpose_mul_mul_mul_det_eq e hQF hF hQ hAσ
    have hσ' : IsUnit ((σ * F) * D').det := by rwa [Matrix.mul_assoc, hFD']
    have h2 := det_add_transpose_mul_self_mul_det_eq e' hDF' hA' hA'D' hσ'
    have hsplit : Fᵀ * (A + σᵀ * σ) * F = Fᵀ * A * F + (σ * F)ᵀ * (σ * F) := by
      rw [transpose_mul, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [← hsplit, Matrix.mul_assoc σ F D', hFD'] at h2
    rw [← h1]
    calc (Fᵀ * (A + σᵀ * σ) * F).det * (Q * Qᵀ).det * ((D'ᵀ * D').det * (F'ᵀ * F').det)
        = (Fᵀ * (A + σᵀ * σ) * F).det * (D'ᵀ * D').det * (F'ᵀ * F').det * (Q * Qᵀ).det := by
          ring
      _ = _ := by rw [h2]
  have k1 := key σ₁ hσ₁ hA₁
  have k2 := key σ₂ hσ₂ hA₂
  have hc : (Fᵀ * F).det * ((D'ᵀ * D').det * (F'ᵀ * F').det) ≠ 0 :=
    mul_ne_zero hF.ne_zero (mul_ne_zero hD'.ne_zero hF'.ne_zero)
  apply mul_right_cancel₀ hc
  calc (A + σ₁ᵀ * σ₁).det * (Q * (A + σ₁ᵀ * σ₁)⁻¹ * Qᵀ).det * (σ₂ * D).det ^ 2 *
        ((Fᵀ * F).det * ((D'ᵀ * D').det * (F'ᵀ * F').det))
      = (σ₂ * D).det ^ 2 * ((A + σ₁ᵀ * σ₁).det * (Fᵀ * F).det *
          (Q * (A + σ₁ᵀ * σ₁)⁻¹ * Qᵀ).det * ((D'ᵀ * D').det * (F'ᵀ * F').det)) := by ring
    _ = (σ₁ * D).det ^ 2 * ((A + σ₂ᵀ * σ₂).det * (Fᵀ * F).det *
          (Q * (A + σ₂ᵀ * σ₂)⁻¹ * Qᵀ).det * ((D'ᵀ * D').det * (F'ᵀ * F').det)) := by
        rw [k1, k2]; ring
    _ = _ := by ring

omit [Fintype k] [DecidableEq k] in
/-- **Composition of constrained normalisers telescopes**: integrating out the constraint `Q`
leaves the effective form `A₁ = (Q A⁻¹ Qᵀ)⁻¹` on the coarse variables, and the constrained
determinants of `(A, Q)` and `(A₁, Q′)` multiply to that of `(A, Q′ Q)`:
`det A · det (Q A⁻¹ Qᵀ) · det A₁ · det (Q′ A₁⁻¹ Q′ᵀ) = det A · det ((Q′ Q) A⁻¹ (Q′ Q)ᵀ)`. -/
theorem det_mul_det_mul_det_mul_det_comp {m' : Type*} [Fintype m'] [DecidableEq m']
    {A : Matrix n n α} {Q : Matrix m n α} (Q' : Matrix m' m α) (hS : IsUnit (Q * A⁻¹ * Qᵀ).det) :
    A.det * (Q * A⁻¹ * Qᵀ).det * ((Q * A⁻¹ * Qᵀ)⁻¹.det * (Q' * (Q * A⁻¹ * Qᵀ)⁻¹⁻¹ * Q'ᵀ).det) =
      A.det * ((Q' * Q) * A⁻¹ * (Q' * Q)ᵀ).det := by
  rw [nonsing_inv_nonsing_inv _ hS, det_nonsing_inv, Ring.inverse_eq_inv', transpose_mul]
  have h0 : (Q * A⁻¹ * Qᵀ).det ≠ 0 := hS.ne_zero
  have e : Q' * (Q * A⁻¹ * Qᵀ) * Q'ᵀ = Q' * Q * A⁻¹ * (Qᵀ * Q'ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [e]
  field_simp

end Kernel

end Matrix
