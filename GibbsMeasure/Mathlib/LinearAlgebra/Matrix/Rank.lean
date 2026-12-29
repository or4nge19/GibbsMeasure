/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Onto matrices have invertible Gram matrices

* `Matrix.mulVecLin_toMatrix_surjective`: the matrix of an onto linear map is onto;
* `Matrix.isUnit_det_mul_transpose_of_surjective`: a matrix `Q` over a linearly ordered field
  whose `mulVecLin` is onto has `Q Qᵀ` invertible (`rank (Q Qᵀ) = rank Q`).

Searched: Mathlib at the pin (`Matrix.rank_self_mul_transpose`,
`Matrix.mulVec_injective_iff_isUnit`, `LinearMap.toMatrix_mulVec_repr`; no invertibility of `Q Qᵀ`
from surjectivity).
-/

@[expose] public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- **The matrix of an onto linear map is onto.** -/
theorem mulVecLin_toMatrix_surjective [CommRing R] [DecidableEq n] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] (b₁ : Module.Basis n R M₁)
    (b₂ : Module.Basis m R M₂) {f : M₁ →ₗ[R] M₂} (hf : Function.Surjective f) :
    Function.Surjective (LinearMap.toMatrix b₁ b₂ f).mulVecLin := fun v ↦ by
  obtain ⟨x, hx⟩ := hf (b₂.equivFun.symm v)
  refine ⟨b₁.repr x, ?_⟩
  rw [mulVecLin_apply, LinearMap.toMatrix_mulVec_repr, hx]
  exact b₂.equivFun.apply_symm_apply v

variable [DecidableEq m] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **An onto matrix has an invertible Gram matrix** `Q Qᵀ`. -/
theorem isUnit_det_mul_transpose_of_surjective {Q : Matrix m n R}
    (hQ : Function.Surjective Q.mulVecLin) : IsUnit (Q * Qᵀ).det := by
  have hr : (Q * Qᵀ).rank = Fintype.card m := by
    rw [rank_self_mul_transpose, rank, LinearMap.range_eq_top.2 hQ, finrank_top,
      Module.finrank_fintype_fun_eq_card]
  have hsurj : Function.Surjective (Q * Qᵀ).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← rank, hr, Module.finrank_fintype_fun_eq_card]
  have hinj : Function.Injective (Q * Qᵀ).mulVecLin := LinearMap.injective_iff_surjective.2 hsurj
  exact (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 hinj)

end Matrix
