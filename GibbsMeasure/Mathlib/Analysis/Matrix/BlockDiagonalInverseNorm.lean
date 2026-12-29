/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Matrix

/-!
# The inverse of a block-diagonal matrix with blocks of equal determinant modulus

For `M = diag(A, D)` with `‖det D‖ = ‖det A‖ ≠ 0` over a normed field, the weighted squared
norm `‖det M‖ ∑ᵢ ‖(M⁻¹ x) i‖²` is `∑ᵢ ‖(adj A x₁) i‖² + ∑ᵢ ‖(adj D x₂) i‖²`: the inverse
determinants cancel, and the right side is a polynomial in the entries. The same identity is
stated for a matrix which is block diagonal after a reindexing, and the right side is continuous
in the matrix and the vector. An adjoint pair `D = Aᴴ` is the case of interest.

Mathlib's `Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff` supplies the inverse of the block matrix.

* `Matrix.norm_det_fromBlocks_mul_sum_norm_sq_inv_mulVec`
* `Matrix.norm_det_mul_sum_norm_sq_inv_mulVec_of_reindex_eq_fromBlocks`
* `Matrix.continuous_sum_norm_sq_adjugate_toBlocks_mulVec`
-/

@[expose] public section

namespace Matrix

variable {𝕜 : Type*} [NormedField 𝕜]

/-- For `M = diag(A, D)` with `‖det D‖ = ‖det A‖ ≠ 0`, the squared norm of `M⁻¹ x` weighted by
`‖det M‖` is the sum of the squared norms of `adj A x₁` and `adj D x₂`. -/
theorem norm_det_fromBlocks_mul_sum_norm_sq_inv_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    (A D : Matrix m m 𝕜) (hA : A.det ≠ 0) (hD : ‖D.det‖ = ‖A.det‖) (x : m ⊕ m → 𝕜) :
    ‖(fromBlocks A 0 0 D).det‖ * ∑ i, ‖((fromBlocks A 0 0 D)⁻¹ *ᵥ x) i‖ ^ 2 =
      ∑ i, ‖(A.adjugate *ᵥ (x ∘ Sum.inl)) i‖ ^ 2 +
        ∑ i, ‖(D.adjugate *ᵥ (x ∘ Sum.inr)) i‖ ^ 2 := by
  have hD0 : D.det ≠ 0 := fun h ↦ hA (norm_eq_zero.1 (by rw [← hD, h, norm_zero]))
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA)
  have hDu : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).2 (isUnit_iff_ne_zero.2 hD0)
  have hn : ‖A.det‖ ≠ 0 := norm_ne_zero_iff.2 hA
  have key : ∀ (E : Matrix m m 𝕜) (y : m → 𝕜),
      ∑ i, ‖(E⁻¹ *ᵥ y) i‖ ^ 2 = (‖E.det‖ ^ 2)⁻¹ * ∑ i, ‖(E.adjugate *ᵥ y) i‖ ^ 2 := by
    intro E y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      norm_mul, norm_inv, mul_pow, inv_pow]
  rw [inv_fromBlocks_zero₂₁_of_isUnit_iff A 0 D ⟨fun _ ↦ hDu, fun _ ↦ hAu⟩, Matrix.mul_zero,
    Matrix.zero_mul, neg_zero, det_fromBlocks_zero₂₁, norm_mul, Fintype.sum_sum_type]
  simp only [fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, zero_add]
  rw [key A, key D, hD, ← mul_add, ← mul_assoc, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hn),
    one_mul]

/-- The identity `Matrix.norm_det_fromBlocks_mul_sum_norm_sq_inv_mulVec` for a matrix which is
block diagonal after a reindexing `e : ι ≃ m ⊕ m`. -/
theorem norm_det_mul_sum_norm_sq_inv_mulVec_of_reindex_eq_fromBlocks {ι m : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype m] [DecidableEq m] (e : ι ≃ m ⊕ m) (B : Matrix ι ι 𝕜)
    (A D : Matrix m m 𝕜) (h : reindex e e B = fromBlocks A 0 0 D)
    (hA : A.det ≠ 0) (hD : ‖D.det‖ = ‖A.det‖) (x : ι → 𝕜) :
    ‖B.det‖ * ∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2 =
      ∑ i, ‖(A.adjugate *ᵥ ((x ∘ e.symm) ∘ Sum.inl)) i‖ ^ 2 +
        ∑ i, ‖(D.adjugate *ᵥ ((x ∘ e.symm) ∘ Sum.inr)) i‖ ^ 2 := by
  have hx : (x ∘ ⇑e.symm) ∘ ⇑e.symm.symm = x := funext fun a ↦ by simp
  have hv : (reindex e e B)⁻¹ *ᵥ (x ∘ ⇑e.symm) = (B⁻¹ *ᵥ x) ∘ ⇑e.symm := by
    rw [inv_reindex, reindex_apply, submatrix_mulVec_equiv, hx]
  have hs : ∑ i, ‖((B⁻¹ *ᵥ x) ∘ ⇑e.symm) i‖ ^ 2 = ∑ a, ‖(B⁻¹ *ᵥ x) a‖ ^ 2 :=
    Equiv.sum_comp e.symm fun a ↦ ‖(B⁻¹ *ᵥ x) a‖ ^ 2
  have h0 := norm_det_fromBlocks_mul_sum_norm_sq_inv_mulVec A D hA hD (x ∘ ⇑e.symm)
  rw [← h, det_reindex_self, hv, hs] at h0
  exact h0

/-- The right side of `Matrix.norm_det_mul_sum_norm_sq_inv_mulVec_of_reindex_eq_fromBlocks`,
with the diagonal blocks read off the reindexed matrix, is continuous in the matrix and the
vector. -/
theorem continuous_sum_norm_sq_adjugate_toBlocks_mulVec {ι m : Type*} [Fintype m]
    [DecidableEq m] (e : ι ≃ m ⊕ m) :
    Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦
      ∑ i, ‖((reindex e e p.1).toBlocks₁₁.adjugate *ᵥ ((p.2 ∘ e.symm) ∘ Sum.inl)) i‖ ^ 2 +
        ∑ i, ‖((reindex e e p.1).toBlocks₂₂.adjugate *ᵥ ((p.2 ∘ e.symm) ∘ Sum.inr)) i‖ ^ 2 := by
  have h1 : Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ (reindex e e p.1).toBlocks₁₁ :=
    continuous_matrix fun i j ↦ (continuous_fst.matrix_elem _ _ :
      Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ p.1 (e.symm (Sum.inl i)) (e.symm (Sum.inl j)))
  have h2 : Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ (reindex e e p.1).toBlocks₂₂ :=
    continuous_matrix fun i j ↦ (continuous_fst.matrix_elem _ _ :
      Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ p.1 (e.symm (Sum.inr i)) (e.symm (Sum.inr j)))
  have v1 : Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ (p.2 ∘ ⇑e.symm) ∘ Sum.inl :=
    continuous_pi fun i ↦ ((continuous_apply (e.symm (Sum.inl i))).comp continuous_snd :
      Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ p.2 (e.symm (Sum.inl i)))
  have v2 : Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ (p.2 ∘ ⇑e.symm) ∘ Sum.inr :=
    continuous_pi fun i ↦ ((continuous_apply (e.symm (Sum.inr i))).comp continuous_snd :
      Continuous fun p : Matrix ι ι 𝕜 × (ι → 𝕜) ↦ p.2 (e.symm (Sum.inr i)))
  exact (continuous_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp (h1.matrix_adjugate.matrix_mulVec v1)).norm.pow 2)).add
    (continuous_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp (h2.matrix_adjugate.matrix_mulVec v2)).norm.pow 2))

end Matrix

/-- info:
'Matrix.norm_det_fromBlocks_mul_sum_norm_sq_inv_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_det_fromBlocks_mul_sum_norm_sq_inv_mulVec

/-- info:
'Matrix.norm_det_mul_sum_norm_sq_inv_mulVec_of_reindex_eq_fromBlocks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_det_mul_sum_norm_sq_inv_mulVec_of_reindex_eq_fromBlocks

/-- info:
'Matrix.continuous_sum_norm_sq_adjugate_toBlocks_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.continuous_sum_norm_sq_adjugate_toBlocks_mulVec

open Matrix in
/-- A witness at non-constant data: `diag(A, Aᴴ)` over `ℂ` for an invertible non-normal `A`. -/
example (x : Fin 2 ⊕ Fin 2 → ℂ) :
    ‖(fromBlocks !![1, 2; 0, (1 : ℂ)] 0 0 (!![1, 2; 0, (1 : ℂ)])ᴴ).det‖ *
        ∑ i, ‖((fromBlocks !![1, 2; 0, (1 : ℂ)] 0 0 (!![1, 2; 0, (1 : ℂ)])ᴴ)⁻¹ *ᵥ x) i‖ ^ 2 =
      ∑ i, ‖((!![1, 2; 0, (1 : ℂ)]).adjugate *ᵥ (x ∘ Sum.inl)) i‖ ^ 2 +
        ∑ i, ‖(((!![1, 2; 0, (1 : ℂ)])ᴴ).adjugate *ᵥ (x ∘ Sum.inr)) i‖ ^ 2 :=
  norm_det_fromBlocks_mul_sum_norm_sq_inv_mulVec _ _
    (by rw [det_fin_two_of]; norm_num)
    (by rw [det_conjTranspose, norm_star]) x
