/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Charpoly.Cofactor
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Principal minors of a Laplacian and the product of its nonzero eigenvalues

For a Hermitian matrix `A` whose rows sum to zero, with eigenvalues `λⱼ` and a zero eigenvalue
`λ_k = 0`, every principal minor of size `n - 1` equals `n⁻¹ ∏_{j ≠ k} λⱼ`
(`Matrix.IsHermitian.card_mul_det_submatrix_compl_eq_prod`): when `0` is a simple eigenvalue, this is
the reduced determinant `det′ A / n`. For a graph Laplacian it reads
`n · det L_{V∖v} = ∏_{j ≠ k} λⱼ(L)` (`SimpleGraph.card_mul_det_lapMatrix_submatrix_compl_eq_prod`);
for the scalar Laplacian `S = dᵀd` of a torus it is the Gram determinant of the exact cochains
`d1_c`, `c ≠ 0`: `det ⟨d1_c, d1_{c'}⟩ = det′Δ₀ / V`.
-/

@[expose] public section

open Finset Polynomial

namespace Matrix.IsHermitian

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}

/-- **Principal minors and the reduced determinant**: for a Hermitian `A` with vanishing row sums
and a zero eigenvalue `λ_k`, `n · det A_{∖i} = ∏_{j ≠ k} λⱼ` for every index `i`. -/
theorem card_mul_det_submatrix_compl_eq_prod (hA : A.IsHermitian) (hrow : ∀ i, ∑ j, A i j = 0)
    (i : n) {k : n} (hk : hA.eigenvalues k = 0) :
    (Fintype.card n : 𝕜) * (A.submatrix (Subtype.val : ({i}ᶜ : Finset n) → n) Subtype.val).det =
      ∏ j ∈ univ.erase k, (hA.eigenvalues j : 𝕜) := by
  have hcol : ∀ j, ∑ i, A i j = 0 := fun j ↦ by
    have : ∑ i, A i j = star (∑ i, A j i) := by
      rw [star_sum]
      exact sum_congr rfl fun i _ ↦ (hA.apply i j).symm
    rw [this, hrow j, star_zero]
  have h1 := charpoly_coeff_one_eq_card_mul_det_submatrix_compl hrow hcol i
  rw [hA.charpoly_eq, ← mul_prod_erase _ _ (mem_univ k), hk, RCLike.ofReal_zero, map_zero,
    sub_zero, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod] at h1
  simp only [eval_sub, eval_X, eval_C, zero_sub, prod_neg, card_erase_of_mem (mem_univ k),
    card_univ] at h1
  have hs : ((-1 : 𝕜) ^ (Fintype.card n - 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc (Fintype.card n : 𝕜) * _ = (-1) ^ (Fintype.card n - 1) *
        ((-1) ^ (Fintype.card n - 1) * Fintype.card n *
          (A.submatrix (Subtype.val : ({i}ᶜ : Finset n) → n) Subtype.val).det) := by
        rw [← mul_assoc, ← mul_assoc, ← sq, hs, one_mul]
    _ = _ := by rw [← h1, ← mul_assoc, ← sq, hs, one_mul]

end Matrix.IsHermitian

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The matrix-tree determinant identity** for a graph Laplacian: deleting any vertex `v`,
`|V| · det L_{V∖v} = ∏_{j ≠ k} λⱼ(L)`, `λ_k = 0`. -/
theorem card_mul_det_lapMatrix_submatrix_compl_eq_prod (v : V) {k : V}
    (hk : (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues k = 0) :
    (Fintype.card V : ℝ) *
        ((G.lapMatrix ℝ).submatrix (Subtype.val : ({v}ᶜ : Finset V) → V) Subtype.val).det =
      ∏ j ∈ univ.erase k, (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues j := by
  have hrow : ∀ i, ∑ j, G.lapMatrix ℝ i j = 0 := fun i ↦ by
    have h := congrFun (G.lapMatrix_mulVec_one_eq_zero (R := ℝ)) i
    simpa [Matrix.mulVec, dotProduct] using h
  simpa using (G.isHermitian_lapMatrix (R := ℝ)).card_mul_det_submatrix_compl_eq_prod hrow v hk

end SimpleGraph
