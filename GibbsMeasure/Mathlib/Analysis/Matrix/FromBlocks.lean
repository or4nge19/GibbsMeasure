/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The `L²` operator norm of off-diagonal blocks

A map `B : 𝒞 → 𝒳` placed in the lower-left block of the direct sum `𝒞 ⊕ 𝒳` keeps its `L²`
operator norm: `‖[[0, 0], [B, 0]]‖ = ‖B‖` (`Matrix.l2_opNorm_fromBlocks_zero_zero_zero`), and
likewise in the upper-right block (`Matrix.l2_opNorm_fromBlocks_zero_zero_zero'`). This is the
square encoding of maps between different fibres in the truncated magnetic calculus, with
constant `1` in both directions. `Matrix.l2_opNorm_col_le`: a column has at most its Euclidean
length as operator norm; `Matrix.l2_opNorm_single_le`: `‖single i j c‖ ≤ ‖c‖`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-- **A map between the summands, embedded in the direct sum**, has the `L²` operator norm of the
map: `‖[[0, 0], [B, 0]]‖ = ‖B‖` for `B : 𝒞 → 𝒳` on `𝒞 ⊕ 𝒳`. -/
theorem l2_opNorm_fromBlocks_zero_zero_zero (B : Matrix m n 𝕜) :
    ‖fromBlocks (0 : Matrix n n 𝕜) (0 : Matrix n m 𝕜) B (0 : Matrix m m 𝕜)‖ = ‖B‖ := by
  refine le_antisymm (l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg B) fun v ↦ ?_) ?_
  · have h := sum_norm_mulVec_sq_le B (v ∘ Sum.inl)
    rw [fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, Pi.zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
    have h0 : 0 ≤ ‖B‖ ^ 2 * ∑ j, ‖v (Sum.inr j)‖ ^ 2 := by positivity
    simp only [Function.comp_apply] at h
    linarith [mul_add (‖B‖ ^ 2) (∑ i, ‖v (Sum.inl i)‖ ^ 2) (∑ j, ‖v (Sum.inr j)‖ ^ 2)]
  · have h := l2_opNorm_submatrix_le
      (fromBlocks (0 : Matrix n n 𝕜) (0 : Matrix n m 𝕜) B (0 : Matrix m m 𝕜))
      Sum.inr_injective Sum.inl_injective
    have e : (fromBlocks (0 : Matrix n n 𝕜) (0 : Matrix n m 𝕜) B
        (0 : Matrix m m 𝕜)).submatrix Sum.inr Sum.inl = B := by
      ext i j
      simp
    rwa [e] at h

/-- The adjoint embedding: `‖[[0, C], [0, 0]]‖ = ‖C‖` for `C : 𝒳 → 𝒞` on `𝒞 ⊕ 𝒳`. -/
theorem l2_opNorm_fromBlocks_zero_zero_zero' (C : Matrix n m 𝕜) :
    ‖fromBlocks (0 : Matrix n n 𝕜) C (0 : Matrix m n 𝕜) (0 : Matrix m m 𝕜)‖ = ‖C‖ := by
  have e : fromBlocks (0 : Matrix n n 𝕜) C (0 : Matrix m n 𝕜) (0 : Matrix m m 𝕜) =
      (fromBlocks (0 : Matrix n n 𝕜) (0 : Matrix n m 𝕜) Cᴴ (0 : Matrix m m 𝕜))ᴴ := by
    rw [fromBlocks_conjTranspose]
    simp
  rw [e, l2_opNorm_conjTranspose, l2_opNorm_fromBlocks_zero_zero_zero, l2_opNorm_conjTranspose]

omit [DecidableEq m] in
/-- **A column has at most its Euclidean length as operator norm**:
`‖B‖ ≤ (∑_i ‖B_i‖²)^{1/2}` for `B : 𝕜 → 𝕜^m`. -/
theorem l2_opNorm_col_le (B : Matrix m Unit 𝕜) :
    ‖B‖ ≤ Real.sqrt (∑ i, ‖B i ()‖ ^ 2) := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
  simp only [mulVec, dotProduct, Fintype.univ_unit, Finset.sum_singleton, norm_mul, mul_pow,
    ← Finset.sum_mul]
  rfl

/-- **A single-entry matrix** has at most the norm of its entry as `L²` operator norm. -/
theorem l2_opNorm_single_le (i : m) (j : n) (c : 𝕜) : ‖single i j c‖ ≤ ‖c‖ := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg c) fun v ↦ ?_
  have e (r : m) : (single i j c *ᵥ v) r = if r = i then c * v j else 0 := by
    simp only [mulVec, dotProduct, single_apply]
    by_cases hr : r = i
    · simp [hr]
    · simp [hr, Ne.symm hr]
  simp only [e]
  rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr]) (by simp)]
  simp only [↓reduceIte, norm_mul, mul_pow]
  gcongr
  exact Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2) (fun k _ ↦ by positivity)
    (Finset.mem_univ j)

end Matrix
