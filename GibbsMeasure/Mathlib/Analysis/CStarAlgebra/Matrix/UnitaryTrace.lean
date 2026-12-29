/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The real part of the trace of a unitary near the identity

For a unitary matrix `W` of size `n`, `2 (n - Re tr W) = Re tr ((W - 1)ᴴ (W - 1))`
(`Matrix.UnitaryGroup.two_mul_card_sub_re_trace`), the squared Frobenius norm of `W - 1`, which is
at most `n ‖W - 1‖²` in the `L²` operator norm (`Matrix.re_trace_conjTranspose_mul_self_le`;
conversely `‖M‖² ≤ Re tr (Mᴴ M)`, `Matrix.l2_opNorm_sq_le_re_trace_conjTranspose_mul_self`).
Hence the Wilson energy `n - Re tr W` lies between `0` and `n ‖W - 1‖² / 2`
(`Matrix.UnitaryGroup.card_sub_re_trace_le`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The column sums of squares of a matrix are at most its squared `L²` operator norm. -/
theorem sum_norm_apply_sq_le_l2_opNorm_sq (M : Matrix n n 𝕜) (j : n) :
    ∑ i, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h := sum_norm_mulVec_sq_le M (Pi.single j 1)
  have hcol : ∀ k, (M *ᵥ Pi.single j 1) k = M k j := fun k ↦ by simp [mulVec_single]
  have hone : ∑ l, ‖(Pi.single j (1 : 𝕜) : n → 𝕜) l‖ ^ 2 = 1 := by
    simp [Pi.single_apply, apply_ite]
  simpa only [hcol, hone, mul_one] using h

omit [DecidableEq n] in
/-- The real part of `tr (Mᴴ M)` is the sum of the squared norms of the entries of `M`. -/
theorem re_trace_conjTranspose_mul_self (M : Matrix n n 𝕜) :
    RCLike.re (trace (Mᴴ * M)) = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- `Re tr (Mᴴ M) ≤ n ‖M‖²` in the `L²` operator norm. -/
theorem re_trace_conjTranspose_mul_self_le (M : Matrix n n 𝕜) :
    RCLike.re (trace (Mᴴ * M)) ≤ Fintype.card n * ‖M‖ ^ 2 := by
  rw [re_trace_conjTranspose_mul_self]
  calc ∑ j, ∑ i, ‖M i j‖ ^ 2 ≤ ∑ _j : n, ‖M‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ sum_norm_apply_sq_le_l2_opNorm_sq M j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The `L²` operator norm is at most the Frobenius norm**: `‖M‖² ≤ Re tr (Mᴴ M)`. -/
theorem l2_opNorm_sq_le_re_trace_conjTranspose_mul_self (M : Matrix n n 𝕜) :
    ‖M‖ ^ 2 ≤ RCLike.re (trace (Mᴴ * M)) := by
  have h0 : 0 ≤ RCLike.re (trace (Mᴴ * M)) := by
    rw [re_trace_conjTranspose_mul_self]
    positivity
  have h : ‖M‖ ≤ √(RCLike.re (trace (Mᴴ * M))) := by
    refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg _) fun v ↦ ?_
    rw [Real.sq_sqrt h0, re_trace_conjTranspose_mul_self, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖(M *ᵥ v) i‖ ≤ ∑ j, ‖M i j‖ * ‖v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  calc ‖M‖ ^ 2 ≤ √(RCLike.re (trace (Mᴴ * M))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h0

namespace UnitaryGroup

/-- For a unitary `W`, `2 (n - Re tr W) = Re tr ((W - 1)ᴴ (W - 1))`. -/
theorem two_mul_card_sub_re_trace (W : unitaryGroup n 𝕜) :
    2 * ((Fintype.card n : ℝ) - RCLike.re (trace (W : Matrix n n 𝕜))) =
      RCLike.re (trace (((W : Matrix n n 𝕜) - 1)ᴴ * ((W : Matrix n n 𝕜) - 1))) := by
  have hW : (W : Matrix n n 𝕜)ᴴ * (W : Matrix n n 𝕜) = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem W.2
  have h : ((W : Matrix n n 𝕜) - 1)ᴴ * ((W : Matrix n n 𝕜) - 1) =
      (1 - (W : Matrix n n 𝕜)ᴴ) + (1 - (W : Matrix n n 𝕜)) := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, mul_sub, hW]
    simp only [mul_one, one_mul]
    abel
  rw [h]
  simp only [trace_add, trace_sub, trace_one, trace_conjTranspose, map_add, map_sub,
    RCLike.star_def, RCLike.conj_re, RCLike.natCast_re]
  ring

/-- **The Wilson energy of a unitary near the identity**: `0 ≤ n - Re tr W ≤ n ‖W - 1‖² / 2` in
the `L²` operator norm. -/
theorem card_sub_re_trace_le (W : unitaryGroup n 𝕜) :
    (Fintype.card n : ℝ) - RCLike.re (trace (W : Matrix n n 𝕜)) ≤
      Fintype.card n * ‖(W : Matrix n n 𝕜) - 1‖ ^ 2 / 2 := by
  have h := two_mul_card_sub_re_trace W
  have h' := re_trace_conjTranspose_mul_self_le ((W : Matrix n n 𝕜) - 1)
  linarith

end UnitaryGroup

end Matrix
