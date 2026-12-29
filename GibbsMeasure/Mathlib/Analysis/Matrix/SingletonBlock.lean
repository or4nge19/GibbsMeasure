/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest
public import GibbsMeasure.Mathlib.Analysis.Matrix.FromBlocks

/-!
# Norms of singleton matrix blocks

Injective row and column labels make each nonempty block a single entry.
Its operator norm is the norm of that entry. In particular this identifies
colour-free block norms with scalar coefficients after a Kronecker transfer.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m n Y : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] [DecidableEq Y]

/-- The operator norm of a matrix with one entry is the norm of that entry. -/
theorem l2_opNorm_single (i : m) (j : n) (c : 𝕜) : ‖single i j c‖ = ‖c‖ := by
  refine le_antisymm (l2_opNorm_single_le i j c) ?_
  simpa using norm_apply_le_l2_opNorm (single i j c) i j

omit [DecidableEq m] in
/-- Injective labels make a nonempty matrix block a single entry. -/
theorem l2_blockNorm_eq_norm_apply_of_injective (A : Matrix m n 𝕜)
    {p : m → Y} {q : n → Y} (hp : Function.Injective p) (hq : Function.Injective q)
    (i : m) (j : n) : blockNorm p q A (p i) (q j) = ‖A i j‖ := by
  classical
  have h : blockIndicator p q A (p i) (q j) = single i j (A i j) := by
    ext x y
    simp only [blockIndicator_apply, single_apply, hp.eq_iff, hq.eq_iff]
    by_cases hx : x = i
    · subst x
      by_cases hy : y = j
      · subst y
        simp
      · simp [hy, Ne.symm hy]
    · simp [hx, Ne.symm hx]
  rw [blockNorm, h, l2_opNorm_single]


omit [DecidableEq m] in
/-- A block's operator norm is bounded by the sum of the norms of its entries. -/
theorem l2_blockNorm_le_sum_norm (A : Matrix m n 𝕜) (p : m → Y) (q : n → Y) (y y' : Y) :
    blockNorm p q A y y' ≤
      ∑ i ∈ Finset.univ.filter (fun i ↦ p i = y),
        ∑ j ∈ Finset.univ.filter (fun j ↦ q j = y'), ‖A i j‖ := by
  classical
  calc
    _ = ‖∑ i, ∑ j, single i j (blockIndicator p q A y y' i j)‖ := by
      rw [← matrix_eq_sum_single]
      rfl
    _ ≤ ∑ i, ∑ j, ‖single i j (blockIndicator p q A y y' i j)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ = _ := by
      simp only [l2_opNorm_single, blockIndicator_apply, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i = y <;> simp [hi, apply_ite norm]

end Matrix
