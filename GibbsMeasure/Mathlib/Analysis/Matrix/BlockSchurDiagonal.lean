/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest
public import GibbsMeasure.Mathlib.Analysis.Matrix.SingletonBlock

/-!
# The block Schur norm of a diagonal matrix

For the `ℓ²` operator norm on `Matrix n n 𝕜` (scope `Matrix.Norms.L2Operator`) and a block map
`p : n → Y`, the blocks of a diagonal matrix `diagonal d` off the diagonal of `Y` vanish and its
diagonal blocks are diagonal:

* `Matrix.l2_blockSchurNorm_diagonal_le`: `𝒩_w(diagonal d) ≤ c` if every `‖d a‖ ≤ c` and the weight
  is at most one on the diagonal (`Matrix.l2_blockSchurNorm_one_le` is the case `d = 1`, `c = 1`);
* `Matrix.norm_le_l2_blockSchurNorm_diagonal`: `‖d‖ ≤ 𝒩_w(diagonal d)` for weights at least one
  (`Matrix.l2_opNorm_le_blockSchurNorm`, `Matrix.l2_opNorm_diagonal`);
* `Matrix.l2_blockSchurNorm_diagonal_single`: `𝒩_w(diagonal (Pi.single b v)) = ‖v‖`, and
  `Matrix.diagonal_mul_diagonal_single_mul_diagonal` (its rescaling by a diagonal `S`);
* `Matrix.l2_blockSchurNorm_le_sum_mul_norm`: `𝒩_w(A) ≤ ∑_{a, b} w(p a, q b) ‖A a b‖` (the
  weighted entrywise `ℓ¹` bound), and `Matrix.l2_blockSchurNorm_single_le`:
  `𝒩_w(single a b v) ≤ w(p a, q b) ‖v‖` for a matrix with one entry on or off the diagonal.

Together they give the block Schur norm of a perturbation supported on one index: a nonzero
`diagonal (Pi.single b v)` has `𝒩_w = ‖v‖` for an exponential weight of a distance.
-/

@[expose] public section

open Finset
open scoped NNReal Matrix.Norms.L2Operator

namespace Matrix

variable {Y n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype Y] [DecidableEq Y] [RCLike 𝕜]

/-- **The `ℓ²` block Schur norm of a diagonal matrix** is at most a bound `c` of its entries, for
weights at most one on the diagonal: the blocks of `diagonal d` off the diagonal vanish and a
diagonal block is the diagonal matrix of the entries in its fibre. -/
theorem l2_blockSchurNorm_diagonal_le {w : Y → Y → ℝ≥0} (hw : ∀ y, w y y ≤ 1) (p : n → Y)
    {d : n → 𝕜} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ a, ‖d a‖ ≤ c) :
    (blockSchurNorm w p p (diagonal d) : ℝ) ≤ c := by
  have hblock (y y' : Y) :
      blockNorm p p (diagonal d) y y' ≤ if y = y' then c else 0 := by
    have he : blockIndicator p p (diagonal d) y y' =
        diagonal fun a ↦ if p a = y ∧ p a = y' then d a else 0 := by
      ext a b
      rw [blockIndicator_apply, diagonal_apply, diagonal_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [blockNorm, he, l2_opNorm_diagonal]
    split_ifs with hyy
    · refine (pi_norm_le_iff_of_nonneg hc).2 fun a ↦ ?_
      split_ifs
      · exact hd a
      · rw [norm_zero]
        exact hc
    · refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun a ↦ ?_
      rw [ite_eq_right fun h : p a = y ∧ p a = y' ↦ hyy (h.1.symm.trans h.2), norm_zero]
  have hterm (y y' : Y) :
      (w y y' : ℝ) * blockNorm p p (diagonal d) y y' ≤ if y = y' then c else 0 := by
    refine (mul_le_mul_of_nonneg_left (hblock y y') (NNReal.coe_nonneg _)).trans ?_
    split_ifs with hyy
    · subst hyy
      exact mul_le_of_le_one_left hc (by exact_mod_cast hw y)
    · rw [mul_zero]
  refine l2_blockSchurNorm_le_of_sum_mul_le hc (fun y ↦ ?_) fun y' ↦ ?_
  · refine (sum_le_sum fun y' _ ↦ hterm y y').trans ?_
    rw [sum_ite_eq]
    simp
  · refine (sum_le_sum fun y _ ↦ hterm y y').trans ?_
    rw [sum_ite_eq']
    simp

/-- **A diagonal matrix's entries are below its block Schur norm** for weights at least one:
`‖d‖ = ‖diagonal d‖ ≤ 𝒩_w(diagonal d)`. -/
theorem norm_le_l2_blockSchurNorm_diagonal {w : Y → Y → ℝ≥0} (hw : ∀ y y', 1 ≤ w y y')
    (p : n → Y) (d : n → 𝕜) : ‖d‖ ≤ blockSchurNorm w p p (diagonal d) := by
  rw [← l2_opNorm_diagonal]
  exact l2_opNorm_le_blockSchurNorm hw p p (diagonal d)

/-- **The block Schur norm of a matrix with one diagonal entry** is the norm of that entry, for
weights at least one that equal one on the diagonal: `𝒩_w(diagonal (Pi.single b v)) = ‖v‖`. -/
theorem l2_blockSchurNorm_diagonal_single {w : Y → Y → ℝ≥0} (hw₁ : ∀ y, w y y ≤ 1)
    (hw : ∀ y y', 1 ≤ w y y') (p : n → Y) (b : n) (v : 𝕜) :
    (blockSchurNorm w p p (diagonal (Pi.single b v)) : ℝ) = ‖v‖ := by
  refine le_antisymm (l2_blockSchurNorm_diagonal_le hw₁ p (norm_nonneg v) fun a ↦ ?_) ?_
  · rw [Pi.single_apply]
    split_ifs
    · subst_vars
      exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg v
  · have h := norm_le_l2_blockSchurNorm_diagonal hw p (Pi.single b v)
    rwa [Pi.norm_single] at h

/-- **Rescaling a matrix with one diagonal entry by a diagonal**:
`diagonal s * diagonal (Pi.single b c) * diagonal s = diagonal (Pi.single b (s b * c * s b))`. -/
theorem diagonal_mul_diagonal_single_mul_diagonal (s : n → 𝕜) (b : n) (c : 𝕜) :
    diagonal s * diagonal (Pi.single b c) * diagonal s =
      diagonal (Pi.single b (s b * c * s b)) := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext a
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h
    rfl
  · rw [mul_zero, zero_mul]

/-- **The `ℓ²` block Schur norm is at most the weighted entrywise `ℓ¹` norm**:
`𝒩_w(A) ≤ ∑_{a, b} w(p a, q b) ‖A a b‖`. A block is at most the sum of its entries
(`Matrix.l2_blockNorm_le_sum_norm`), and every weighted block row and column of `w |A|` is a
part of the double sum. -/
theorem l2_blockSchurNorm_le_sum_mul_norm (w : Y → Y → ℝ≥0) (p q : n → Y) (A : Matrix n n 𝕜) :
    (blockSchurNorm w p q A : ℝ) ≤ ∑ a, ∑ b, (w (p a) (q b) : ℝ) * ‖A a b‖ := by
  have hblk : ∀ y y', (w y y' : ℝ) * blockNorm p q A y y' ≤
      ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ b ∈ univ.filter (fun b ↦ q b = y'),
        (w (p a) (q b) : ℝ) * ‖A a b‖ := by
    intro y y'
    refine (mul_le_mul_of_nonneg_left (l2_blockNorm_le_sum_norm A p q y y')
      (NNReal.coe_nonneg _)).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
  have h0 : 0 ≤ ∑ a, ∑ b, (w (p a) (q b) : ℝ) * ‖A a b‖ := by positivity
  have hle : ∀ (s : Finset n) (a : n), ∑ b ∈ s, (w (p a) (q b) : ℝ) * ‖A a b‖ ≤
      ∑ b, (w (p a) (q b) : ℝ) * ‖A a b‖ := fun s a ↦
    sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ ↦ by positivity
  refine l2_blockSchurNorm_le_of_sum_mul_le h0 (fun y ↦ ?_) fun y' ↦ ?_
  · calc ∑ y', (w y y' : ℝ) * blockNorm p q A y y'
        ≤ ∑ y', ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ b ∈ univ.filter (fun b ↦ q b = y'),
            (w (p a) (q b) : ℝ) * ‖A a b‖ := sum_le_sum fun y' _ ↦ hblk y y'
      _ = ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ b, (w (p a) (q b) : ℝ) * ‖A a b‖ :=
          sum_comm.trans (sum_congr rfl fun a _ ↦ sum_fiberwise univ q _)
      _ ≤ ∑ a, ∑ b, (w (p a) (q b) : ℝ) * ‖A a b‖ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
  · calc ∑ y, (w y y' : ℝ) * blockNorm p q A y y'
        ≤ ∑ y, ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ b ∈ univ.filter (fun b ↦ q b = y'),
            (w (p a) (q b) : ℝ) * ‖A a b‖ := sum_le_sum fun y _ ↦ hblk y y'
      _ = ∑ a, ∑ b ∈ univ.filter (fun b ↦ q b = y'), (w (p a) (q b) : ℝ) * ‖A a b‖ :=
          sum_fiberwise univ p _
      _ ≤ ∑ a, ∑ b, (w (p a) (q b) : ℝ) * ‖A a b‖ := sum_le_sum fun a _ ↦ hle _ a

/-- **The block Schur norm of a matrix with one entry** is at most the norm of that entry times
the weight between the blocks of its row and of its column:
`𝒩_w(single a b v) ≤ w(p a, q b) ‖v‖` (the off-diagonal analogue of
`Matrix.l2_blockSchurNorm_diagonal_single`; no condition on the weight). -/
theorem l2_blockSchurNorm_single_le (w : Y → Y → ℝ≥0) (p q : n → Y) (a b : n) (v : 𝕜) :
    (blockSchurNorm w p q (single a b v) : ℝ) ≤ (w (p a) (q b) : ℝ) * ‖v‖ := by
  have hrow : ∀ a' ∈ (univ : Finset n), a' ≠ a →
      ∑ b', (w (p a') (q b') : ℝ) * ‖single a b v a' b'‖ = 0 := fun a' _ ha' ↦
    sum_eq_zero fun b' _ ↦ by
      rw [single_apply_of_row_ne (Ne.symm ha') b b' v, norm_zero, mul_zero]
  have hcol : ∀ b' ∈ (univ : Finset n), b' ≠ b →
      (w (p a) (q b') : ℝ) * ‖single a b v a b'‖ = 0 := fun b' _ hb' ↦ by
    rw [single_apply_of_col_ne a a (Ne.symm hb') v, norm_zero, mul_zero]
  refine (l2_blockSchurNorm_le_sum_mul_norm w p q _).trans (le_of_eq ?_)
  rw [sum_eq_single_of_mem a (mem_univ a) hrow, sum_eq_single_of_mem b (mem_univ b) hcol,
    single_apply_same]

end Matrix

/-- info:
'Matrix.l2_blockSchurNorm_diagonal_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.l2_blockSchurNorm_diagonal_le

/-- info:
'Matrix.norm_le_l2_blockSchurNorm_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_le_l2_blockSchurNorm_diagonal

/-- info:
'Matrix.l2_blockSchurNorm_diagonal_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.l2_blockSchurNorm_diagonal_single

/-- info:
'Matrix.diagonal_mul_diagonal_single_mul_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.diagonal_mul_diagonal_single_mul_diagonal

/-- info:
'Matrix.l2_blockSchurNorm_le_sum_mul_norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.l2_blockSchurNorm_le_sum_mul_norm

/-- info:
'Matrix.l2_blockSchurNorm_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.l2_blockSchurNorm_single_le
