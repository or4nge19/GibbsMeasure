/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant

/-!
# Pointwise decay from an exponentially weighted block-majorant norm

A bound `𝒩_w(A) ≤ K` on the block majorant norm (the weighted Schur norm of the block majorant
`|A|(y, y')`) with the exponential weight `w(y, y') = e^{a d(y, y')}` gives the pointwise block
decay `|A|(y, y') ≤ K e^{-a d(y, y')}`: one entry of one weighted row.

* `Matrix.blockMajorant_le_of_blockMajorantNorm_expWeight_le`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped NNReal

namespace Matrix

variable {Y m n R : Type*} [Fintype Y] [DecidableEq Y] [Fintype m] [Fintype n]
  [SeminormedAddCommGroup R]

/-- **Pointwise decay from the exponentially weighted block-majorant norm**: if
`𝒩_{e^{a d}}(A) ≤ K`, then `|A|(y, y') ≤ K e^{-a d(y, y')}` for all blocks `y`, `y'`. -/
theorem blockMajorant_le_of_blockMajorantNorm_expWeight_le {p : m → Y} {q : n → Y}
    {A : Matrix m n R} {a K : ℝ} {d : Y → Y → ℝ}
    (h : (blockMajorantNorm (expWeight a d) p q A : ℝ) ≤ K) (y y' : Y) :
    blockMajorant p q A y y' ≤ K * Real.exp (-(a * d y y')) := by
  have hrow := sum_le_weightedRowNorm (w := expWeight a d) (A := of (blockMajorant p q A)) y
  have hone : expWeight a d y y' * ‖(of (blockMajorant p q A)) y y'‖₊ ≤
      ∑ j, expWeight a d y j * ‖(of (blockMajorant p q A)) y j‖₊ :=
    Finset.single_le_sum (f := fun j ↦ expWeight a d y j * ‖(of (blockMajorant p q A)) y j‖₊)
      (fun _ _ ↦ zero_le) (Finset.mem_univ y')
  have hle : expWeight a d y y' * ‖(of (blockMajorant p q A)) y y'‖₊ ≤
      blockMajorantNorm (expWeight a d) p q A :=
    (hone.trans hrow).trans (le_max_left _ _)
  have hR := NNReal.coe_le_coe.2 hle
  rw [NNReal.coe_mul, coe_expWeight, coe_nnnorm, of_apply,
    Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)] at hR
  calc blockMajorant p q A y y'
      = Real.exp (-(a * d y y')) * (Real.exp (a * d y y') * blockMajorant p q A y y') := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(a * d y y')) * K :=
        mul_le_mul_of_nonneg_left (hR.trans h) (Real.exp_pos _).le
    _ = K * Real.exp (-(a * d y y')) := mul_comm _ _

end Matrix
