/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Matrix.Block

/-!
# Block-diagonal matrix multiplication on vectors

Each output block depends only on the corresponding input block.
-/

@[expose] public section

namespace Matrix

/-- Multiplication by a block-diagonal matrix acts separately on each block. -/
theorem blockDiagonal_mulVec_apply {R r c o : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype c] [Fintype o] [DecidableEq o]
    (A : o → Matrix r c R) (v : c × o → R) (i : r) (k : o) :
    (blockDiagonal A *ᵥ v) (i, k) = (A k *ᵥ fun j ↦ v (j, k)) i := by
  simp [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

end Matrix
