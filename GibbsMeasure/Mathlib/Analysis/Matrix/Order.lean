/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Order

/-!
# The square root of a nonnegative diagonal matrix

Under `open scoped MatrixOrder` every positive semidefinite matrix has Mathlib's square root
`CFC.sqrt` of the continuous functional calculus. For a diagonal matrix with nonnegative real
entries it is the diagonal of the square roots of the entries (`Matrix.sqrt_diagonal`), by the
uniqueness of the nonnegative square root (`CFC.sqrt_unique`) and `Matrix.posSemidef_diagonal_iff`.

Searched (2026-11-27): pinned Mathlib `d13f23b7` and Mathlib master `2e9cd836` (`sqrt_diagonal`,
`diagonal_sqrt`, `cfc_diagonal`: none); physlib `ebaacba3` has the general
`Matrix.cfc_diagonal` (`QuantumInfo/ForMathlib/Matrix.lean`), which the square root does not
need.
-/

@[expose] public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The square root of a nonnegative real diagonal matrix** is the diagonal of the square roots
of its entries. -/
theorem sqrt_diagonal {d : n → ℝ} (hd : 0 ≤ d) :
    CFC.sqrt (diagonal fun i ↦ (d i : 𝕜)) = diagonal fun i ↦ ((√(d i) : ℝ) : 𝕜) := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hd i)]
  · rw [nonneg_iff_posSemidef, posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.2 (Real.sqrt_nonneg _)

end Matrix

/-- info:
'Matrix.sqrt_diagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sqrt_diagonal
