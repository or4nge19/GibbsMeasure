/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lie's trace formula for the exponential of the C⋆-algebra of matrices

Under `Matrix.Norms.L2Operator` the matrices `Matrix n n ℂ` form a C⋆-algebra
(`Matrix.instCStarAlgebra`), and lemmas about C⋆-algebras state the exponential `NormedSpace.exp`
with the ring and the topology of that structure. Mathlib replaces the topology of the `L²`
operator norm by the product topology (`Matrix.instL2OpMetricSpace`), so this exponential is the
matrix exponential, but a rewrite with `Matrix.det_exp` does not see through the instances.
`Matrix.det_exp_l2Op` states Lie's trace formula `det (exp A) = exp (tr A)` with the instances of
the `L²` operator norm, so that it applies to the exponentials of the C⋆-algebra lemmas.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lie's trace formula for the exponential of the C⋆-algebra of matrices**: with the ring and
the topology of the `L²` operator norm, `det (exp A) = exp (tr A)` (`Matrix.det_exp`). -/
theorem det_exp_l2Op (A : Matrix n n ℂ) :
    (@NormedSpace.exp (Matrix n n ℂ) NormedRing.toRing UniformSpace.toTopologicalSpace
      IsTopologicalRing.mk A).det = Complex.exp A.trace :=
  (Matrix.det_exp A).trans (by rw [Complex.exp_eq_exp_ℂ])

end Matrix
