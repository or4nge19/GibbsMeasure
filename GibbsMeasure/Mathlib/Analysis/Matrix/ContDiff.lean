/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Matrix.Basis

/-!
# Smoothness of matrix-valued functions from their entries

`Matrix.contDiff_of_apply`: a function into the square complex matrices, with the `L²` operator
norm, is `C^m` when its entries are: it is the finite sum `∑_{i,j} f_{ij} • E_{ij}`.
-/

@[expose] public section

open scoped ContDiff Matrix.Norms.L2Operator

namespace Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- A matrix-valued function is smooth when its entries are. -/
theorem contDiff_of_apply {f : E → Matrix n n ℂ} {m : WithTop ℕ∞}
    (h : ∀ i j, ContDiff ℝ m fun x ↦ f x i j) : ContDiff ℝ m f := by
  have e : f = fun x ↦ ∑ i, ∑ j, f x i j • Matrix.single i j (1 : ℂ) := by
    funext x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f x)]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (h i j).smul contDiff_const

end Matrix
