/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp
public import Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# The trace of the exponential of a real diagonal matrix

`Matrix.re_trace_expUnitary_smul_of_coe_eq_diagonal`: for a self-adjoint `B = diag v` with `v`
real, `Re tr exp (i r B) = ∑_k cos (r v_k)`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The real part of the trace of `exp (i r B)` for a real diagonal `B`** is `∑_k cos (r v_k)`. -/
theorem re_trace_expUnitary_smul_of_coe_eq_diagonal {B : selfAdjoint (Matrix m m ℂ)}
    {v : m → ℝ} (hB : (B : Matrix m m ℂ) = diagonal fun k ↦ (v k : ℂ)) (r : ℝ) :
    (trace ((selfAdjoint.expUnitary (r • B) : unitary (Matrix m m ℂ)) : Matrix m m ℂ)).re =
      ∑ k, Real.cos (r * v k) := by
  have h1 : ((r • B : selfAdjoint (Matrix m m ℂ)) : Matrix m m ℂ) =
      diagonal fun k ↦ ((r * v k : ℝ) : ℂ) := by
    rw [selfAdjoint.val_smul, hB]
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [selfAdjoint.expUnitary_coe, h1, exp_I_smul_diagonal_ofReal, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.I * ((r * v k : ℝ) : ℂ) = ((r * v k : ℝ) : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_ofReal_mul_I_re]

end Matrix

/-- info:
'Matrix.re_trace_expUnitary_smul_of_coe_eq_diagonal' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_trace_expUnitary_smul_of_coe_eq_diagonal
