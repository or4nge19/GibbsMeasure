/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessPart
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.SelfAdjointComplexify

/-!
# Real and complex traceless projections

Taking the self-adjoint part commutes with the existing traceless projections. On the
complex traceless subspace the real projection is a contraction. No new matrix space or
projection is introduced.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The trace commutes with taking the self-adjoint part. -/
theorem trace_selfAdjointPartL (x : Matrix n n ℂ) :
    ((selfAdjointPartL ℝ (Matrix n n ℂ) x : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = (x.trace.re : ℂ) := by
  change ((⅟2 : ℝ) • (x + star x)).trace = _
  rw [trace_smul, trace_add, Matrix.star_eq_conjTranspose, trace_conjTranspose]
  apply Complex.ext <;> simp
  ring

/-- The real traceless projection annihilates every complex scalar matrix. -/
theorem tracelessPart_selfAdjointPartL_smul_one (z : ℂ) :
    tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) (z • 1)) = 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  apply Subtype.ext
  have hre : ((selfAdjointPartL ℝ (Matrix n n ℂ) (z • 1) :
      selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = z.re • 1 := by
    change (⅟2 : ℝ) • (z • (1 : Matrix n n ℂ) + star (z • 1)) = _
    simp only [star_smul, star_one, ← add_smul]
    rw [← smul_assoc]
    have hcoef : (⅟2 : ℝ) • (z + star z) = (z.re : ℂ) := by
      apply Complex.ext <;> simp
      ring
    rw [hcoef, Complex.coe_smul]
  rw [coe_tracelessPart, hre, trace_smul, trace_one]
  simp [Complex.real_smul, Fintype.card_ne_zero]

/-- The real traceless projection is unchanged by the complex traceless projection. -/
theorem tracelessPart_selfAdjointPartL_tracelessPartCLM (x : Matrix n n ℂ) :
    tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) (tracelessPartCLM n x)) =
      tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) x) := by
  rw [tracelessPartCLM_apply, map_sub, map_sub,
    tracelessPart_selfAdjointPartL_smul_one, sub_zero]

/-- On traceless matrices the real traceless projection is a contraction. -/
theorem norm_tracelessPart_selfAdjointPartL_le_of_trace_eq_zero
    (x : Matrix n n ℂ) (hx : x.trace = 0) :
    ‖tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) x)‖ ≤ ‖x‖ := by
  change ‖(tracelessPart n _ : Matrix n n ℂ)‖ ≤ ‖x‖
  rw [coe_tracelessPart, trace_selfAdjointPartL, hx, Complex.zero_re,
    Complex.ofReal_zero, Complex.zero_re, zero_div, zero_smul, sub_zero]
  exact norm_coe_realPart_le x

end Matrix
