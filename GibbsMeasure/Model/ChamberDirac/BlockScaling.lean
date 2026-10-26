/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperator
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Simultaneous scaling of the fine operator and the block penalty

Scaling both inputs scales the fine and coarse operators by the same factor and the propagator
by its inverse. The field map is invariant. These identities hold without invertibility
assumptions on the matrices, so they apply before establishing an analytic inverse estimate.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ) (b c : ℝ)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The fine operator is homogeneous when its free part and block penalty scale together. -/
theorem terminalFineMaps_smul :
    terminalFineMaps ((c : ℂ) • R) Q Q' (c * b) = (c : ℂ) • terminalFineMaps R Q Q' b := by
  simp only [terminalFineMaps, Complex.ofReal_mul, smul_add, smul_smul]

omit [DecidableEq κ] in
/-- Simultaneous scaling of the free operator and penalty inversely scales the propagator. -/
theorem terminalPropagatorMaps_smul :
    terminalPropagatorMaps ((c : ℂ) • R) Q Q' (c * b) =
      (c : ℂ)⁻¹ • terminalPropagatorMaps R Q Q' b := by
  rw [terminalPropagatorMaps, terminalFineMaps_smul, Matrix.nonsing_inv_smul,
    terminalPropagatorMaps]

omit [DecidableEq κ] in
/-- The reconstruction field is unchanged by nonzero simultaneous scaling. -/
theorem terminalFieldMaps_smul (hc : c ≠ 0) :
    terminalFieldMaps ((c : ℂ) • R) Q Q' (c * b) = terminalFieldMaps R Q Q' b := by
  simp only [terminalFieldMaps, terminalPropagatorMaps_smul, Matrix.smul_mul,
    Complex.ofReal_mul, smul_smul]
  rw [mul_right_comm, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc), one_mul]

/-- The coarse operator has the same scale as the fine operator. -/
theorem terminalCoarseMaps_smul (hc : c ≠ 0) :
    terminalCoarseMaps ((c : ℂ) • R) Q Q' (c * b) = (c : ℂ) • terminalCoarseMaps R Q Q' b := by
  simp only [terminalCoarseMaps, terminalFieldMaps_smul R Q Q' b c hc,
    Complex.ofReal_mul, smul_sub, smul_smul]

end ChamberDirac
