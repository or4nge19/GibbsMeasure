/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Fine and coarse terminal block operators

This file owns the algebraic terminal operators of [TP1, §6] (`TPM1.tex`, lines 2026--2250).
For a fine operator `R`, normalized block average `Q`, and penalty `b`, it defines

* `terminalFine = R + b QᴴQ` (`F_*`),
* `terminalPropagator = terminalFine⁻¹` (`S_*`),
* `terminalField = b S_* Qᴴ` (`H_*`), and
* `terminalCoarse = b - b² Q S_* Qᴴ` (`D_*`).

The main theorem is the exact covariance identity
`terminalCoarse⁻¹ = b⁻¹ + Q R⁻¹ Qᴴ`, together with its `L²` operator-norm bound.  It
extends `BlockPenalty.blockPenaltyDirac` from the free chamber operator to an arbitrary
interacting fine operator; no additional carrier or invertibility proof is stored in the
definitions.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The terminal fine operator `F_* = R + b QᴴQ`. -/
def terminalFine (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (b : ℝ) : Matrix ι ι ℂ :=
  R + (b : ℂ) • (Qᴴ * Q)

/-- The terminal fine propagator `S_* = F_*⁻¹`. -/
def terminalPropagator (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (b : ℝ) : Matrix ι ι ℂ :=
  (terminalFine R Q b)⁻¹

/-- The terminal blocked field `H_* = b S_* Qᴴ`. -/
def terminalField (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (b : ℝ) : Matrix ι κ ℂ :=
  (b : ℂ) • (terminalPropagator R Q b * Qᴴ)

/-- The terminal coarse operator `D_* = b - b Q H_*`. -/
def terminalCoarse (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (b : ℝ) : Matrix κ κ ℂ :=
  (b : ℂ) • 1 - (b : ℂ) • (Q * terminalField R Q b)

theorem terminalCoarse_eq (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (b : ℝ) :
    terminalCoarse R Q b = (b : ℂ) • 1 -
      (b : ℂ) ^ 2 • (Q * (terminalFine R Q b)⁻¹ * Qᴴ) := by
  simp only [terminalCoarse, terminalField, terminalPropagator, Matrix.mul_smul,
    smul_smul, sq, Matrix.mul_assoc]

/-- **Terminal covariance identity** ([TP1, equation at lines 2247--2250]):
`D_*⁻¹ = b⁻¹ + Q R⁻¹ Qᴴ`. -/
theorem inv_terminalCoarse {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ} {b : ℝ} (hb : 0 < b)
    (hR : IsUnit R.det) (hF : IsUnit (terminalFine R Q b).det) :
    (terminalCoarse R Q b)⁻¹ =
      ((b : ℂ)⁻¹ • 1 : Matrix κ κ ℂ) + Q * R⁻¹ * Qᴴ := by
  rw [terminalCoarse_eq]
  exact Matrix.coarse_inv_eq (Complex.ofReal_ne_zero.2 hb.ne') hR hF

/-- The terminal coarse covariance has the paper's volume-independent `L²` bound whenever the
block average and its reverse are contractions and `‖R⁻¹‖ ≤ μ⁻¹`. -/
theorem norm_inv_terminalCoarse_le {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ} {b μ : ℝ}
    (hb : 0 < b) (hμ : 0 < μ) (hR : IsUnit R.det) (hF : IsUnit (terminalFine R Q b).det)
    (hQ : ‖Q‖ ≤ 1) (hQ' : ‖Qᴴ‖ ≤ 1) (hRinv : ‖R⁻¹‖ ≤ μ⁻¹) :
    ‖(terminalCoarse R Q b)⁻¹‖ ≤ b⁻¹ + μ⁻¹ := by
  rw [inv_terminalCoarse hb hR hF]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_of_le_one_right (inv_nonneg.2 hb.le) Matrix.l2_opNorm_one_le
  · calc
      ‖Q * R⁻¹ * Qᴴ‖ ≤ ‖Q * R⁻¹‖ * ‖Qᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Q‖ * ‖R⁻¹‖) * ‖Qᴴ‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * μ⁻¹) * 1 := by gcongr
      _ = μ⁻¹ := by ring

/-- Resolvent differences of terminal propagators contain one insertion of the fine-operator
difference.  This is the exact identity differentiated in [TP1, Appendix A]. -/
theorem terminalPropagator_sub (F F' : Matrix ι ι ℂ) (hF : IsUnit F.det)
    (hF' : IsUnit F'.det) :
    F'⁻¹ - F⁻¹ = -F'⁻¹ * (F' - F) * F⁻¹ := by
  have h := (Matrix.resolvent_sub_eq (A := F) (Ay := F') (S := F⁻¹) (Sy := F'⁻¹)
    (U := 1) (C := F - F') (V := 1) (Matrix.nonsing_inv_mul F hF)
    (Matrix.mul_nonsing_inv F hF) (Matrix.mul_nonsing_inv F' hF')
    (Matrix.nonsing_inv_mul F' hF') (by simp)).2
  calc
    F'⁻¹ - F⁻¹ = F'⁻¹ * (F - F') * F⁻¹ := by simpa using h
    _ = -F'⁻¹ * (F' - F) * F⁻¹ := by noncomm_ring

/-- Exact first-difference identity for the blocked field.  The two summands are the propagator
insertion and the differentiated block average used in [TP1, Appendix A]. -/
theorem terminalField_sub (R R' : Matrix ι ι ℂ) (Q Q' : Matrix κ ι ℂ) (b : ℝ) :
    terminalField R' Q' b - terminalField R Q b =
      (b : ℂ) • ((terminalPropagator R' Q' b - terminalPropagator R Q b) * Q'ᴴ +
        terminalPropagator R Q b * (Q'ᴴ - Qᴴ)) := by
  rw [terminalField, terminalField, ← smul_sub]
  congr 1
  calc
    terminalPropagator R' Q' b * Q'ᴴ - terminalPropagator R Q b * Qᴴ =
        (terminalPropagator R' Q' b * Q'ᴴ - terminalPropagator R Q b * Q'ᴴ) +
          (terminalPropagator R Q b * Q'ᴴ - terminalPropagator R Q b * Qᴴ) := by
      abel
    _ = (terminalPropagator R' Q' b - terminalPropagator R Q b) * Q'ᴴ +
        terminalPropagator R Q b * (Q'ᴴ - Qᴴ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]

/-- Exact first-difference identity for the coarse terminal operator.  It separates the change
of the block average from the change of the blocked field, before any pointwise majorant is
applied ([TP1, Appendix A], proof of Proposition A.1). -/
theorem terminalCoarse_sub (R R' : Matrix ι ι ℂ) (Q Q' : Matrix κ ι ℂ) (b : ℝ) :
    terminalCoarse R' Q' b - terminalCoarse R Q b =
      -(b : ℂ) • ((Q' - Q) * terminalField R' Q' b +
        Q * (terminalField R' Q' b - terminalField R Q b)) := by
  rw [show (Q' - Q) * terminalField R' Q' b +
      Q * (terminalField R' Q' b - terminalField R Q b) =
      Q' * terminalField R' Q' b - Q * terminalField R Q b by
        rw [Matrix.sub_mul, Matrix.mul_sub]
        abel]
  simp only [terminalCoarse, smul_sub, neg_smul]
  abel

end ChamberDirac
