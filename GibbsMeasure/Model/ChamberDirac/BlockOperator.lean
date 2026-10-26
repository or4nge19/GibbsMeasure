/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.ExponentialBounds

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

The coarse determinant is `b^dim * det R / det terminalFineMaps`. Comparing two blockings
allows different fine spaces and forward/reverse maps, while keeping the coarse space and
penalty fixed. The log-norm correction is the negative penalized determinant ratio.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-! ### Complex-connection block operators -/

/-- The terminal fine operator with independent forward and reverse block maps.  This is the
complex-connection form `R + b Q'Q`; at a real connection `Q' = Qᴴ`. -/
def terminalFineMaps (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ)
    (b : ℝ) : Matrix ι ι ℂ :=
  R + (b : ℂ) • (Q' * Q)

/-- The fine terminal propagator at a complex connection. -/
def terminalPropagatorMaps (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (Q' : Matrix ι κ ℂ) (b : ℝ) : Matrix ι ι ℂ :=
  (terminalFineMaps R Q Q' b)⁻¹

/-- The blocked terminal field `b S Q'` with independent reverse block map. -/
def terminalFieldMaps (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (Q' : Matrix ι κ ℂ) (b : ℝ) : Matrix ι κ ℂ :=
  (b : ℂ) • (terminalPropagatorMaps R Q Q' b * Q')

/-- The coarse terminal operator `b - b Q H` at a complex connection. -/
def terminalCoarseMaps (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (Q' : Matrix ι κ ℂ) (b : ℝ) : Matrix κ κ ℂ :=
  (b : ℂ) • 1 - (b : ℂ) • (Q * terminalFieldMaps R Q Q' b)

theorem terminalCoarseMaps_eq (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (Q' : Matrix ι κ ℂ) (b : ℝ) :
    terminalCoarseMaps R Q Q' b = (b : ℂ) • 1 -
      (b : ℂ) ^ 2 • (Q * (terminalFineMaps R Q Q' b)⁻¹ * Q') := by
  simp only [terminalCoarseMaps, terminalFieldMaps, terminalPropagatorMaps, Matrix.mul_smul,
    smul_smul, sq, Matrix.mul_assoc]

/-- The coarse determinant is the fine determinant divided by the penalized one.
The forward and reverse block maps are independent. -/
theorem det_terminalCoarseMaps {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ}
    {Q' : Matrix ι κ ℂ} {b : ℝ} (hF : IsUnit (terminalFineMaps R Q Q' b).det) :
    (terminalCoarseMaps R Q Q' b).det =
      (b : ℂ) ^ Fintype.card κ * R.det / (terminalFineMaps R Q Q' b).det := by
  rw [terminalCoarseMaps_eq]
  exact Matrix.det_coarse_eq hF

/-- For a nonzero penalty and invertible penalized operator, blocking preserves invertibility. -/
theorem isUnit_terminalCoarseMaps_iff {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ}
    {Q' : Matrix ι κ ℂ} {b : ℝ} (hb : b ≠ 0)
    (hF : IsUnit (terminalFineMaps R Q Q' b).det) :
    IsUnit (terminalCoarseMaps R Q Q' b) ↔ IsUnit R := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_terminalCoarseMaps hF]
  simp [hb, hF.ne_zero]

/-- The coarse determinant ratio allows different fine spaces and block maps, with the same
coarse space and penalty. -/
theorem det_terminalCoarseMaps_div {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    {R : Matrix ι ι ℂ} {R₀ : Matrix ι₀ ι₀ ℂ} {Q : Matrix κ ι ℂ} {Q₀ : Matrix κ ι₀ ℂ}
    {Q' : Matrix ι κ ℂ} {Q₀' : Matrix ι₀ κ ℂ} {b : ℝ} (hb : b ≠ 0)
    (hF : IsUnit (terminalFineMaps R Q Q' b).det)
    (hF₀ : IsUnit (terminalFineMaps R₀ Q₀ Q₀' b).det) :
    (terminalCoarseMaps R Q Q' b).det / (terminalCoarseMaps R₀ Q₀ Q₀' b).det =
      R.det / R₀.det *
        ((terminalFineMaps R₀ Q₀ Q₀' b).det / (terminalFineMaps R Q Q' b).det) := by
  have hb' : (b : ℂ) ^ Fintype.card κ ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb)
  rw [det_terminalCoarseMaps hF, det_terminalCoarseMaps hF₀,
    div_div_div_comm, mul_div_mul_left _ _ hb', div_div_eq_mul_div, mul_div_assoc]

/-- The logarithmic correction introduced by blocking is exactly the negative penalized
log-norm determinant ratio. -/
theorem log_norm_det_terminalCoarseMaps_div {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    {R : Matrix ι ι ℂ} {R₀ : Matrix ι₀ ι₀ ℂ} {Q : Matrix κ ι ℂ} {Q₀ : Matrix κ ι₀ ℂ}
    {Q' : Matrix ι κ ℂ} {Q₀' : Matrix ι₀ κ ℂ} {b : ℝ} (hb : b ≠ 0)
    (hR : IsUnit R.det) (hR₀ : IsUnit R₀.det)
    (hF : IsUnit (terminalFineMaps R Q Q' b).det)
    (hF₀ : IsUnit (terminalFineMaps R₀ Q₀ Q₀' b).det) :
    Real.log ‖(terminalCoarseMaps R Q Q' b).det / (terminalCoarseMaps R₀ Q₀ Q₀' b).det‖ =
      Real.log ‖R.det / R₀.det‖ -
        Real.log ‖(terminalFineMaps R Q Q' b).det / (terminalFineMaps R₀ Q₀ Q₀' b).det‖ := by
  rw [det_terminalCoarseMaps_div hb hF hF₀, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (div_ne_zero hR.ne_zero hR₀.ne_zero))
      (norm_ne_zero_iff.mpr (div_ne_zero hF₀.ne_zero hF.ne_zero))]
  simp only [norm_div, Real.log_div (norm_ne_zero_iff.mpr hF.ne_zero)
    (norm_ne_zero_iff.mpr hF₀.ne_zero), Real.log_div (norm_ne_zero_iff.mpr hF₀.ne_zero)
    (norm_ne_zero_iff.mpr hF.ne_zero)]
  ring

/-- **Complex-connection terminal covariance identity.**  No adjoint relation between the two
block maps is needed for the Woodbury identity. -/
theorem inv_terminalCoarseMaps {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ}
    {Q' : Matrix ι κ ℂ} {b : ℝ} (hb : 0 < b) (hR : IsUnit R.det)
    (hF : IsUnit (terminalFineMaps R Q Q' b).det) :
    (terminalCoarseMaps R Q Q' b)⁻¹ =
      ((b : ℂ)⁻¹ • 1 : Matrix κ κ ℂ) + Q * R⁻¹ * Q' := by
  rw [terminalCoarseMaps_eq]
  exact Matrix.coarse_inv_eq (Complex.ofReal_ne_zero.2 hb.ne') hR hF

/-- The complex-connection covariance bound when both block maps are contractions. -/
theorem norm_inv_terminalCoarseMaps_le {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ}
    {Q' : Matrix ι κ ℂ} {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hR : IsUnit R.det) (hF : IsUnit (terminalFineMaps R Q Q' b).det)
    (hQ : ‖Q‖ ≤ 1) (hQ' : ‖Q'‖ ≤ 1) (hRinv : ‖R⁻¹‖ ≤ μ⁻¹) :
    ‖(terminalCoarseMaps R Q Q' b)⁻¹‖ ≤ b⁻¹ + μ⁻¹ := by
  rw [inv_terminalCoarseMaps hb hR hF]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_of_le_one_right (inv_nonneg.2 hb.le) Matrix.l2_opNorm_one_le
  · calc
      ‖Q * R⁻¹ * Q'‖ ≤ ‖Q * R⁻¹‖ * ‖Q'‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Q‖ * ‖R⁻¹‖) * ‖Q'‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * μ⁻¹) * 1 := by gcongr
      _ = μ⁻¹ := by ring

/-- Exact first difference of the complex-connection terminal blocked field. -/
theorem terminalFieldMaps_sub (R R' : Matrix ι ι ℂ) (Q Q' : Matrix κ ι ℂ)
    (Qrev Qrev' : Matrix ι κ ℂ) (b : ℝ) :
    terminalFieldMaps R' Q' Qrev' b - terminalFieldMaps R Q Qrev b =
      (b : ℂ) •
        ((terminalPropagatorMaps R' Q' Qrev' b -
            terminalPropagatorMaps R Q Qrev b) * Qrev' +
          terminalPropagatorMaps R Q Qrev b * (Qrev' - Qrev)) := by
  rw [terminalFieldMaps, terminalFieldMaps, ← smul_sub]
  congr 1
  rw [show terminalPropagatorMaps R' Q' Qrev' b * Qrev' -
      terminalPropagatorMaps R Q Qrev b * Qrev =
        (terminalPropagatorMaps R' Q' Qrev' b * Qrev' -
          terminalPropagatorMaps R Q Qrev b * Qrev') +
        (terminalPropagatorMaps R Q Qrev b * Qrev' -
          terminalPropagatorMaps R Q Qrev b * Qrev) by abel,
    Matrix.sub_mul, Matrix.mul_sub]

/-- Exact first difference of the complex-connection terminal coarse operator. -/
theorem terminalCoarseMaps_sub (R R' : Matrix ι ι ℂ) (Q Q' : Matrix κ ι ℂ)
    (Qrev Qrev' : Matrix ι κ ℂ) (b : ℝ) :
    terminalCoarseMaps R' Q' Qrev' b - terminalCoarseMaps R Q Qrev b =
      -(b : ℂ) • ((Q' - Q) * terminalFieldMaps R' Q' Qrev' b +
        Q * (terminalFieldMaps R' Q' Qrev' b - terminalFieldMaps R Q Qrev b)) := by
  rw [show (Q' - Q) * terminalFieldMaps R' Q' Qrev' b +
      Q * (terminalFieldMaps R' Q' Qrev' b - terminalFieldMaps R Q Qrev b) =
      Q' * terminalFieldMaps R' Q' Qrev' b - Q * terminalFieldMaps R Q Qrev b by
        rw [Matrix.sub_mul, Matrix.mul_sub]
        abel]
  simp only [terminalCoarseMaps, smul_sub, neg_smul]
  abel

/-! ### Real-connection specialization -/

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

/-! ### Appendix-A numerical constants -/

/-- The local fine-operator insertion has coefficient at most `146`: one diagonal term of size
`15` and six neighboring terms of size `8e`. -/
theorem terminalInsertionConstant_le : 15 + 8 * 6 * Real.exp 1 ≤ 146 := by
  nlinarith [Real.exp_one_lt_d9]

/-- The inverse derivative coefficient `146 C²` and the differentiated reverse average fit in
the manuscript constant `149 C²`. -/
theorem terminalFieldDerivativeConstant_le {C : ℝ} (hC : 1 ≤ C) :
    146 * C ^ 2 + 3 * C ≤ 149 * C ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hC) (show 0 ≤ C from hC.trans' zero_le_one)]

/-- Differentiating the forward average and the terminal field gives `226 C²`. -/
theorem terminalCoarseDerivativeConstant_le {C : ℝ} (hC : 1 ≤ C) :
    9 / 4 * C + 3 / 2 * (149 * C ^ 2) ≤ 226 * C ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hC) (show 0 ≤ C from hC.trans' zero_le_one)]

/-- The short-pair first leg derivative is bounded by `C_H = 203 M C²`. -/
theorem terminalLegDerivativeShortConstant_le {M C : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) :
    149 * C ^ 2 + 11 * C ≤ 203 * M * C ^ 2 := by
  nlinarith [sq_nonneg C, mul_nonneg (sub_nonneg.2 hC) (show 0 ≤ C from hC.trans' zero_le_one)]

/-- The long-pair first leg derivative is bounded by `C_H = 203 M C²`. -/
theorem terminalLegDerivativeLongConstant_le {M C : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) :
    4 / 3 * (149 * C ^ 2) + 4 * M * C ≤ 203 * M * C ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hC) (show 0 ≤ C from hC.trans' zero_le_one),
    mul_nonneg (sub_nonneg.2 hM) (sq_nonneg C)]

/-- The mixed coarse derivative coefficient fits under `C_H²`. -/
theorem terminalCoarseMixedConstant_le {M C : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) :
    1341 / 4 * C ^ 2 + 64935 / 2 * C ^ 3 ≤ (203 * M * C ^ 2) ^ 2 := by
  have hC23 : C ^ 2 ≤ C ^ 3 := by
    calc
      C ^ 2 = C ^ 2 * 1 := by ring
      _ ≤ C ^ 2 * C := mul_le_mul_of_nonneg_left hC (sq_nonneg C)
      _ = C ^ 3 := by ring
  have hC34 : C ^ 3 ≤ C ^ 4 := by
    calc
      C ^ 3 = C ^ 3 * 1 := by ring
      _ ≤ C ^ 3 * C := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = C ^ 4 := by ring
  have hM2 : 1 ≤ M ^ 2 := by nlinarith [mul_nonneg (zero_le_one.trans hM) (sub_nonneg.2 hM)]
  have hdom : C ^ 3 ≤ M ^ 2 * C ^ 4 := hC34.trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM2 (by positivity : 0 ≤ C ^ 4)
  calc
    1341 / 4 * C ^ 2 + 64935 / 2 * C ^ 3 ≤
        1341 / 4 * C ^ 3 + 64935 / 2 * C ^ 3 := by gcongr
    _ = (131211 / 4) * C ^ 3 := by ring
    _ ≤ 41209 * C ^ 3 :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 41209 * (M ^ 2 * C ^ 4) := mul_le_mul_of_nonneg_left hdom (by norm_num)
    _ = (203 * M * C ^ 2) ^ 2 := by ring

/-- The short-pair mixed leg coefficient fits under `C_H²`. -/
theorem terminalLegMixedShortConstant_le {M C : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) :
    1639 * C ^ 2 + 21645 * C ^ 3 ≤ (203 * M * C ^ 2) ^ 2 := by
  have hC23 : C ^ 2 ≤ C ^ 3 := by
    calc
      C ^ 2 = C ^ 2 * 1 := by ring
      _ ≤ C ^ 2 * C := mul_le_mul_of_nonneg_left hC (sq_nonneg C)
      _ = C ^ 3 := by ring
  have hC34 : C ^ 3 ≤ C ^ 4 := by
    calc
      C ^ 3 = C ^ 3 * 1 := by ring
      _ ≤ C ^ 3 * C := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = C ^ 4 := by ring
  have hM2 : 1 ≤ M ^ 2 := by nlinarith [mul_nonneg (zero_le_one.trans hM) (sub_nonneg.2 hM)]
  have hdom : C ^ 3 ≤ M ^ 2 * C ^ 4 := hC34.trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM2 (by positivity : 0 ≤ C ^ 4)
  calc
    1639 * C ^ 2 + 21645 * C ^ 3 ≤ 1639 * C ^ 3 + 21645 * C ^ 3 := by gcongr
    _ = 23284 * C ^ 3 := by ring
    _ ≤ 41209 * C ^ 3 :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 41209 * (M ^ 2 * C ^ 4) := mul_le_mul_of_nonneg_left hdom (by norm_num)
    _ = (203 * M * C ^ 2) ^ 2 := by ring

/-- The long-pair mixed leg coefficient fits under `C_H²`. -/
theorem terminalLegMixedLongConstant_le {M C : ℝ} (hM : 1 ≤ M) (hC : 1 ≤ C) :
    596 * M * C ^ 2 + 28860 * C ^ 3 ≤ (203 * M * C ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (C - 1), sq_nonneg (M - 1),
    mul_nonneg (sub_nonneg.2 hM) (sq_nonneg C), sq_nonneg (M * C ^ 2 - C ^ 2)]

/-- The three differentiated factors on the enlarged complex neighborhood fit in the
manuscript constant `1328 S²`. -/
theorem terminalEnlargedDerivativeConstant_le {S : ℝ} (hS : 1 ≤ S) :
    27 / 2 * S + 1314 * S ^ 2 ≤ 1328 * S ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hS) (show 0 ≤ S from hS.trans' zero_le_one)]

end ChamberDirac
