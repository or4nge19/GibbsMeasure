/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepInterface

/-!
# Scalar admission of the constructed response constants

The constants of YM3_main.tex @5d883a6, I-86-46 (L26303–26315), and the
critical-response radius (L27783–27787) satisfy their scalar positivity requirements
at the fixed construction data. These facts discharge scalar premises only; the
uniform averaging, action and propagator estimates at the actual localized maps
are separate obligations of I-88-110.
-/

@[expose] public section

namespace LatticeGauge.LargeField.ConstructionData

variable {ι n : Type*} (D : ConstructionData ι n) [NeZero D.L]

omit [NeZero D.L] in
/-- The derivative-kernel constant includes the source lower bound one. -/
theorem one_le_responseKernelBound [Fintype ι] : 1 ≤ D.responseKernelBound :=
  (le_max_left 1 (flatDerivativeConstant (Fintype.card ι) D.L)).trans (le_max_left _ _)

/-- The nonlinear constraint radius is positive on a source blocking factor, for at least one
direction (the constructed `c_av` is positive for `d ≥ 1`, `flatAveragingRadius_pos`; the source
has `d = 3`). -/
theorem responseConstraintRadius_pos [Fintype ι] [Nonempty ι] : 0 < D.responseConstraintRadius := by
  have hL : (0 : ℝ) < D.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D.L)
  exact lt_min zero_lt_one
    (div_pos (flatAveragingRadius_pos Fintype.card_pos D.L) (by positivity))

/-- The source linear-average constant satisfies the numerical contraction premise. -/
theorem one_le_responseAverageBound [Fintype ι] : 1 ≤ D.responseAverageBound := by
  have hL : (1 : ℝ) ≤ D.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L)
  have hK := D.one_le_responseKernelBound
  unfold responseAverageBound
  calc 1 ≤ 36 * (1 : ℝ) * 1 ^ 3 := by norm_num
    _ ≤ _ := by gcongr

/-- The source quadratic-constraint constant satisfies the numerical contraction premise. -/
theorem one_le_responseQuadraticBound [Fintype ι] : 1 ≤ D.responseQuadraticBound := by
  have hL : (1 : ℝ) ≤ D.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L)
  have hK := D.one_le_responseKernelBound
  unfold responseQuadraticBound
  calc 1 ≤ 3 * (1 : ℝ) * 1 ^ 2 := by norm_num
    _ ≤ _ := by gcongr

/-- The source differentiated-transpose constant is at least one. -/
theorem one_le_responseTransposeBound [Fintype ι] : 1 ≤ D.responseTransposeBound := by
  have hL : (1 : ℝ) ≤ D.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L)
  have hK := D.one_le_responseKernelBound
  unfold responseTransposeBound
  calc 1 ≤ 72 * (1 : ℝ) * 1 ^ 4 := by norm_num
    _ ≤ _ := by gcongr

/-- The Wilson action radius is positive at every nonzero blocking factor. -/
theorem responseActionRadius_pos : 0 < D.responseActionRadius := by
  have hL : (0 : ℝ) < D.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D.L)
  unfold responseActionRadius
  positivity

/-- The constructed action-remainder constant has the source lower bound one. -/
theorem one_le_responseActionBound : 1 ≤ D.responseActionBound := by
  have hL : (1 : ℝ) ≤ D.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L)
  have hv := D.one_le_actionRemainderBound
  unfold responseActionBound
  calc 1 = (1 : ℝ) * 1 ^ 4 := by norm_num
    _ ≤ _ := by gcongr

omit [NeZero D.L] in
/-- The neighborhood weight is at least one because the regularity rate is positive. -/
theorem one_le_responseWeight : 1 ≤ D.responseWeight := by
  have hδ := D.δreg_pos
  unfold responseWeight
  apply Real.one_le_exp_iff.2
  positivity

omit [NeZero D.L] in
/-- The operator bound explicitly includes one. -/
theorem one_le_responseOperatorBound : 1 ≤ D.responseOperatorBound :=
  (le_max_left 1 D.projectedPropagatorBound).trans (le_max_left _ _)

/-- The constructed `c_W` is positive; no response estimate is stored as data. -/
theorem cW_pos [Fintype ι] [Nonempty ι] : 0 < D.cW := by
  have h₂ := zero_lt_one.trans_le D.one_le_responseQuadraticBound
  have h₃ := zero_lt_one.trans_le D.one_le_responseTransposeBound
  have he := zero_lt_one.trans_le D.one_le_responseWeight
  have hc := D.responseConstraintRadius_pos
  have ha := D.responseActionRadius_pos
  unfold cW
  exact lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity)) (by positivity)

/-- The printed four-term `C_W` is positive at the constructed constants. -/
theorem CW_pos [Fintype ι] [Nonempty ι] : 0 < D.CW := by
  have hc := D.cW_pos
  have h₂ := zero_lt_one.trans_le D.one_le_responseQuadraticBound
  have h₃ := zero_lt_one.trans_le D.one_le_responseTransposeBound
  have he := zero_lt_one.trans_le D.one_le_responseWeight
  have ha := zero_lt_one.trans_le D.one_le_responseAverageBound
  have hv := zero_lt_one.trans_le D.one_le_responseActionBound
  unfold CW
  positivity

/-- The datum ball of the constructed response has strictly positive radius. -/
theorem responseDatumRadius_pos [Fintype ι] [Nonempty ι] : 0 < D.responseDatumRadius := by
  have hb := zero_lt_one.trans_le D.one_le_responseOperatorBound
  have hc := D.cW_pos
  have hC := D.CW_pos
  unfold responseDatumRadius
  positivity

/-- The critical-response radius is positive at the fixed source data. -/
theorem εcrit_pos [Fintype ι] [Nonempty ι] : 0 < D.εcrit := by
  have hr := straighteningRadius_pos (Fintype.card ι) D.L
  have hB := D.responseDatumRadius_pos
  unfold εcrit criticalResponseCollar straighteningKappa
  positivity

end LatticeGauge.LargeField.ConstructionData
