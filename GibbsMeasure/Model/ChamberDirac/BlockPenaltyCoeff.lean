/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Penalty

/-!
# The blocking coefficient of two levels

The blocking coefficient `b_k = (1 - L⁻¹) / (1 - L^{-k})` (`AffineSignedPerm.blockPenaltyCoeff`)
at two levels.

* `AffineSignedPerm.blockPenaltyCoeff_two`: `b_2 = L / (L + 1)` for `L > 1`.

This file is the home of the name (one owner per name):
`GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFineOperatorSiteCast`, which held the same
declaration before, imports this file instead.
-/

@[expose] public section

noncomputable section

namespace AffineSignedPerm

/-- **The penalty of two levels is `L / (L + 1)`**: `b_2 = (1 - L⁻¹) / (1 - L⁻²)`, for
`L > 1`. -/
theorem blockPenaltyCoeff_two {L : ℝ} (hL : 1 < L) : blockPenaltyCoeff L 2 = L / (L + 1) := by
  have hL0 : L ≠ 0 := by linarith
  have hx : L⁻¹ * L = 1 := inv_mul_cancel₀ hL0
  have h1 : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
  have h0 : 0 < L⁻¹ := inv_pos.2 (by linarith)
  have h2 : (1 : ℝ) - L⁻¹ ^ 2 ≠ 0 := by
    have h : (1 : ℝ) - L⁻¹ ^ 2 = (1 - L⁻¹) * (1 + L⁻¹) := by ring
    rw [h]
    exact (mul_pos (sub_pos.2 h1) (by linarith)).ne'
  have h3 : L + 1 ≠ 0 := by linarith
  rw [blockPenaltyCoeff, div_eq_iff h2, div_mul_eq_mul_div, eq_div_iff h3]
  linear_combination (L⁻¹ - 1) * hx

end AffineSignedPerm

/-! ### Axiom guards -/

/-- info:
'AffineSignedPerm.blockPenaltyCoeff_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.blockPenaltyCoeff_two
