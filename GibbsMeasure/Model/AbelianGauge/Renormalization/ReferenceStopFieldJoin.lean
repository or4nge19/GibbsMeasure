/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminant

/-!
# The join of the reference frame at the leaf's data: the reblocking rate

The head of the reference frame at the top tuned pair
(`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog`) takes a
reblocking rate `κ` with `κ ≤ L (κ - κ_0 - 1)` and `c_rb L³ e^{-[L (κ - κ_0 - 1) - κ]} ≤ 1/2`
(QED3.tex 31a47c5 l.17977-17978), and its tail asks `κ_0 + 2 ≤ κ` at the same `κ`;
`exists_reblockRate_of_two_le` gives the three together. The two rate conditions are monotone in
the rate.

* `AbelianGauge.reblockRate_conditions_mono`: the two rate conditions at every larger rate.
* `AbelianGauge.exists_reblockRate_ge_witness`: the three conditions at `L = 13`, through
  `reblockRate_conditions_mono` at the rate of `exists_reblockRate_of_two_le` (the leaf's data
  have `4^8 ≤ L` by `leafData_flowParameters`, where that statement applies since `2 ≤ L`).

## References

* QED3.tex 31a47c5: l.17977-17978.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

open Extraction Polymer

/-- **The reblocking-rate conditions are monotone in the rate** (QED3.tex 31a47c5
l.17977-17978): if `κ₀ ≤ L (κ₀ - κ_0 - 1)` and `c_rb L³ e^{-[L (κ₀ - κ_0 - 1) - κ₀]} ≤ 1/2`, the
same two conditions hold at every `κ ≥ κ₀`, for `L ≥ 2`. A THEOREM; witness
`exists_reblockRate_ge_witness` (at `L = 13` and the rate of `exists_reblockRate_of_two_le`). -/
theorem reblockRate_conditions_mono {L : ℕ} (hL : 2 ≤ L) {κ₀ κ : ℝ} (hκ : κ₀ ≤ κ)
    (h1 : κ₀ ≤ L * (κ₀ - decay₀ - 1))
    (h2 : sizeConst * count₀ * (L : ℝ) ^ 3 * Real.exp (-(L * (κ₀ - decay₀ - 1) - κ₀)) ≤ 1 / 2) :
    κ ≤ L * (κ - decay₀ - 1) ∧
      sizeConst * count₀ * (L : ℝ) ^ 3 * Real.exp (-(L * (κ - decay₀ - 1) - κ)) ≤ 1 / 2 := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hm : 0 ≤ ((L : ℝ) - 1) * (κ - κ₀) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by nlinarith, h2.trans' ?_⟩
  have hc : 0 ≤ sizeConst * count₀ * (L : ℝ) ^ 3 := by
    rw [sizeConst, count₀]
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hc

/-- **Witness** for `exists_reblockRate_of_two_le` and `reblockRate_conditions_mono` at
`L = 13`, a side with `2 ≤ L`: the three conditions at the rate of the first, read through the
second at `κ = κ₀`. The leaf's data have `4^8 ≤ L` (`leafData_flowParameters` from the leaf's flow
condition), so both statements apply there too; `L = 13` is not a side of the leaf's data. -/
theorem exists_reblockRate_ge_witness :
    ∃ κ : ℝ, κ ≤ (13 : ℕ) * (κ - decay₀ - 1) ∧
      sizeConst * count₀ * ((13 : ℕ) : ℝ) ^ 3 * Real.exp (-((13 : ℕ) * (κ - decay₀ - 1) - κ)) ≤
        1 / 2 ∧ decay₀ + 2 ≤ κ :=
  (exists_reblockRate_of_two_le (L := 13) (by norm_num)).elim fun κ₀ h ↦
    ⟨κ₀, (reblockRate_conditions_mono (by norm_num) le_rfl h.1 h.2.1).1,
      (reblockRate_conditions_mono (by norm_num) le_rfl h.1 h.2.1).2, h.2.2⟩

end AbelianGauge

/-- info:
'AbelianGauge.reblockRate_conditions_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.reblockRate_conditions_mono

/-- info:
'AbelianGauge.exists_reblockRate_ge_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_reblockRate_ge_witness
