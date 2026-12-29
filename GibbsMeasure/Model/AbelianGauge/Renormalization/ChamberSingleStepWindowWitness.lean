/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CalibrationConstants

/-!
# The numerical hypotheses of the window estimates can be met together

The ONE statement of the window estimates at levels `k ≥ 1`
(`exists_chargeCeiling_chamberSingleStepActivity_windowEstimates`, ChamberSingleStepWindowEstimates)
takes the printed parameter choice `c_fl L^{-3/8+6ε̄} ≤ 1/16` (QED3.tex 31a47c5 l.10187–10188,
l.13377) for its fixed odd `L` and the printed fixed charge condition
`8 c_rb L³ C_d M³ e_k^{2ε} ≤ 1` (l.12689–12691) for its charge as hypotheses. This file shows that
they can be met together with RN1's window condition and `L ≥ 4^8`, so that the statement is not
void:

* `exists_odd_baseScale_chamberWindow`: an odd `L ≥ 4^8` with `2400 ≤ L^{1/8-3/400}` and
  `61 c_X K₀ L^{-3/8+6/200} ≤ 1/16` (the base-scale window of QEM1 eq:constants-L,
  `exists_odd_baseScale`, at `c_fl = 61 c_X K₀`);
* `exists_chargeCeiling_fixedChargeCondition`: for every `C^F`, `ε > 0`, `L` and `M`, the fixed
  charge condition holds for every small positive charge;
* `exists_odd_baseScale_window_fixedCharge`: both, with a charge below every given ceiling.

The rest of the frame of the statement (an odd torus side `K' ≥ 13 L` with the volume condition,
the bare mass, the character, the box radius, the generator weights and a nonzero member of the
ball) is inhabited at every positive charge (`q = ē` for every `ē > 0`) by
`exists_chamberSingleStepActivity_frame_ne_zero`.

## References

* QED3.tex (31a47c5): §RG eq:rg-contraction-window, the parameter choice l.10187–10188; §RGNL the
  fixed charge condition l.12689–12691; §RGFL l.13377.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace AbelianGauge

open Polymer

/-- **The base-scale window with the printed parameter choice is inhabited** (QED3.tex 31a47c5
l.10187–10188, l.13377 and RN1's window condition): there is an odd `L` with `4^8 ≤ L`,
`2400 ≤ L^{1/8-3/400}` and `61 c_X K₀ L^{-3/8+6/200} ≤ 1/16` (`c_X = 54`, `K₀ = 72^{54}/36`;
`exists_odd_baseScale` at `κ = 7 κ₀ + 7`, its constant `c_fl = 61 c_X K₀` being
`61 · sizeConst · count₀`; `L ≥ (2400)^8 ≥ 4^8` from the window condition). -/
theorem exists_odd_baseScale_chamberWindow :
    ∃ L : ℕ, Odd L ∧ 4 ^ 8 ≤ L ∧ 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 := by
  obtain ⟨L, hLo, -, h2400, hfl, -, -⟩ :=
    exists_odd_baseScale (κ := 7 * orderedKappaZero + 7) le_rfl
  have hc : orderedFluctuationConstant = 61 * (sizeConst * count₀) := by
    unfold orderedFluctuationConstant orderedVolumeConstant orderedKZero sizeConst
    rw [count₀_eq]
    ring
  have hw : (L : ℝ) ^ ((1 : ℝ) / 8 - 3 * orderedEpsilon / 2) ≥ 2400 := h2400
  have hf : orderedFluctuationConstant * (L : ℝ) ^ ((-3 / 8 : ℝ) + 6 * orderedEpsilon) ≤ 1 / 16 :=
    hfl
  rw [show (1 : ℝ) / 8 - 3 * orderedEpsilon / 2 = 1 / 8 - 3 / 400 by
    unfold orderedEpsilon; norm_num] at hw
  rw [show (-3 / 8 : ℝ) + 6 * orderedEpsilon = -(3 / 8 : ℝ) + 6 / 200 by
    unfold orderedEpsilon; norm_num, hc] at hf
  refine ⟨L, hLo, ?_, hw, hf⟩
  have h1 : 1 ≤ L := hLo.pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast h1
  have h8 : (2400 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 8) :=
    hw.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hpow : ((L : ℝ) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h48 : (4 : ℝ) ^ 8 ≤ L :=
    calc (4 : ℝ) ^ 8 ≤ 2400 ^ 8 := by norm_num
      _ ≤ ((L : ℝ) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h8 8
      _ = L := hpow
  exact_mod_cast h48

/-- **The printed fixed charge condition holds below a ceiling** (QED3.tex 31a47c5 l.12689–12691):
for every `C^F`, `ε > 0`, `L` and `M` there is `ē > 0` such that every charge `0 < q ≤ ē` has
`8 c_rb L³ C_d M³ q^{2ε} ≤ 1`, `c_rb = c_X K₀`, `C_d = determinantCalibConst C^F 0 0 M`. -/
theorem exists_chargeCeiling_fixedChargeCondition (CF : ℝ) {ε : ℝ} (hε : 0 < ε) (L M : ℕ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF 0 0 M * (M : ℝ) ^ 3 *
        q ^ (2 * ε) ≤ 1 :=
  exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le _ one_pos (by linarith))

/-- **The numerical hypotheses of the window estimates can be met together** (a witness that
the statement is not void): an odd `L ≥ 4^8` with RN1's window condition
`2400 ≤ L^{1/8-3/400}` and the printed parameter choice `c_fl L^{-3/8+6/200} ≤ 1/16`
(l.10187–10188, l.13377) and, for every `C^F`, `ε > 0`, cube side `M` and every ceiling `ē > 0`, a
charge `0 < q ≤ ē` with the printed fixed charge condition `8 c_rb L³ C_d M³ q^{2ε} ≤ 1`
(l.12689–12691). These are the hypothesis `hLfl` and the fixed charge hypothesis of
`exists_chargeCeiling_chamberSingleStepActivity_windowEstimates` (and of its size line
`exists_chargeCeiling_activityNorm_restrictFamily_chamberSingleStepActivity_le_window`), at the
statement's own `C^F`, `M` and charge ceiling. -/
theorem exists_odd_baseScale_window_fixedCharge :
    ∃ L : ℕ, Odd L ∧ 4 ^ 8 ≤ L ∧ 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
      ∀ (CF ε : ℝ), 0 < ε → ∀ (M : ℕ) (ē : ℝ), 0 < ē → ∃ q : ℝ, 0 < q ∧ q ≤ ē ∧
        8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF 0 0 M * (M : ℝ) ^ 3 *
          q ^ (2 * ε) ≤ 1 := by
  obtain ⟨L, hLo, h8, hw, hf⟩ := exists_odd_baseScale_chamberWindow
  refine ⟨L, hLo, h8, hw, hf, fun CF ε hε M ē hē ↦ ?_⟩
  obtain ⟨ē₀, hē₀, h⟩ := exists_chargeCeiling_fixedChargeCondition CF hε L M
  exact ⟨min ē ē₀, lt_min hē hē₀, min_le_left _ _, h _ (lt_min hē hē₀) (min_le_right _ _)⟩

end AbelianGauge
