/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalReadingCalibration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalStopConditions
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorZero

/-! # Quadratic and quartic calibrations at a native stop -/

@[expose] public section

noncomputable section

open Filter Topology AffineSignedPerm

namespace AbelianGauge

open Polymer

/-- The terminal bounds on the field-map and fluctuation constants imply the quartic
calibration in Step 9 of Theorem 5.16. The exponent loss is exactly twice ε. -/
theorem terminalQuarticReadingCalibration {e ε C₀ K cκ ℓ M d : ℝ} (he : 0 < e)
    (hC : 0 ≤ C₀) (hK : 0 ≤ K) (hcκ : 0 ≤ cκ) (hℓ : 1 ≤ ℓ) (hM : 1 ≤ M) (hd : 0 < d)
    (hT1 : 8 * C₀ ^ 2 * ℓ ^ 6 * d⁻¹ ≤ e ^ (-ε / 2))
    (hT2 : 4 * (2 * C₀ + cκ + 5 * (3294 * K) + 6) * ℓ ^ 3 ≤ e ^ (-ε)) :
    4 * C₀ ^ 4 * K * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε) ≤
      1 / 10 ^ 6 * e ^ (5 / 4 - 12 * ε) * d ^ 2 := by
  have h1 : 8 * C₀ ^ 2 ≤ e ^ (-ε / 2) * d := calc
    8 * C₀ ^ 2 ≤ 8 * C₀ ^ 2 * ℓ ^ 6 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hℓ)
    _ ≤ e ^ (-ε / 2) * d := by
      simpa only [mul_assoc, inv_mul_cancel₀ hd.ne', mul_one] using
        mul_le_mul_of_nonneg_right hT1 hd.le
  have h2 : 65880 * K ≤ e ^ (-ε) := calc
    65880 * K ≤ 4 * (2 * C₀ + cκ + 5 * (3294 * K) + 6) := by linarith only [hC, hcκ]
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hℓ)).trans hT2
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) h2
    (by positivity) (sq_nonneg _)
  have hp : (e ^ (-ε / 2)) ^ (2 : ℕ) * e ^ (-ε) * e ^ (5 / 4 - 10 * ε) =
      e ^ (5 / 4 - 12 * ε) := by
    rw [sq, ← Real.rpow_add he, ← Real.rpow_add he, ← Real.rpow_add he]
    congr 1
    ring
  have H := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos he (5 / 4 - 10 * ε)).le
  have hMi : M⁻¹ ^ 3 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans hM)) (inv_le_one_of_one_le₀ hM)
  have H' := mul_le_mul_of_nonneg_left hMi
    (show 0 ≤ 4 * C₀ ^ 4 * K * e ^ (5 / 4 - 10 * ε) by positivity)
  have hpos : 0 ≤ C₀ ^ 4 * K * e ^ (5 / 4 - 10 * ε) := by positivity
  rw [← hp]
  nlinarith only [H, H', hpos]

/-- Both error calibrations of Theorem 5.16, Step 9, at a native stop under the terminal
ceiling set. The same charge, side length and harmonic mass enter both bounds. -/
theorem terminalReadingCalibrations_of_mem_terminalCeilingSet {eBar0 ε : ℝ} {L m T k : ℕ}
    {C₀ CS γS e' vK mbar : ℝ}
    (he' : e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) C₀ orderedKZero CS γS)
    (hvK : Real.exp (-vK) ≤ e') (hT : depthSizeIndex L m 2 T vK 0 ≤ 0) (hm : 0 < mbar)
    (hC : 0 ≤ C₀) (hCS : 0 ≤ CS) (hγS : 0 ≤ γS) (hε : 0 ≤ ε) (hk : 1 ≤ k) :
    let s := stopDepth L m 2 T vK
    let e := Real.exp (-depthLogCharge L vK s)
    let ℓ := ((L ^ (T + s) : ℕ) : ℝ)
    let M := (L : ℝ) ^ m
    let d := ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + (depthMass L mbar s)⁻¹)⁻¹
    ℓ ^ 3 * (4 * C₀ ^ 2 * count₀ * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)) ≤
        1 / 10 ^ 5 * e ^ (3 / 4 - 10 * ε) * d ∧
      4 * C₀ ^ 4 * count₀ * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε) ≤
        1 / 10 ^ 6 * e ^ (5 / 4 - 12 * ε) * d ^ 2 := by
  intro s e ℓ M d
  have hL := (scale_of_mem_terminalCeilingSet he' hvK).1
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hM : 1 ≤ M := one_le_pow₀ hLr.le
  have hK : 0 ≤ orderedKZero := by norm_num [orderedKZero]
  have hck : count₀ = orderedKZero := by rw [count₀_eq, orderedKZero]
  obtain ⟨t1, t2, _, _, _, _, _, _, _, he, he1, _, _, _, hμ, hℓ⟩ :=
    stopConditions_of_mem_terminalCeilingSet he' hvK hT hm hC hK hCS hγS rfl rfl rfl rfl rfl rfl
  have hb : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)
  have hbk := sub_le_blockPenaltyCoeff hLr hk
  have hd : 0 < d := inv_pos.2 (add_pos (inv_pos.2 (hb.trans_le hbk)) (inv_pos.2 hμ))
  have hd' : d⁻¹ ≤ (1 - (L : ℝ)⁻¹)⁻¹ + (depthMass L mbar s)⁻¹ := by
    rw [show d = _ by rfl, inv_inv]
    exact add_le_add_left (inv_anti₀ hb hbk) _
  have H1 : 8 * C₀ ^ 2 * ℓ ^ 6 * d⁻¹ ≤ e ^ (-ε / 2) :=
    (mul_le_mul_of_nonneg_left hd' (by positivity)).trans t1
  have H2 : 4 * (2 * C₀ + orderedKZero + 5 * (3294 * orderedKZero) + 6) * ℓ ^ 3 ≤ e ^ (-ε) := by
    simpa only [orderedFluctuationConstant, orderedVolumeConstant,
      show (61 : ℝ) * 54 = 3294 by norm_num] using t2
  rw [hck]
  exact ⟨terminalReadingCalibration he he1 hε hC hK hK hℓ hM hd H1 H2,
    terminalQuarticReadingCalibration he hC hK hK hℓ hM hd H1 H2⟩

end AbelianGauge

/-- info:
'AbelianGauge.terminalQuarticReadingCalibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.terminalQuarticReadingCalibration

/-- info:
'AbelianGauge.terminalReadingCalibrations_of_mem_terminalCeilingSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.terminalReadingCalibrations_of_mem_terminalCeilingSet
