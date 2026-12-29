/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CalibrationConstants

/-!
# The two bounds on the block factor from the parameter choice of the flow

QED3.tex 31a47c5 asks `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377), with `c_fl = 61 c_X K_pol`,
`c_X = 54` and `K_pol = 72^{54}/36` (l.20874–20876). Beside that condition the flow statements of
the carrier carry `4^8 ≤ L` and `2400 ≤ L^{1/8-3/400}`. Both follow from the print's condition:

* `four_pow_le_and_le_rpow_of_flowParameter`: the condition gives `L^{69/200} ≥ 1464 · 72^{54}`,
  hence `4^8 ≤ L` and `2400 ≤ L^{47/400}`.

The print's condition at its own constants admits only `L` of size about `10^{300}` and above.

## References

* QED3.tex (31a47c5): l.13374–13378 (the parameter choice), l.20872–20880 (the constants).
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

open Polymer

/-- **The parameter choice of the flow bounds the block factor** (QED3.tex 31a47c5 l.13377,
`c_fl L^{-3/8+6/200} ≤ 1/16`, at `c_fl = 61 c_X K_pol` with `c_X = 54`, `K_pol = 72^{54}/36`,
l.20874–20876): for a nonzero natural number `L` the condition gives
`L^{69/200} ≥ 16 · 61 · 54 · 72^{54}/36 = 1464 · 72^{54}`, hence `4^8 ≤ L` (as `L ≥ L^{69/200}`)
and `2400 ≤ L^{1/8-3/400}` (as `(69/200)(47/138) = 47/400 = 1/8 - 3/400` and
`(1464 · 72^{54})^{47/138} ≥ (2400^3)^{47/138} ≥ 2400`). These are the two hypotheses on `L` that
the flow statements carry beside the print's condition. The hypothesis `L ≠ 0` is needed: at
`L = 0` the real power `0^{-69/200}` is `0` and the condition holds. -/
theorem four_pow_le_and_le_rpow_of_flowParameter {L : ℕ} [NeZero L]
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) :
    4 ^ 8 ≤ L ∧ 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hx : (0 : ℝ) < (L : ℝ) ^ ((69 : ℝ) / 200) := Real.rpow_pos_of_pos hL0 _
  have hneg : (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) = ((L : ℝ) ^ ((69 : ℝ) / 200))⁻¹ := by
    rw [show (-(3 / 8 : ℝ) + 6 / 200) = -((69 : ℝ) / 200) by norm_num, Real.rpow_neg hL0.le]
  have hK : sizeConst * count₀ = 54 * (72 ^ 54 / 36) := by
    rw [count₀_eq, sizeConst]
  have key : (1464 : ℝ) * 72 ^ 54 ≤ (L : ℝ) ^ ((69 : ℝ) / 200) := by
    rw [hneg, hK] at hLfl
    have h := mul_le_mul_of_nonneg_right hLfl hx.le
    rw [inv_mul_cancel_right₀ hx.ne'] at h
    linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  refine ⟨?_, ?_⟩
  · have hle : (L : ℝ) ^ ((69 : ℝ) / 200) ≤ L := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (show (69 : ℝ) / 200 ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h8 : ((4 ^ 8 : ℕ) : ℝ) ≤ L := by
      have : ((4 ^ 8 : ℕ) : ℝ) ≤ 1464 * 72 ^ 54 := by norm_num
      linarith
    exact_mod_cast h8
  · have h3 : (2400 : ℝ) ^ (3 : ℕ) ≤ (L : ℝ) ^ ((69 : ℝ) / 200) :=
      le_trans (by norm_num) key
    have hmono := Real.rpow_le_rpow (by positivity) h3 (show (0 : ℝ) ≤ 47 / 138 by norm_num)
    rw [← Real.rpow_mul hL0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (show (0 : ℝ) ≤ 2400 by norm_num)] at hmono
    have h1 : (2400 : ℝ) ≤ (2400 : ℝ) ^ (((3 : ℕ) : ℝ) * (47 / 138)) := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2400 by norm_num)
        (show (1 : ℝ) ≤ ((3 : ℕ) : ℝ) * (47 / 138) by norm_num)
      rwa [Real.rpow_one] at this
    calc (2400 : ℝ) ≤ (2400 : ℝ) ^ (((3 : ℕ) : ℝ) * (47 / 138)) := h1
      _ ≤ (L : ℝ) ^ ((69 : ℝ) / 200 * (47 / 138)) := hmono
      _ = (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) := by
        rw [show (69 : ℝ) / 200 * (47 / 138) = 1 / 8 - 3 / 400 by norm_num]

end AbelianGauge
