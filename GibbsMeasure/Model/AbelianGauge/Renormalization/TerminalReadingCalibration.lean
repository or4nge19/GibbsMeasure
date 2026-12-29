/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Calibration of the terminal quadratic reading

The first two terminal inequalities of QED3_supplement.tex l.8277–8282 imply the
quadratic estimate in Step 9, l.4605–4607, with `c_fl = 3294 K_pol`.
This file owns the arithmetic implication. The terminal inequalities remain premises;
their application at the tuned trajectory is not asserted here.
-/

@[expose] public section

namespace AbelianGauge

/-- The first two terminal inequalities imply `ℓ³ δ ≤ 10⁻⁵ e^(3/4-10ε) d`, where
`δ = 4 C₀² K M⁻³ e^(3/4-8ε)`. Here the first inequality uses `d⁻¹`, and the
second uses the source's fluctuation constant `3294 K`. -/
theorem terminalReadingCalibration {e ε C₀ K cκ ℓ M d : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C₀) (hK : 0 ≤ K) (hcκ : 0 ≤ cκ) (hℓ : 1 ≤ ℓ)
    (hM : 1 ≤ M) (hd : 0 < d)
    (hT1 : 8 * C₀ ^ 2 * ℓ ^ 6 * d⁻¹ ≤ e ^ (-ε / 2))
    (hT2 : 4 * (2 * C₀ + cκ + 5 * (3294 * K) + 6) * ℓ ^ 3 ≤ e ^ (-ε)) :
    ℓ ^ 3 * (4 * C₀ ^ 2 * K * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)) ≤
      1 / 10 ^ 5 * e ^ (3 / 4 - 10 * ε) * d := by
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have h1 : 8 * C₀ ^ 2 * ℓ ^ 6 ≤ e ^ (-ε / 2) * d := by
    have H := mul_le_mul_of_nonneg_right hT1 hd.le
    simpa only [mul_assoc, inv_mul_cancel₀ hd.ne', mul_one] using H
  have h2 : 65880 * K * ℓ ^ 3 ≤ e ^ (-ε) := by
    have H := mul_nonneg (show 0 ≤ 4 * (2 * C₀ + cκ + 6) by positivity)
      (pow_nonneg hℓ0 3)
    nlinarith only [hT2, H]
  have hprod := mul_le_mul h1 h2 (by positivity : 0 ≤ 65880 * K * ℓ ^ 3)
    (by positivity : 0 ≤ e ^ (-ε / 2) * d)
  have hp : 527040 * (C₀ ^ 2 * K * ℓ ^ 9) ≤ d * e ^ (-ε / 2 - ε) := by
    calc 527040 * (C₀ ^ 2 * K * ℓ ^ 9)
        = (8 * C₀ ^ 2 * ℓ ^ 6) * (65880 * K * ℓ ^ 3) := by ring
      _ ≤ (e ^ (-ε / 2) * d) * e ^ (-ε) := hprod
      _ = d * e ^ (-ε / 2 - ε) := by rw [sub_eq_add_neg, Real.rpow_add he]; ring
  have hpow : ℓ ^ 3 ≤ ℓ ^ 9 := pow_le_pow_right₀ hℓ (by norm_num)
  have hp' : 527040 * (C₀ ^ 2 * K * ℓ ^ 3) ≤ d * e ^ (-ε / 2 - ε) :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg (sq_nonneg C₀) hK))
      (by norm_num)).trans hp
  have H := mul_le_mul_of_nonneg_right hp' (Real.rpow_pos_of_pos he (3 / 4 - 8 * ε)).le
  have hcombined : e ^ (-ε / 2 - ε) * e ^ (3 / 4 - 8 * ε) =
      e ^ (3 / 4 - 19 / 2 * ε) := by rw [← Real.rpow_add he]; congr 1; ring
  have hbound : 527040 * (C₀ ^ 2 * K * ℓ ^ 3 * e ^ (3 / 4 - 8 * ε)) ≤
      d * e ^ (3 / 4 - 10 * ε) := by
    calc 527040 * (C₀ ^ 2 * K * ℓ ^ 3 * e ^ (3 / 4 - 8 * ε))
        = (527040 * (C₀ ^ 2 * K * ℓ ^ 3)) * e ^ (3 / 4 - 8 * ε) := by ring
      _ ≤ (d * e ^ (-ε / 2 - ε)) * e ^ (3 / 4 - 8 * ε) := H
      _ = d * e ^ (3 / 4 - 19 / 2 * ε) := by rw [mul_assoc, hcombined]
      _ ≤ d * e ^ (3 / 4 - 10 * ε) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)) hd.le
  have hMi : M⁻¹ ^ 3 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans hM)) (inv_le_one_of_one_le₀ hM)
  have hmass := mul_le_mul_of_nonneg_left hMi
    (show 0 ≤ 4 * C₀ ^ 2 * K * ℓ ^ 3 * e ^ (3 / 4 - 8 * ε) by positivity)
  have hnonneg : 0 ≤ C₀ ^ 2 * K * ℓ ^ 3 * e ^ (3 / 4 - 8 * ε) := by positivity
  nlinarith only [hbound, hmass, hnonneg]

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.terminalReadingCalibration'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.terminalReadingCalibration
