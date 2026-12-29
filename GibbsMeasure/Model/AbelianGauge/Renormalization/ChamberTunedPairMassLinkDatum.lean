/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairMassLink

/-!
# The hypotheses of the numerical lemmas of (M) at the native pair at displayed values

Witnesses, at non-constant data, of the hypotheses of the three numerical lemmas of
`ChamberTunedPairMassLink`:

* `AbelianGauge.toNat_intLog_inv_eq_of_mem_class_datum`: at `L = 3`, `i = 1`, `x = 1/5`;
* `AbelianGauge.exp_neg_depthLogCharge_rpow_mul_pow_le_datum`: at `L = 3`, `v_K = 1`, `p = 1/2`,
  `k = 1 < t = 2 < K = 3`, with both sides positive and distinct powers of `L`;
* `AbelianGauge.exists_chargeCeiling_massLink_datum`: at `ε = 1/200`.

The frame of `eventually_exists_chargeCeiling_chamberTunedPair_slope_one` and of
`eventually_exists_chargeCeiling_chamberTunedPair_massLink_of_reading` is the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_controlled`, witnessed by
`chamberTunedPair_controlled_frame_at_datum`; the abstract form of the reading premise is
witnessed at a non-constant flow by `abs_sub_sub_le_of_commonReading_datum`.

## References

* QED3_supplement.tex 4c4750b: l.4812–4818, proof of Proposition 6.3, Steps 5–6 l.5075–5112.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **WITNESS of the hypotheses of `toNat_intLog_inv_eq_of_mem_class`**: at `L = 3`, `i = 1` and
`x = 1/5`, `3^{-2} < 1/5 ≤ 3^{-1}`, and the index is `1`. -/
theorem toNat_intLog_inv_eq_of_mem_class_datum :
    ((3 : ℝ) ^ (1 + 1))⁻¹ < 1 / 5 ∧ (1 / 5 : ℝ) ≤ ((3 : ℝ) ^ 1)⁻¹ ∧
      (Int.log 3 ((1 / 5 : ℝ))⁻¹).toNat = 1 := by
  have h1 : ((3 : ℝ) ^ (1 + 1))⁻¹ < 1 / 5 := by norm_num
  have h2 : (1 / 5 : ℝ) ≤ ((3 : ℝ) ^ 1)⁻¹ := by norm_num
  have h := toNat_intLog_inv_eq_of_mem_class (L := 3) (by norm_num) (i := 1)
    (x := 1 / 5) (by exact_mod_cast h1) (by exact_mod_cast h2)
  exact ⟨h1, h2, by exact_mod_cast h⟩

/-- **WITNESS of the hypotheses of `exp_neg_depthLogCharge_rpow_mul_pow_le`**: at `L = 3`,
`v_K = 1`, `p = 1/2`, `k = 1`, `t = 2`, `K = 3` the hypotheses hold and the two sides are
positive. -/
theorem exp_neg_depthLogCharge_rpow_mul_pow_le_datum :
    (1 : ℕ) ≤ 2 ∧ (2 : ℕ) ≤ 3 ∧ (1 / 2 : ℝ) ≤ 2 ∧
      0 < Real.exp (-depthLogCharge 3 1 (3 - 2)) ^ (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) ^ 1 ∧
      Real.exp (-depthLogCharge 3 1 (3 - 2)) ^ (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) ^ 1 ≤
        ((3 : ℕ) : ℝ) ^ 2 * Real.exp (-depthLogCharge 3 1 (3 - 1)) ^ (1 / 2 : ℝ) :=
  ⟨by norm_num, by norm_num, by norm_num,
    mul_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) (by norm_num),
    exp_neg_depthLogCharge_rpow_mul_pow_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- **WITNESS of the hypotheses of `exists_chargeCeiling_massLink`**: at `ε = 1/200` the
hypotheses hold, and the ceiling it gives is positive. -/
theorem exists_chargeCeiling_massLink_datum :
    (0 : ℝ) < 1 / 200 ∧ (1 / 200 : ℝ) ≤ 1 / 200 ∧
      ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
        q ≤ 1 / 3 ∧ q ^ (1 / 200 : ℝ) ≤ 1 / 48 ∧
          40000 * Polymer.count₀ * q ^ (1 / 200 : ℝ) ≤ 1 ∧
          q ^ (3 / 4 - 9 * (1 / 200) : ℝ) ≤ 1 / 512 :=
  ⟨by norm_num, le_rfl, exists_chargeCeiling_massLink (by norm_num) le_rfl⟩

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.toNat_intLog_inv_eq_of_mem_class_datum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.toNat_intLog_inv_eq_of_mem_class_datum

/-- info: 'AbelianGauge.exp_neg_depthLogCharge_rpow_mul_pow_le_datum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exp_neg_depthLogCharge_rpow_mul_pow_le_datum

/-- info: 'AbelianGauge.exists_chargeCeiling_massLink_datum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_massLink_datum
