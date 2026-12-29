/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalReadingCalibration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalStopConditions
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorZero

/-!
# Calibration of the quadratic error at the native stopping scale

The first calibration of Step 9 of QED3_supplement.tex, l.4605–4607, at every
stopping scale. For each fixed size exponent `r` and field-row constant, a positive
charge ceiling makes both terminal inequalities hold. No terminal smallness premise
or mass lower bound is retained. The cube side is `L^m`, and the eigenvalue uses
`blockPenaltyCoeff L k` for every positive level `k`.

The ceiling is chosen after `r`. This does not identify it with the fixed calibrated
ceiling of the source construction.
-/

@[expose] public section

noncomputable section

open Filter Topology AffineSignedPerm

namespace AbelianGauge

open Polymer

/-- At every native stop, `ℓ³ δ ≤ 10⁻⁵ e^(3/4-10ε) d`, below one charge ceiling chosen
before the torus and mass, with `δ = 4 C₀² K_pol M⁻³ e^(3/4-8ε)` and the source harmonic
`d = (b_k⁻¹ + μ_*⁻¹)⁻¹`. The first two terminal inequalities are derived, at this same
`C₀`, by exponential decay against the stopping-scale polynomial. Every fixed `r` is allowed. -/
theorem exists_chargeCeiling_terminalReadingCalibration_stop (L m r : ℕ) (hL : 1 < L)
    {ε C₀ : ℝ} (hε : 0 < ε) (hC : 0 ≤ C₀) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (T : ℕ) (vK mbar : ℝ), 1 ≤ vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      depthSizeIndex L m r T vK 0 ≤ 0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (stopDepth L m r T vK)) ≤ ē →
      ∀ k : ℕ, 1 ≤ k →
      let s := stopDepth L m r T vK
      let v := depthLogCharge L vK s
      let ℓ := (L : ℝ) ^ (T + s)
      ℓ ^ 3 * (4 * C₀ ^ 2 * count₀ * ((L : ℝ) ^ m)⁻¹ ^ 3 *
        Real.exp (-v) ^ (3 / 4 - 8 * ε)) ≤
        1 / 10 ^ 5 * Real.exp (-v) ^ (3 / 4 - 10 * ε) *
          ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + (depthMass L mbar s)⁻¹)⁻¹ := by
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  let B : ℝ := L * (L : ℝ) ^ m
  let b : ℝ := 1 - (L : ℝ)⁻¹
  let A₁ := 8 * C₀ ^ 2 * B ^ 6 * b⁻¹
  let A₂ := 8 * C₀ ^ 2 * L * B ^ 7
  let A₃ := 4 * (2 * C₀ + count₀ + 5 * (3294 * count₀) + 6) * B ^ 3
  have hlim1 : Tendsto (fun v : ℝ ↦ A₁ * (v ^ r) ^ 6 * Real.exp (-(ε / 2) * v) +
      A₂ * (v ^ r) ^ 7 * Real.exp (-(ε / 2) * v)) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r * 6 : ℕ) (ε / 2)
      (by positivity)).const_mul A₁).add
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r * 7 : ℕ) (ε / 2)
        (by positivity)).const_mul A₂)
    simpa only [Real.rpow_natCast, pow_mul, mul_assoc, mul_zero, add_zero] using H
  have hlim2 : Tendsto (fun v : ℝ ↦ A₃ * (v ^ r) ^ 3 * Real.exp (-ε * v))
      atTop (𝓝 0) := by
    have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r * 3 : ℕ) ε hε).const_mul A₃
    simpa only [Real.rpow_natCast, pow_mul, mul_assoc, mul_zero] using H
  obtain ⟨V, hV⟩ := eventually_atTop.1
    (((tendsto_order.1 hlim1).2 1 (by norm_num)).and
      ((tendsto_order.1 hlim2).2 1 (by norm_num)))
  refine ⟨Real.exp (-max 1 V), Real.exp_pos _, fun T vK mbar hvK hscale hT hm hcharge k hk ↦ ?_⟩
  dsimp only
  let s := stopDepth L m r T vK
  let v := depthLogCharge L vK s
  let ℓ := (L : ℝ) ^ (T + s)
  have hv : max 1 V ≤ v := by
    have H := Real.exp_le_exp.1 hcharge
    change -v ≤ -max 1 V at H
    linarith only [H]
  have hv0 : 0 ≤ v := zero_le_one.trans ((le_max_left _ _).trans hv)
  obtain ⟨h1, h2⟩ := hV v ((le_max_right _ _).trans hv)
  have hpoly1 : 8 * C₀ ^ 2 * (B * v ^ r) ^ 6 * (b⁻¹ + L * (B * v ^ r)) ≤
      Real.exp (ε * v / 2) := by
    apply le_exp_of_mul_exp_neg_le_one
    calc (8 * C₀ ^ 2 * (B * v ^ r) ^ 6 * (b⁻¹ + L * (B * v ^ r))) *
          Real.exp (-(ε * v / 2))
        = A₁ * (v ^ r) ^ 6 * Real.exp (-(ε / 2) * v) +
            A₂ * (v ^ r) ^ 7 * Real.exp (-(ε / 2) * v) := by
              rw [show -(ε * v / 2) = -(ε / 2) * v by ring]
              dsimp [A₁, A₂]
              ring
      _ ≤ 1 := h1.le
  have hpoly2 : 4 * (2 * C₀ + count₀ + 5 * (3294 * count₀) + 6) *
      (B * v ^ r) ^ 3 ≤ Real.exp (ε * v) := by
    apply le_exp_of_mul_exp_neg_le_one
    calc (4 * (2 * C₀ + count₀ + 5 * (3294 * count₀) + 6) * (B * v ^ r) ^ 3) *
          Real.exp (-(ε * v)) = A₃ * (v ^ r) ^ 3 * Real.exp (-ε * v) := by
            dsimp [A₃]
            rw [neg_mul]
            ring
      _ ≤ 1 := h2.le
  have hb : 0 < b := sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)
  have hbk : 0 < blockPenaltyCoeff (L : ℝ) k :=
    hb.trans_le (sub_le_blockPenaltyCoeff hLr hk)
  have hbinv : (blockPenaltyCoeff (L : ℝ) k)⁻¹ ≤ b⁻¹ :=
    inv_anti₀ hb (sub_le_blockPenaltyCoeff hLr hk)
  have hμ := depthMass_pos hL hm s
  have hμinv : (depthMass L mbar s)⁻¹ < L * ℓ := inv_depthMass_lt hL hm T s
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ hLr.le
  have hM1 : 1 ≤ (L : ℝ) ^ m := one_le_pow₀ hLr.le
  have hℓ : ℓ ≤ B * v ^ r := by
    simpa only [B, ℓ, v, s, mul_assoc] using (stopSide_bounds hL hvK hscale hT).2.le
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ1
  have he1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hv0)
  have heq : ∀ a : ℝ, Real.exp (-v) ^ a = Real.exp (-(a * v)) := by
    intro a
    rw [← Real.exp_mul]
    congr 1
    ring
  have hT1 : 8 * C₀ ^ 2 * ℓ ^ 6 *
      (((blockPenaltyCoeff (L : ℝ) k)⁻¹ + (depthMass L mbar s)⁻¹)⁻¹)⁻¹ ≤
        Real.exp (-v) ^ (-ε / 2) := by
    rw [inv_inv, heq]
    have hsum : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + (depthMass L mbar s)⁻¹ ≤
        b⁻¹ + L * (B * v ^ r) := add_le_add hbinv
      (hμinv.le.trans (mul_le_mul_of_nonneg_left hℓ (by positivity)))
    calc 8 * C₀ ^ 2 * ℓ ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + (depthMass L mbar s)⁻¹)
        ≤ 8 * C₀ ^ 2 * (B * v ^ r) ^ 6 * (b⁻¹ + L * (B * v ^ r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓ 6) (by positivity))
            hsum (by positivity) (by positivity)
      _ ≤ Real.exp (ε * v / 2) := hpoly1
      _ = _ := by congr 1; ring
  have hcount : 0 ≤ count₀ := by unfold count₀; positivity
  have hT2 : 4 * (2 * C₀ + count₀ + 5 * (3294 * count₀) + 6) * ℓ ^ 3 ≤
      Real.exp (-v) ^ (-ε) := by
    rw [heq]
    calc 4 * (2 * C₀ + count₀ + 5 * (3294 * count₀) + 6) * ℓ ^ 3
        ≤ 4 * (2 * C₀ + count₀ + 5 * (3294 * count₀) + 6) * (B * v ^ r) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓ 3) (by positivity)
      _ ≤ Real.exp (ε * v) := hpoly2
      _ = _ := by congr 1; ring
  exact terminalReadingCalibration (Real.exp_pos _) he1 hε.le hC hcount hcount hℓ1 hM1
    (inv_pos.2 (add_pos (inv_pos.2 hbk) (inv_pos.2 hμ))) hT1 hT2

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.exists_chargeCeiling_terminalReadingCalibration_stop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_terminalReadingCalibration_stop
