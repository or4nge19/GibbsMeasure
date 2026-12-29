/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellPhotonBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceProjectedScalarBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopSmallnessScales
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStopScales
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonWitness

/-!
# The scalar rows of the one-cell logarithm at the photon base, at the reference stop

QED3.tex 31a47c5 prop:interacting-one-cell (eq:interacting-one-cell-conditions l.18188–18192),
prop:interacting-factor (eq:interacting-factor-conditions l.18080–18083), the fourth stop condition
(l.14838), the photon-domain condition (l.6245) and the mass window (eq:rgfl-common-bounds
l.13756–13762), at the reference stop of prop:rgfl-scales (l.13403–13431, eq:rgfl-reference-stop
l.13484–13491): the closed scalar hypotheses of `exists_oneCellLog_referenceStop_photonBase` whose
satisfiability depends on the side `ℓ_*`, the stop charge `e_*` and the stop mass `μ_*` (ruling
454: REGIME-DEPENDENT) hold together, eventually in the block exponent `m`, below one charge
ceiling, at the leaf's data. The side is `M v_*² ≤ ℓ_* < L M v_*²` (`M = L^m`), so every such row is
a polynomial in `v_*` against a power of `e_* = e^{-v_*}`.

* `eventually_oneCellLog_photonBase_massScalars`, `eventually_oneCellLog_photonBase_stripScalars`,
  `eventually_oneCellLog_photonBase_sideScalars`, `eventually_oneCellLog_photonBase_tauScalar`:
  the rows in the log-charge `v`, eventually.
* `pow_three_div_add_le_of_mesh`: the cube `(D/a_* + 2M + 4)³` at the stop mesh.
* `eventually_oneCellLog_photonBase_stopScalars`: all rows at one threshold in `v`.
* `eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData`: the joint regime
  theorem at the leaf's data.
* `sum_norm_bondHopping_neg_transpose_chamberGamma_standard_last_le`: the hopping bound `h'`.
* `exists_oneCellLog_photonBase_stopRows_leafData_witness`: its conclusions together at one
  datum.
* `photonBound_basePoint_add_dirConst_witness`: a witness of the photon bound at the base point.
* `chamberTerminalDensity_probeRatio_sub_gradient_witness`: a witness of the probe ratio at the
  vacuum family and a genuine gauge change.
* `exists_analyticOnNhd_chamberStepInteraction_probe_witness`: a witness of the interaction along
  one probe on a disc of invertibility.

## References

* QED3.tex 31a47c5: l.6245, l.13403–13431, l.13484–13491, l.13756–13762, l.14838,
  l.18080–18083, l.18188–18192, l.21046–21052.
-/

@[expose] public section

noncomputable section

open Filter Topology LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction Polymer

/-- **The mass rows of the one-cell logarithm at the photon base hold for every large log-charge**
(the rows of `exists_oneCellLog_referenceStop_photonBase` that read the mass `μ`; the window
`μ > L^{-3}` is that of the stop, QED3.tex 31a47c5 l.21046–21052): for `L > 1` and `ε > 0`, for all
large `v`, with `e = e^{-v}`, at every `μ > L^{-3}`: `2 ((1 - L⁻¹)⁻¹ + 4/μ) (1328 𝒮²) e^{2ε} ≤ 1/2`,
`48 e^{2ε} ≤ μ` and the first row at `𝒮_F`. Proof: `4/μ ≤ 4 L³` and `e^{2ε} → 0`
(`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`). -/
theorem eventually_oneCellLog_photonBase_massScalars {Lr ε S SF : ℝ} (hL : 1 < Lr)
    (hε : 0 < ε) :
    ∀ᶠ v in atTop, ∀ μ : ℝ, Lr⁻¹ ^ 3 < μ →
      2 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * S ^ 2) * Real.exp (-v) ^ (2 * ε) ≤ 1 / 2 ∧
      48 * Real.exp (-v) ^ (2 * ε) ≤ μ ∧
      2 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * SF ^ 2) * Real.exp (-v) ^ (2 * ε) ≤ 1 / 2 := by
  have hL0 : 0 < Lr := by linarith
  have hLi : 0 < Lr⁻¹ ^ 3 := pow_pos (inv_pos.2 hL0) 3
  have key : ∀ (A : ℝ) {b : ℝ}, 0 < b → ∀ᶠ v in atTop, A * Real.exp (-v) ^ (2 * ε) ≤ b := by
    intro A b hb
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2 * ε) (by linarith)).const_mul A
    rw [mul_zero] at h
    filter_upwards [h.eventually (eventually_le_nhds hb)] with v hv
    rw [Real.rpow_zero, one_mul] at hv
    rw [← Real.exp_mul, show -v * (2 * ε) = -(2 * ε) * v by ring]
    exact hv
  filter_upwards [key (2 * ((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * (1328 * S ^ 2))
      (by norm_num : (0 : ℝ) < 1 / 2), key 48 hLi,
    key (2 * ((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * (1328 * SF ^ 2))
      (by norm_num : (0 : ℝ) < 1 / 2)] with v h1 h2 h3
  intro μ hμ
  have hμ0 : 0 < μ := hLi.trans hμ
  have h4 : 4 / μ ≤ 4 * Lr ^ 3 := by
    rw [div_le_iff₀ hμ0]
    have h6 : Lr ^ 3 * Lr⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hL0.ne', one_pow]
    have h5 : Lr ^ 3 * Lr⁻¹ ^ 3 ≤ Lr ^ 3 * μ :=
      mul_le_mul_of_nonneg_left hμ.le (pow_nonneg hL0.le 3)
    linarith
  refine ⟨?_, h2.trans hμ.le, ?_⟩
  · calc 2 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * S ^ 2) * Real.exp (-v) ^ (2 * ε) ≤
          2 * ((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * (1328 * S ^ 2) * Real.exp (-v) ^ (2 * ε) := by
          gcongr
      _ ≤ 1 / 2 := h1
  · calc 2 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * SF ^ 2) * Real.exp (-v) ^ (2 * ε) ≤
          2 * ((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * (1328 * SF ^ 2) * Real.exp (-v) ^ (2 * ε) := by
          gcongr
      _ ≤ 1 / 2 := h3

/-- **The strip rows of the one-cell logarithm at the photon base hold for every large
log-charge** (QED3.tex 31a47c5 eq:interacting-one-cell-conditions l.18188–18192, the strip constant
`c_s` of `exists_oneCellLog_referenceStop_photonBase`): for `ε > 0`, `0 ≤ h ≤ 6`,
`0 ≤ c_s ≤ 1/8` with `584 𝒮 c_s ≤ 1`, for all large `v`, with `e = e^{-v}`: `c_s + e^{3ε} ≤ 1/4`,
`exp(c_s + e^{3ε}) h ≤ 8` and `146 (c_s + e^{3ε}) 𝒮 ≤ 1/2`. Proof: `e^{3ε} ≤ 1/8`,
`146 𝒮 e^{3ε} ≤ 1/4`, and `exp x ≤ 1/(1 - x) ≤ 4/3` at `0 ≤ x ≤ 1/4`
(`Real.exp_bound_div_one_sub_of_interval`). -/
theorem eventually_oneCellLog_photonBase_stripScalars {ε S hop cs : ℝ} (hε : 0 < ε)
    (hhop : 0 ≤ hop) (hhop6 : hop ≤ 6) (hcs : 0 ≤ cs) (hcs8 : cs ≤ 1 / 8)
    (hcsS : 584 * S * cs ≤ 1) :
    ∀ᶠ v in atTop, cs + Real.exp (-v) ^ (3 * ε) ≤ 1 / 4 ∧
      Real.exp (cs + Real.exp (-v) ^ (3 * ε)) * hop ≤ 8 ∧
      146 * (cs + Real.exp (-v) ^ (3 * ε)) * S ≤ 1 / 2 := by
  have key : ∀ (A : ℝ) {b : ℝ}, 0 < b → ∀ᶠ v in atTop, A * Real.exp (-v) ^ (3 * ε) ≤ b := by
    intro A b hb
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (3 * ε) (by linarith)).const_mul A
    rw [mul_zero] at h
    filter_upwards [h.eventually (eventually_le_nhds hb)] with v hv
    rw [Real.rpow_zero, one_mul] at hv
    rw [← Real.exp_mul, show -v * (3 * ε) = -(3 * ε) * v by ring]
    exact hv
  filter_upwards [key 1 (by norm_num : (0 : ℝ) < 1 / 8),
    key (146 * S) (by norm_num : (0 : ℝ) < 1 / 4)] with v h1 h2
  have hq0 : 0 ≤ Real.exp (-v) ^ (3 * ε) := Real.rpow_nonneg (Real.exp_pos _).le _
  rw [one_mul] at h1
  have hx : cs + Real.exp (-v) ^ (3 * ε) ≤ 1 / 4 := by linarith
  refine ⟨hx, ?_, ?_⟩
  · have he := Real.exp_bound_div_one_sub_of_interval (x := cs + Real.exp (-v) ^ (3 * ε))
      (by linarith) (by linarith)
    have h43 : 1 / (1 - (cs + Real.exp (-v) ^ (3 * ε))) ≤ 4 / 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc Real.exp (cs + Real.exp (-v) ^ (3 * ε)) * hop ≤ 4 / 3 * 6 :=
          mul_le_mul (he.trans h43) hhop6 hhop (by norm_num)
      _ = 8 := by norm_num
  · linarith

/-- **The side rows of the one-cell logarithm at the photon base hold for every large log-charge**
(QED3.tex 31a47c5: the first factor condition of eq:interacting-factor-conditions l.18080–18083 with
`C_r = 4 C_R`, a row in the shape of the stop condition l.14836 (its `C_0` read as `4 C_R`) and
`c_fl = 0`, the fourth stop condition l.14838 at `p_t = v^{19}`, and `1 ≤ c_s ℓ`): for `L > 1`,
`M ≥ 1`, `0 < ε < 1/4`, nonnegative `C_R`, `C₀`, `c₀` and `c_s > 0`, for all large `v`, with
`e = e^{-v}`, at every side `M v² ≤ ℓ < L M v²` and every `μ > L^{-3}`: `1 ≤ c_s ℓ`,
`4 (4 C_R) ℓ³ ((1 - L⁻¹)⁻¹ + 4/μ) ≤ e^{-1/4+ε}`, `4 (2 (4 C_R) + c₀ + 5·0 + 6) ℓ³ ≤ e^{-ε}` and
`4 C₀ ℓ² v^{19} ≤ e^{-ε}`. Proof: `ℓ ≤ L M v²` turns each row into `C v^n ≤ e^{a v}` with `a > 0`
(`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`); `ℓ ≥ v² ≥ v ≥ c_s⁻¹`. -/
theorem eventually_oneCellLog_photonBase_sideScalars {Lr M ε CR C₀ c₀ cs : ℝ} (hL : 1 < Lr)
    (hM : 1 ≤ M) (hε : 0 < ε) (hε4 : ε < 1 / 4) (hCR : 0 ≤ CR) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀)
    (hcs : 0 < cs) :
    ∀ᶠ v in atTop, ∀ l μ : ℝ, M * v ^ 2 ≤ l → l < Lr * M * v ^ 2 → Lr⁻¹ ^ 3 < μ →
      1 ≤ cs * l ∧
      4 * (4 * CR) * l ^ 3 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) ≤ Real.exp (-v) ^ (-(1 / 4) + ε) ∧
      4 * (2 * (4 * CR) + c₀ + 5 * 0 + 6) * l ^ 3 ≤ Real.exp (-v) ^ (-ε) ∧
      4 * C₀ * l ^ 2 * v ^ 19 ≤ Real.exp (-v) ^ (-ε) := by
  have hL0 : 0 < Lr := by linarith
  have hLi : 0 < Lr⁻¹ ^ 3 := pow_pos (inv_pos.2 hL0) 3
  have hb : 0 < 1 - Lr⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL)
  have hLM : 0 ≤ Lr * M := mul_nonneg hL0.le (by linarith)
  have key : ∀ (A : ℝ) (n : ℕ) {r : ℝ}, 0 < r →
      ∀ᶠ v in atTop, A * v ^ n ≤ Real.exp (-v) ^ (-r) := by
    intro A n r hr
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n r hr).const_mul A
    rw [mul_zero] at h
    filter_upwards [h.eventually (eventually_le_nhds one_pos)] with v hv
    rw [Real.rpow_natCast] at hv
    rw [← Real.exp_mul, show -v * -r = r * v by ring]
    have he : Real.exp (-r * v) * Real.exp (r * v) = 1 := by
      rw [← Real.exp_add, show -r * v + r * v = 0 by ring, Real.exp_zero]
    calc A * v ^ n = A * (v ^ n * Real.exp (-r * v)) * Real.exp (r * v) := by
          linear_combination (-(A * v ^ n)) * he
      _ ≤ 1 * Real.exp (r * v) := mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
      _ = Real.exp (r * v) := one_mul _
  filter_upwards [key (4 * (4 * CR) * (Lr * M) ^ 3 * ((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3)) 6
      (r := 1 / 4 - ε) (by linarith),
    key (4 * (2 * (4 * CR) + c₀ + 5 * 0 + 6) * (Lr * M) ^ 3) 6 hε,
    key (4 * C₀ * (Lr * M) ^ 2) 23 hε, eventually_ge_atTop (max 1 cs⁻¹)] with v h10 h11 h19 hv
  intro l μ hl1 hl2 hμ
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv
  have hvc : cs⁻¹ ≤ v := (le_max_right _ _).trans hv
  have hv0 : 0 ≤ v := by linarith
  have hvv : v ≤ v ^ 2 := by nlinarith
  have hMv : v ^ 2 ≤ M * v ^ 2 := le_mul_of_one_le_left (sq_nonneg v) hM
  have hl0 : 0 ≤ l := (sq_nonneg v).trans (hMv.trans hl1)
  have hμ0 : 0 < μ := hLi.trans hμ
  have h4 : 4 / μ ≤ 4 * Lr ^ 3 := by
    rw [div_le_iff₀ hμ0]
    have h6 : Lr ^ 3 * Lr⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hL0.ne', one_pow]
    have h5 : Lr ^ 3 * Lr⁻¹ ^ 3 ≤ Lr ^ 3 * μ :=
      mul_le_mul_of_nonneg_left hμ.le (pow_nonneg hL0.le 3)
    linarith
  have hK0 : 0 ≤ (1 - Lr⁻¹)⁻¹ + 4 / μ :=
    add_nonneg (inv_nonneg.2 hb.le) (div_nonneg (by norm_num) hμ0.le)
  have hl3 : l ^ 3 ≤ (Lr * M) ^ 3 * v ^ 6 :=
    calc l ^ 3 ≤ (Lr * M * v ^ 2) ^ 3 := pow_le_pow_left₀ hl0 hl2.le 3
      _ = (Lr * M) ^ 3 * v ^ 6 := by ring
  have hl2' : l ^ 2 ≤ (Lr * M) ^ 2 * v ^ 4 :=
    calc l ^ 2 ≤ (Lr * M * v ^ 2) ^ 2 := pow_le_pow_left₀ hl0 hl2.le 2
      _ = (Lr * M) ^ 2 * v ^ 4 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (1 : ℝ) = cs * cs⁻¹ := (mul_inv_cancel₀ hcs.ne').symm
      _ ≤ cs * l := mul_le_mul_of_nonneg_left (hvc.trans (hvv.trans (hMv.trans hl1))) hcs.le
  · rw [show -(1 / 4) + ε = -(1 / 4 - ε) by ring]
    refine le_trans ?_ h10
    calc 4 * (4 * CR) * l ^ 3 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) ≤
          4 * (4 * CR) * ((Lr * M) ^ 3 * v ^ 6) * ((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl3 (by linarith)) (by linarith) hK0
            (mul_nonneg (by linarith) (mul_nonneg (pow_nonneg hLM 3) (by positivity)))
      _ = _ := by ring
  · refine le_trans ?_ h11
    calc 4 * (2 * (4 * CR) + c₀ + 5 * 0 + 6) * l ^ 3 ≤
          4 * (2 * (4 * CR) + c₀ + 5 * 0 + 6) * ((Lr * M) ^ 3 * v ^ 6) :=
          mul_le_mul_of_nonneg_left hl3 (by linarith)
      _ = _ := by ring
  · refine le_trans ?_ h19
    calc 4 * C₀ * l ^ 2 * v ^ 19 ≤ 4 * C₀ * ((Lr * M) ^ 2 * v ^ 4) * v ^ 19 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2' (by linarith))
            (pow_nonneg hv0 19)
      _ = _ := by ring

/-- **The `τ_s` row of the one-cell logarithm at the photon base holds for every large
log-charge** (QED3.tex 31a47c5 eq:interacting-one-cell-conditions l.18188–18192): for `L > 1`,
`M ≥ 1`, `ε > 0`, `P ≥ 0` and `c_s > 0`, for all large `v`, with `e = e^{-v}`, at every side
`ℓ ≥ M v²`, every `μ > L^{-3}` and every `0 ≤ p ≤ P`:
`52 (16 ((1 - L⁻¹)⁻¹ + 4/μ) (1328 𝒮²) p e^{2ε}) e^{-c_s ℓ} ≤ e^{1/4-9ε}`. Proof: the left side is
at most `C e^{-c_s ℓ}` with `C` free of `v`; `c_s ℓ ≥ c_s v² ≥ (5/4) v` and `C e^{-v} ≤ 1` for large
`v`. -/
theorem eventually_oneCellLog_photonBase_tauScalar {Lr M ε S P cs : ℝ} (hL : 1 < Lr)
    (hM : 1 ≤ M) (hε : 0 < ε) (hP : 0 ≤ P) (hcs : 0 < cs) :
    ∀ᶠ v in atTop, ∀ l μ p3 : ℝ, M * v ^ 2 ≤ l → Lr⁻¹ ^ 3 < μ → 0 ≤ p3 → p3 ≤ P →
      52 * (16 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * S ^ 2) * p3 * Real.exp (-v) ^ (2 * ε)) *
          Real.exp (-(cs * l)) ≤ Real.exp (-v) ^ (1 / 4 - 9 * ε) := by
  have hL0 : 0 < Lr := by linarith
  have hLi : 0 < Lr⁻¹ ^ 3 := pow_pos (inv_pos.2 hL0) 3
  have hb : 0 < 1 - Lr⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL)
  have hK₀ : 0 ≤ (1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3 :=
    add_nonneg (inv_nonneg.2 hb.le) (mul_nonneg (by norm_num) (pow_nonneg hL0.le 3))
  have hC : 0 ≤ 52 * 16 * 1328 * S ^ 2 * (((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * P) :=
    mul_nonneg (by positivity) (mul_nonneg hK₀ hP)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 1 one_pos).const_mul
    (52 * 16 * 1328 * S ^ 2 * (((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * P))
  rw [mul_zero] at h
  filter_upwards [h.eventually (eventually_le_nhds one_pos),
    eventually_ge_atTop (max 1 (5 / 4 / cs))] with v h1 hv
  rw [Real.rpow_zero, one_mul] at h1
  intro l μ p3 hl hμ hp0 hp
  have hv1 : 1 ≤ v := (le_max_left _ _).trans hv
  have hvc : 5 / 4 / cs ≤ v := (le_max_right _ _).trans hv
  have hv0 : 0 ≤ v := by linarith
  have hμ0 : 0 < μ := hLi.trans hμ
  have h4 : 4 / μ ≤ 4 * Lr ^ 3 := by
    rw [div_le_iff₀ hμ0]
    have h6 : Lr ^ 3 * Lr⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hL0.ne', one_pow]
    have h5 : Lr ^ 3 * Lr⁻¹ ^ 3 ≤ Lr ^ 3 * μ :=
      mul_le_mul_of_nonneg_left hμ.le (pow_nonneg hL0.le 3)
    linarith
  have hK0 : 0 ≤ (1 - Lr⁻¹)⁻¹ + 4 / μ :=
    add_nonneg (inv_nonneg.2 hb.le) (div_nonneg (by norm_num) hμ0.le)
  have hq1 : Real.exp (-v) ^ (2 * ε) ≤ 1 :=
    Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 hv0)) (by linarith)
  have a1 : ((1 - Lr⁻¹)⁻¹ + 4 / μ) * p3 ≤ ((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * P :=
    mul_le_mul (by linarith) hp hp0 hK₀
  have a2 : ((1 - Lr⁻¹)⁻¹ + 4 / μ) * p3 * Real.exp (-v) ^ (2 * ε) ≤
      ((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * P :=
    (mul_le_of_le_one_right (mul_nonneg hK0 hp0) hq1).trans a1
  have b1 : v ^ 2 ≤ l := (le_mul_of_one_le_left (sq_nonneg v) hM).trans hl
  have b2 : 5 / 4 ≤ cs * v := by
    rw [div_le_iff₀ hcs] at hvc
    linarith
  have b3 : 5 / 4 * v ≤ cs * l :=
    calc 5 / 4 * v ≤ cs * v * v := mul_le_mul_of_nonneg_right b2 hv0
      _ = cs * v ^ 2 := by ring
      _ ≤ cs * l := mul_le_mul_of_nonneg_left b1 hcs.le
  have hE : Real.exp (-(cs * l)) ≤ Real.exp (-1 * v) * Real.exp (-v * (1 / 4 - 9 * ε)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg hε.le hv0
    linarith
  calc 52 * (16 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * S ^ 2) * p3 * Real.exp (-v) ^ (2 * ε)) *
        Real.exp (-(cs * l)) =
        52 * 16 * 1328 * S ^ 2 * (((1 - Lr⁻¹)⁻¹ + 4 / μ) * p3 * Real.exp (-v) ^ (2 * ε)) *
          Real.exp (-(cs * l)) := by ring
    _ ≤ 52 * 16 * 1328 * S ^ 2 * (((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * P) * Real.exp (-(cs * l)) := by
        gcongr
    _ ≤ 52 * 16 * 1328 * S ^ 2 * (((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * P) *
          (Real.exp (-1 * v) * Real.exp (-v * (1 / 4 - 9 * ε))) :=
        mul_le_mul_of_nonneg_left hE hC
    _ = 52 * 16 * 1328 * S ^ 2 * (((1 - Lr⁻¹)⁻¹ + 4 * Lr ^ 3) * P) * Real.exp (-1 * v) *
          Real.exp (-v * (1 / 4 - 9 * ε)) := by ring
    _ ≤ 1 * Real.exp (-v * (1 / 4 - 9 * ε)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-v) ^ (1 / 4 - 9 * ε) := by rw [one_mul, Real.exp_mul]

/-- **The cube of the probe term at the stop mesh** (the factor `(D/a_* + 2M + 4)³` of the `τ_s`
row, QED3.tex 31a47c5 l.18188–18192, at the stop mesh `a_* ∈ {h/L, h/L²}` of
`exists_chargeCeiling_stopSmallness_referenceStop`): for `L ≥ 1`, `h ≥ 1`, `D, M ≥ 0`:
`0 ≤ (D/a + 2M + 4)³ ≤ (D L² + 2M + 4)³`. -/
theorem pow_three_div_add_le_of_mesh {Lr h a D M : ℝ} (hL : 1 ≤ Lr) (hh : 1 ≤ h) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (ha : a = h / Lr ∨ a = h / Lr ^ 2) :
    0 ≤ (D / a + 2 * M + 4) ^ 3 ∧ (D / a + 2 * M + 4) ^ 3 ≤ (D * Lr ^ 2 + 2 * M + 4) ^ 3 := by
  have hL0 : 0 < Lr := by linarith
  have ha0 : 0 ≤ a := by
    rcases ha with rfl | rfl
    · exact div_nonneg (by linarith) hL0.le
    · exact div_nonneg (by linarith) (by positivity)
  have hx : D / a ≤ D * Lr ^ 2 := by
    rcases ha with rfl | rfl
    · rw [div_div_eq_mul_div]
      calc D * Lr / h ≤ D * Lr := div_le_self (mul_nonneg hD hL0.le) hh
        _ ≤ D * Lr ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hD
    · rw [div_div_eq_mul_div]
      exact div_le_self (mul_nonneg hD (by positivity)) hh
  have h0 : 0 ≤ D / a + 2 * M + 4 := by
    have := div_nonneg hD ha0
    linarith
  exact ⟨pow_nonneg h0 3, pow_le_pow_left₀ h0 (by linarith) 3⟩

/-- **All the regime-dependent scalar rows of the one-cell logarithm at the photon base hold for
every large log-charge** (the closed hypotheses of `exists_oneCellLog_referenceStop_photonBase` that
read the side, the stop charge and the stop mass, in its order; QED3.tex 31a47c5
eq:interacting-one-cell-conditions l.18188–18192, eq:interacting-factor-conditions l.18080–18083,
the fourth stop condition l.14838): at strip constants `0 < c_s ≤ 1/8` with `584 𝒮 c_s ≤ 1` and
`c_s (2 √(h h') + 6) ≤ L^{-3}/2`, `0 ≤ h ≤ 6`, for all large `v`, with `e = e^{-v}`, at every side
`M v² ≤ ℓ < L M v²`, every `μ > L^{-3}` and every `0 ≤ p ≤ P`: the eighteen rows below. Proof: the
four groups above and `eventually_oneCellLog_photonBase_chargeConditions` composed with
`e^{-v} → 0⁺`. The cube fit and the photon-domain row are not here: at the stop they are
`thirteen_mul_le_of_mul_eq` and `exists_chargeCeiling_mul_neg_log_rpow_le_connectionThreshold`. -/
theorem eventually_oneCellLog_photonBase_stopScalars
    {Lr M ε S SF Ss CR C₀ cδ c₀ P hop hop' cs : ℝ}
    (hL : 1 < Lr) (hM : 1 ≤ M) (hε : 0 < ε) (hε36 : ε < 1 / 36) (hCR : 0 ≤ CR) (hC₀ : 0 ≤ C₀)
    (hc₀ : 0 ≤ c₀) (hP : 0 ≤ P) (hcδ : 0 < cδ) (hhop : 0 ≤ hop) (hhop6 : hop ≤ 6) (hcs : 0 < cs)
    (hcs8 : cs ≤ 1 / 8) (hcsS : 584 * S * cs ≤ 1)
    (hcsh : cs * (2 * √(hop * hop') + 6) ≤ Lr⁻¹ ^ 3 / 2) :
    ∀ᶠ v in atTop, ∀ l μ p3 : ℝ, M * v ^ 2 ≤ l → l < Lr * M * v ^ 2 → Lr⁻¹ ^ 3 < μ → 0 ≤ p3 →
      p3 ≤ P →
      2 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * S ^ 2) * Real.exp (-v) ^ (2 * ε) ≤ 1 / 2 ∧
      48 * Real.exp (-v) ^ (2 * ε) ≤ μ ∧ cs * (2 * √(hop * hop') + 6) ≤ μ / 2 ∧
      cs + Real.exp (-v) ^ (3 * ε) ≤ 1 / 4 ∧ Real.exp (cs + Real.exp (-v) ^ (3 * ε)) * hop ≤ 8 ∧
      146 * (cs + Real.exp (-v) ^ (3 * ε)) * S ≤ 1 / 2 ∧ 1 ≤ cs * l ∧
      Real.exp (-v) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
      52 * (16 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * S ^ 2) * p3 * Real.exp (-v) ^ (2 * ε)) *
          Real.exp (-(cs * l)) ≤ Real.exp (-v) ^ (1 / 4 - 9 * ε) ∧
      4 * (4 * CR) * l ^ 3 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) ≤ Real.exp (-v) ^ (-(1 / 4) + ε) ∧
      4 * (2 * (4 * CR) + c₀ + 5 * 0 + 6) * l ^ 3 ≤ Real.exp (-v) ^ (-ε) ∧
      Real.exp (-v) ^ (1 - ε) ≤ 2 * cδ ∧ Real.exp (-v) ^ (3 * ε) ≤ cδ ∧
      2 * ((1 - Lr⁻¹)⁻¹ + 4 / μ) * (1328 * SF ^ 2) * Real.exp (-v) ^ (2 * ε) ≤ 1 / 2 ∧
      146 * Real.exp (-v) ^ (3 * ε) * Ss ≤ 1 / 2 ∧ 3 * M * Real.exp (-v) ^ (3 * ε) ≤ 1 ∧
      146 * (Real.exp (-v) ^ (1 - ε) / 2) * max S (2 * Ss) ≤ 1 / 2 ∧
      4 * C₀ * l ^ 2 * v ^ 19 ≤ Real.exp (-v) ^ (-ε) := by
  filter_upwards [eventually_oneCellLog_photonBase_massScalars (S := S) (SF := SF) hL hε,
    eventually_oneCellLog_photonBase_stripScalars hε hhop hhop6 hcs.le hcs8 hcsS,
    eventually_oneCellLog_photonBase_sideScalars hL hM hε (by linarith) hCR hC₀ hc₀ hcs,
    eventually_oneCellLog_photonBase_tauScalar (S := S) hL hM hε hP hcs,
    (Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot).eventually
      (eventually_oneCellLog_photonBase_chargeConditions (S := S) (Ss := Ss) (M := M) hcδ hε
        hε36)] with v Hm Hs Hl Ht Hc
  intro l μ p3 hl1 hl2 hμ hp0 hp
  have hm := Hm μ hμ
  have hs := Hl l μ hl1 hl2 hμ
  have hc : Real.exp (-v) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧ Real.exp (-v) ^ (1 - ε) ≤ 2 * cδ ∧
      Real.exp (-v) ^ (3 * ε) ≤ cδ ∧ 146 * Real.exp (-v) ^ (3 * ε) * Ss ≤ 1 / 2 ∧
      3 * M * Real.exp (-v) ^ (3 * ε) ≤ 1 ∧
      146 * (Real.exp (-v) ^ (1 - ε) / 2) * max S (2 * Ss) ≤ 1 / 2 := Hc
  exact ⟨hm.1, hm.2.1, by linarith [hcsh, hμ], Hs.1, Hs.2.1, Hs.2.2, hs.1, hc.1,
    Ht l μ p3 hl1 hμ hp0 hp, hs.2.1, hs.2.2.1, hc.2.1, hc.2.2.1, hm.2.2, hc.2.2.2.1,
    hc.2.2.2.2.1, hc.2.2.2.2.2, hs.2.2.2⟩

/-- WEAKER THAN THE PRINT, said first: the constants `𝒮, 𝒮_F, 𝒮_s, C_R, C₀, C_d, γ_d, c_δ` of
`exists_oneCellLog_referenceStop_photonBase` and the hopping bound `h ≤ 6` are binders fixed before
the strip constant and the ceiling (the g package produces them; at the leaf `h = h' = 3(ρ + 1)`);
`D = 2r + 4`, `μ_m = μ_*`, `p_t = v_*^{19}`, `ε = ε̄`; the frame's own regime rows (the scale data,
the level data, the probe) are those of the frame's leaf regime theorem
(`ReferenceFrameClosedConditionsLeafData`, QED-TWIN's branch) and are not repeated here.
**The joint regime theorem of the one-cell logarithm at the photon base, at the leaf's data**
(ruling 454; QED3.tex 31a47c5 eq:interacting-one-cell-conditions l.18188–18192,
eq:interacting-factor-conditions l.18080–18083, l.14838, l.6245, eq:rgfl-common-bounds
l.13756–13762, at the reference stop of prop:rgfl-scales l.13403–13431 and eq:rgfl-reference-stop
l.13484–13491), a THEOREM: no premise is another statement's conclusion. For `0 < ρ < 1`, odd `L`
with `61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` and a reflection eigenbasis, eventually in `m`, for every
`0 < m̄ ≤ 1`, `r ≥ 0` and the constants, there are a strip constant `c_s` and ONE ceiling `e₀ > 0`
such that for every charge `0 < e ≤ e₀` and every leaf datum (`v_K = -log(e√h)`,
`T_r + 1 = m + i_0`, `K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`), at the stop `k₀ + 1 = k_*` with `η = L^{-N}`,
`e_* = e^{-v_*}`, `v_* = v̂_{K-k_*}`, `μ_* = L^{k_*} μ̂_K`, `ℓ_* = L (L^m K'_{k_*})`: the mass
window `|m_i| ≤ e_i^{3/4-8ε̄}` (`i ≤ k_*`) at the tuned pair, `μ_* > 0`, the cube fit,
`p_t ≥ 0`, the photon-domain row and the eighteen rows of
`eventually_oneCellLog_photonBase_stopScalars`, in the tokens of
`exists_oneCellLog_referenceStop_photonBase` (its `q (k₀ + 1)` is `e_*`). Proof: the
ceilings of `exists_chargeCeiling_leafData_regime`,
`eventually_exists_chargeCeiling_projectedScalarBounds`,
`exists_chargeCeiling_mul_neg_log_rpow_le_connectionThreshold`,
`exists_chargeCeiling_stopSmallness_referenceStop` (the mesh) and the threshold of
`eventually_oneCellLog_photonBase_stopScalars` (`v_* ≥ v_K`); the side and the mass from
`stopLevel_scales_of_three_le` (`M v_*² ≤ ℓ_* < L M v_*²`, `μ_* > L^{-3}`). No mass gap is
claimed. -/
theorem eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {L : ℕ} [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE) :
    ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ r : ℝ, 0 ≤ r →
    ∀ 𝒮 𝒮F 𝒮s CR C₀ Cdm γdm cδ hop hop' : ℝ, 0 ≤ 𝒮 → 0 ≤ CR → 0 ≤ C₀ → 0 ≤ Cdm →
      0 < γdm → 0 < cδ → 0 ≤ hop → hop ≤ 6 →
    ∃ cs : ℝ, 0 < cs ∧ cs ≤ 1 / 8 ∧ ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (vK : ℝ) (Tr N K : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK →
    let η : ℝ := (L : ℝ) ^ (-(N : ℤ))
    let qs : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))
    let vt : ℝ := depthLogCharge L vK (K - (k₀ + 1))
    let μm : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let Nt : ℝ := ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ)
    let pβ : ℝ := ((2 * r + 4) / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    (∀ i ≤ k₀ + 1, |(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
          bE mbar ((9 : ℕ) : ℝ) 2).1 i).1| ≤
      Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * orderedEpsilon)) ∧
    0 < μm ∧
    13 * ((2 * L + 1) * L ^ m) ≤ 3 * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) ∧
    0 ≤ vt ^ 19 ∧
    8 * (photonLocalConst Cdm γdm L ((L ^ m : ℕ) : ℝ) * vt ^ 19) ≤
      connectionThreshold qs orderedEpsilon 3 ∧
    2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * qs ^ (2 * orderedEpsilon) ≤ 1 / 2 ∧
    48 * qs ^ (2 * orderedEpsilon) ≤ μm ∧ cs * (2 * √(hop * hop') + 6) ≤ μm / 2 ∧
    cs + qs ^ (3 * orderedEpsilon) ≤ 1 / 4 ∧
    Real.exp (cs + qs ^ (3 * orderedEpsilon)) * hop ≤ 8 ∧
    146 * (cs + qs ^ (3 * orderedEpsilon)) * 𝒮 ≤ 1 / 2 ∧ 1 ≤ cs * Nt ∧
    qs ^ (1 / 4 - 9 * orderedEpsilon) ≤ 1 / 8 ∧
    52 * (16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * pβ *
        qs ^ (2 * orderedEpsilon)) * Real.exp (-(cs * Nt)) ≤
      qs ^ (1 / 4 - 9 * orderedEpsilon) ∧
    4 * (4 * CR) * Nt ^ 3 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) ≤ qs ^ (-(1 / 4) + orderedEpsilon) ∧
    4 * (2 * (4 * CR) + count₀ + 5 * 0 + 6) * Nt ^ 3 ≤ qs ^ (-orderedEpsilon) ∧
    qs ^ (1 - orderedEpsilon) ≤ 2 * cδ ∧ qs ^ (3 * orderedEpsilon) ≤ cδ ∧
    2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮F ^ 2) * qs ^ (2 * orderedEpsilon) ≤ 1 / 2 ∧
    146 * qs ^ (3 * orderedEpsilon) * 𝒮s ≤ 1 / 2 ∧
    3 * ((L ^ m : ℕ) : ℝ) * qs ^ (3 * orderedEpsilon) ≤ 1 ∧
    146 * (qs ^ (1 - orderedEpsilon) / 2) * max 𝒮 (2 * 𝒮s) ≤ 1 / 2 ∧
    4 * C₀ * Nt ^ 2 * vt ^ 19 ≤ qs ^ (-orderedEpsilon) := by
  obtain ⟨hL8, -, hL2, -⟩ := leafData_flowParameters hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  filter_upwards [eventually_exists_chargeCeiling_projectedScalarBounds hρ hρ1 L hL hLfl bE hbE]
    with m Hm
  intro mbar hmbar hmbar1 r hr 𝒮 𝒮F 𝒮s CR C₀ Cdm γdm cδ hop hop' h𝒮 hCR hC₀ hCdm hγdm hcδ hhop
    hhop6
  obtain ⟨ēm, hēm, Hmass⟩ := Hm
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hM1 : (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hc₀ : (0 : ℝ) ≤ count₀ := by
    rw [Polymer.count₀_eq]
    positivity
  have hCB : 0 ≤ photonLocalConst Cdm γdm L ((L ^ m : ℕ) : ℝ) :=
    photonLocalConst_nonneg hCdm hγdm L (Nat.cast_nonneg _)
  have hden : 0 < 2 * (2 * √(hop * hop') + 6) := by positivity
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = min (1 / 8) (min (1 / (584 * (𝒮 + 1)))
      ((L : ℝ)⁻¹ ^ 3 / (2 * (2 * √(hop * hop') + 6)))) := ⟨_, rfl⟩
  have hcs0 : 0 < cs := by
    rw [hcs]
    exact lt_min (by norm_num) (lt_min (div_pos one_pos (by linarith))
      (div_pos (pow_pos (inv_pos.2 hL0) 3) hden))
  have hcs8 : cs ≤ 1 / 8 := hcs ▸ min_le_left _ _
  have hcsS : 584 * 𝒮 * cs ≤ 1 := by
    have h1 : cs ≤ 1 / (584 * (𝒮 + 1)) := hcs ▸ (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    linarith
  have hcsh : cs * (2 * √(hop * hop') + 6) ≤ (L : ℝ)⁻¹ ^ 3 / 2 := by
    have h1 : cs ≤ (L : ℝ)⁻¹ ^ 3 / (2 * (2 * √(hop * hop') + 6)) :=
      hcs ▸ (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hden] at h1
    linarith
  have hP0 : (0 : ℝ) ≤ ((2 * r + 4) * (L : ℝ) ^ 2 + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 :=
    pow_nonneg (add_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (by positivity)) (by norm_num)) 3
  obtain ⟨V, HV⟩ := eventually_atTop.1 (eventually_oneCellLog_photonBase_stopScalars
    (M := ((L ^ m : ℕ) : ℝ)) (SF := 𝒮F) (Ss := 𝒮s)
    (P := ((2 * r + 4) * (L : ℝ) ^ 2 + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3) hL1r hM1 hε0
    (by norm_num [orderedEpsilon]) hCR hC₀ hc₀ hP0 hcδ hhop hhop6 hcs0 hcs8 hcsS hcsh)
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  obtain ⟨es, hes, Sm⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL1 hε0
    (by norm_num [orderedEpsilon]) 0 0 0 0 0 le_rfl le_rfl le_rfl
    (by linarith : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) m (r := 2) (p₀ := 9)
    (by norm_num) (by norm_num)
  obtain ⟨ep, hep, Hp⟩ := exists_chargeCeiling_mul_neg_log_rpow_le_connectionThreshold
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCB) ((19 : ℕ) : ℝ) (ε := orderedEpsilon)
    (by norm_num [orderedEpsilon])
  refine ⟨cs, hcs0, hcs8, min (min eb (min ēm (min ep (Real.exp (-V)))) /
    √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) es,
    lt_min (div_pos (lt_min heb (lt_min hēm (lt_min hep (Real.exp_pos _)))) hsh) hes, ?_⟩
  intro e he he₀ vK Tr N K hvK hTr hKN hK3 k₀ hk₀ η qs vt μm Nt pβ
  have hc : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤
      min eb (min ēm (min ep (Real.exp (-V)))) :=
    (le_div_iff₀ hsh).1 (he₀.trans (min_le_left _ _))
  have hceb := hc.trans (min_le_left _ _)
  have hcem := (hc.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcep := ((hc.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcV := ((hc.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hes' : e ≤ es := he₀.trans (min_le_right _ _)
  obtain ⟨hv15, hscale, h31, hT0, hsK, -, hexp⟩ := R mbar e vK Tr K hmbar he hceb hvK hTr hK3
  have hvK0 : 0 < vK := by linarith
  have hvK1 : 1 ≤ vK := by linarith
  obtain ⟨-, -, -, ⟨-, -, -, hlow, hup, -⟩, hμlow, -⟩ :=
    stopLevel_scales_of_three_le hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  rw [← hk₀] at hlow hup hμlow
  have hLN : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hL0.ne')]
  have hη : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ K : ℕ) : ℝ) =
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hKN]
    simp only [Nat.cast_pow]
    rw [pow_add, ← mul_assoc, hLN, one_mul]
  obtain ⟨-, ha, -, -, -, -, -, -⟩ := Sm e he hes' vK hvK Tr K hTr hK3 mbar _ hmbar hη
  rw [← hk₀] at ha
  have hVK : V ≤ vK := by
    have h2 := Real.log_le_log (mul_pos he hsh) hcV
    rw [Real.log_exp] at h2
    rw [hvK]
    linarith
  have hVv : V ≤ depthLogCharge L vK (K - (k₀ + 1)) := hVK.trans (le_depthLogCharge hL1.le _)
  have hv0 : 0 ≤ depthLogCharge L vK (K - (k₀ + 1)) :=
    hvK0.le.trans (le_depthLogCharge hL1.le _)
  have hM' : ((L ^ m : ℕ) : ℝ) = (L : ℝ) ^ m := Nat.cast_pow L m
  have hl1 : ((L ^ m : ℕ) : ℝ) * depthLogCharge L vK (K - (k₀ + 1)) ^ 2 ≤
      ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) := by
    rw [hM']
    exact hlow
  have hl2 : ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) <
      (L : ℝ) * ((L ^ m : ℕ) : ℝ) * depthLogCharge L vK (K - (k₀ + 1)) ^ 2 := by
    rw [hM']
    exact hup
  have hp := pow_three_div_add_le_of_mesh (D := 2 * r + 4) (M := ((L ^ m : ℕ) : ℝ)) hL1r.le hh1
    (by linarith) (Nat.cast_nonneg _) ha
  have rows := HV _ hVv _ _ _ hl1 hl2 hμlow hp.1 hp.2
  have h13 : 13 ≤ chamberFlowSide L m Tr K (k₀ + 1) :=
    ((chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT0 hsK).2.2.2 (k₀ + 1)
      hk₀.le).2
  have hN : 13 * ((2 * L + 1) * L ^ m) ≤
      3 * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) :=
    thirteen_mul_le_of_mul_eq (by omega) h13 (mul_assoc _ _ _)
  obtain ⟨-, hCe⟩ := Hp _ (Real.exp_pos _) ((hexp _).trans hcep)
  rw [Real.log_exp, neg_neg, Real.rpow_natCast] at hCe
  have hmw := Hmass mbar hmbar hmbar1 e he hcem vK Tr hvK hTr N K hKN hK3
  refine ⟨fun i hi ↦ ?_, mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K), hN,
    pow_nonneg hv0 19, ?_, rows⟩
  · have h1 := (hmw i (hi.trans hk₀.le)).1
    have h2 : 0 ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * orderedEpsilon) :=
      Real.rpow_nonneg (Real.exp_pos _).le _
    linarith
  · calc 8 * (photonLocalConst Cdm γdm L ((L ^ m : ℕ) : ℝ) * vt ^ 19) =
        8 * photonLocalConst Cdm γdm L ((L ^ m : ℕ) : ℝ) * vt ^ 19 := by ring
      _ ≤ _ := hCe

open Matrix ChamberDirac AffineSignedPerm in
/-- **The hopping rows of the transposed chamber matrices are at most `3 (ρ + 1)`** (the twin of
`sum_norm_bondHopping_chamberGamma_standard_last_le` for `-γ_νᵀ`: the bound `h'` of the strip
constants of `exists_oneCellLog_referenceStop_photonBase`): for `ρ ≥ 0`, every signed permutation
and every spin index. Proof: `sum_norm_bondHopping_last_le_of_rows` with
`sum_norm_neg_transpose_fromBlocks_pauli_apply`. -/
theorem sum_norm_bondHopping_neg_transpose_chamberGamma_standard_last_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2) :
    ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α
      α'‖ ≤ 3 * (ρ + 1) := by
  refine (sum_norm_bondHopping_last_le_of_rows (γ := fun ν ↦ -(chamberGamma ν)ᵀ)
    (fun μ a ↦ (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ ρ r α).trans
    (le_of_eq ?_)
  norm_num [Fin.last, abs_of_nonneg hρ]

open Matrix ChamberDirac AffineSignedPerm in
/-- **Joint witness at the leaf's data** for
`eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData` (rulings 452 and 454):
under the leaf's own premises (odd `L` with the flow condition and a reflection eigenbasis; they
exist, `exists_odd_baseScale_chamberFlowStop_hypotheses`) there are a block exponent `m ≥ 1`, a
strip constant `c_s > 0`, a charge `e > 0` and a leaf datum (`m̄ = 1`, `r = 0`, `N = K = 3`, the
side `T_r` of `T_r + 1 = m + i_0`, the constants `𝒮 = 𝒮_F = 𝒮_s = C_R = C₀ = C_d = γ_d = c_δ = 1`,
`h = h' = 6`) at a genuine stop `k₀ + 1 = k_*` (`k_* ≥ 1` by `exists_chargeCeiling_leafData_regime`)
at which all the conclusions of the leaf hold TOGETHER, with the two hopping rows at `h = h' = 6`
(`3 (ρ + 1) ≤ 6`): the mass window, `μ_* > 0`, the cube fit, `p_t ≥ 0`, the photon-domain row and
the eighteen rows. The regime-dependent rows are not checked
at toy numbers: the leaf theorem is their compiled implication from the leaf's premises. -/
theorem exists_oneCellLog_photonBase_stopRows_leafData_witness {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {L : ℕ} [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE) :
    ∃ (m : ℕ) (cs e vK : ℝ) (Tr N K k₀ : ℕ), 1 ≤ m ∧ 0 < cs ∧ 0 < e ∧
      vK = -Real.log (e * √(L ^ (Int.log L (1 : ℝ)⁻¹).toNat : ℕ)) ∧
      Tr + 1 = m + depthSizeExp L 2 vK 0 ∧ K = N + (Int.log L (1 : ℝ)⁻¹).toNat ∧ 3 ≤ K ∧
      k₀ + 1 = stopLevel L m 2 Tr K vK ∧
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ 6) ∧
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ 6) ∧
    (let η : ℝ := (L : ℝ) ^ (-(N : ℤ))
     let qs : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))
     let vt : ℝ := depthLogCharge L vK (K - (k₀ + 1))
     let μm : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L (1 : ℝ) K
     let Nt : ℝ := ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ)
     let pβ : ℝ :=
       ((2 * (0 : ℝ) + 4) / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
     (∀ i ≤ k₀ + 1, |(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
         (7 * decay₀ + 7) (1 : ℝ) ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
         (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
           bE (1 : ℝ) ((9 : ℕ) : ℝ) 2).1 i).1| ≤
       Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * orderedEpsilon)) ∧
     0 < μm ∧
     13 * ((2 * L + 1) * L ^ m) ≤ 3 * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) ∧
     0 ≤ vt ^ 19 ∧
     8 * (photonLocalConst 1 1 L ((L ^ m : ℕ) : ℝ) * vt ^ 19) ≤
       connectionThreshold qs orderedEpsilon 3 ∧
     2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * (1 : ℝ) ^ 2) * qs ^ (2 * orderedEpsilon) ≤ 1 / 2 ∧
     48 * qs ^ (2 * orderedEpsilon) ≤ μm ∧ cs * (2 * √((6 : ℝ) * 6) + 6) ≤ μm / 2 ∧
     cs + qs ^ (3 * orderedEpsilon) ≤ 1 / 4 ∧
     Real.exp (cs + qs ^ (3 * orderedEpsilon)) * 6 ≤ 8 ∧
     146 * (cs + qs ^ (3 * orderedEpsilon)) * (1 : ℝ) ≤ 1 / 2 ∧ 1 ≤ cs * Nt ∧
     qs ^ (1 / 4 - 9 * orderedEpsilon) ≤ 1 / 8 ∧
     52 * (16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * (1 : ℝ) ^ 2) * pβ *
         qs ^ (2 * orderedEpsilon)) * Real.exp (-(cs * Nt)) ≤
       qs ^ (1 / 4 - 9 * orderedEpsilon) ∧
     4 * (4 * (1 : ℝ)) * Nt ^ 3 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) ≤ qs ^ (-(1 / 4) + orderedEpsilon) ∧
     4 * (2 * (4 * (1 : ℝ)) + count₀ + 5 * 0 + 6) * Nt ^ 3 ≤ qs ^ (-orderedEpsilon) ∧
     qs ^ (1 - orderedEpsilon) ≤ 2 * (1 : ℝ) ∧ qs ^ (3 * orderedEpsilon) ≤ (1 : ℝ) ∧
     2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * (1 : ℝ) ^ 2) * qs ^ (2 * orderedEpsilon) ≤ 1 / 2 ∧
     146 * qs ^ (3 * orderedEpsilon) * (1 : ℝ) ≤ 1 / 2 ∧
     3 * ((L ^ m : ℕ) : ℝ) * qs ^ (3 * orderedEpsilon) ≤ 1 ∧
     146 * (qs ^ (1 - orderedEpsilon) / 2) * max (1 : ℝ) (2 * (1 : ℝ)) ≤ 1 / 2 ∧
     4 * (1 : ℝ) * Nt ^ 2 * vt ^ 19 ≤ qs ^ (-orderedEpsilon)) := by
  obtain ⟨-, -, hL2, -⟩ := leafData_flowParameters hLfl
  obtain ⟨m, Hm, hm1⟩ := ((eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData
    hρ hρ1 hL hLfl bE hbE).and (eventually_ge_atTop 1)).exists
  obtain ⟨cs, hcs0, -, e₀, he₀, He⟩ := Hm 1 one_pos le_rfl 0 le_rfl 1 1 1 1 1 1 1 1 6 6
    zero_le_one zero_le_one zero_le_one zero_le_one one_pos one_pos (by norm_num) le_rfl
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  have hh : ((L ^ (Int.log L (1 : ℝ)⁻¹).toNat : ℕ) : ℝ) = 1 := by simp
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min e₀ eb := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ lt_min he₀ heb
  have hee : e ≤ e₀ := he ▸ min_le_left _ _
  have heb' : e * √((L ^ (Int.log L (1 : ℝ)⁻¹).toNat : ℕ) : ℝ) ≤ eb := by
    rw [hh, Real.sqrt_one, mul_one, he]
    exact min_le_right _ _
  obtain ⟨vK, hvK⟩ : ∃ vK : ℝ,
      vK = -Real.log (e * √((L ^ (Int.log L (1 : ℝ)⁻¹).toNat : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hTr : m + depthSizeExp L 2 vK 0 - 1 + 1 = m + depthSizeExp L 2 vK 0 := by omega
  have hKN : 3 = 3 + (Int.log L (1 : ℝ)⁻¹).toNat := by simp
  obtain ⟨-, -, -, -, -, hlev, -⟩ := R 1 e vK _ 3 one_pos he0 heb' hvK hTr le_rfl
  have hk₀ : stopLevel L m 2 (m + depthSizeExp L 2 vK 0 - 1) 3 vK - 1 + 1 =
      stopLevel L m 2 (m + depthSizeExp L 2 vK 0 - 1) 3 vK := by omega
  exact ⟨m, cs, e, vK, _, 3, 3, _, hm1, hcs0, he0, hvK, hTr, hKN, le_rfl, hk₀,
    fun r α ↦ (sum_norm_bondHopping_chamberGamma_standard_last_le hρ.le r α).trans
      (by linarith),
    fun r α ↦ (sum_norm_bondHopping_neg_transpose_chamberGamma_standard_last_le hρ.le r α).trans
      (by linarith),
    He e he0 hee vK _ 3 3 hvK hTr hKN le_rfl _ hk₀⟩

/-- **Witness** for `photonBound_basePoint_add_dirConst` at non-constant data: at `L = 3`, `k = 1`,
`N = 2` (`T = 6`), the photon constants of `exists_photonConstants`, `q = 1`, `ε = 1`, the twist
`θ = 1`, the curvature bound `p_t = 4 t₀` with `t₀ = 1/(64 (|C₀| + 1))` (the fourth stop condition
`4 C₀ N² p_t ≤ q^{-ε}` holds and is exercised) and the two-link field of
`twoLink_mem_terminalSmall_and_curl` (mean zero, curl `2 t₀ ≠ 0` on a plaquette): every hypothesis
is discharged and the three conclusions are recorded. -/
theorem photonBound_basePoint_add_dirConst_witness :
    ∃ (CP γP t₀ : ℝ) (A : LatticeLink (Fin 3 → ZMod 2) (Fin 3) → ℝ), 0 < t₀ ∧
      A ∈ terminalSmall (Fin 3) 2 (4 * t₀) ∧ dirMean A = 0 ∧
      Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ ≠ 0 ∧
      A - gradient (Pi.single · 1) (basePointPotential A 0) ∈ terminalSmall (Fin 3) 2 (4 * t₀) ∧
      (∀ Q, |Abelian.curl (Pi.single · 1) (fun l ↦
        (A - gradient (Pi.single · 1) (basePointPotential A 0)) l + 1 / (1 * ((2 : ℕ) : ℝ)))
          Q| ≤ 4 * t₀) ∧
      ∀ l, |1 * ((chamberPhotonField 3 1 2 (rfl : (6 : ℕ) = 3 ^ 1 * 2) (fun l ↦
        (A - gradient (Pi.single · 1) (basePointPotential A 0)) l + 1 / (1 * ((2 : ℕ) : ℝ)))
          l).re - 1 / (1 * ((6 : ℕ) : ℝ)))| ≤
        ((3 ^ 1 : ℕ) : ℝ)⁻¹ *
          (2 * |(1 : ℝ)| * terminalCalibConst CP γP 1 1 * ((2 : ℕ) : ℝ) ^ 2 * (4 * t₀)) := by
  obtain ⟨CP, γP, hCP, hγP, -, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  obtain ⟨t₀, ht⟩ : ∃ t₀ : ℝ, t₀ = 1 / (64 * (|terminalCalibConst CP γP 1 1| + 1)) := ⟨_, rfl⟩
  have hx : 0 < 64 * (|terminalCalibConst CP γP 1 1| + 1) := by positivity
  have ht0 : 0 < t₀ := by
    rw [ht]
    exact one_div_pos.2 hx
  have hmul : 64 * (|terminalCalibConst CP γP 1 1| + 1) * t₀ = 1 := by
    rw [ht]
    exact mul_one_div_cancel hx.ne'
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * ((2 : ℕ) : ℝ) ^ 2 * (4 * t₀) ≤
      (1 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.one_rpow]
    have h4 : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    have h5 : terminalCalibConst CP γP 1 1 * t₀ ≤ |terminalCalibConst CP γP 1 1| * t₀ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) ht0.le
    linarith
  obtain ⟨hA, hmean, hcurl⟩ := twoLink_mem_terminalSmall_and_curl 2 le_rfl ht0
  have H := photonBound_basePoint_add_dirConst hCP0 hγP hP (L := 3) ⟨1, by norm_num⟩ 1 2
    (T := 6) rfl one_pos (by linarith : (0 : ℝ) ≤ 4 * t₀) hs₄ (fun _ ↦ 1) hA hmean
  refine ⟨CP, γP, t₀, _, ht0, hA, hmean, ?_, H.1, H.2.1, H.2.2⟩
  rw [hcurl]
  exact ne_of_gt (by linarith)

open Finset ChamberDirac AffineSignedPerm CubicalCell ExteriorAlgebra in
/-- **Witness** for `chamberTerminalDensity_probeRatio_sub_gradient` at non-constant data: the
vacuum family `𝓔(X; ζ) = 1` of `K_k^{x,ℂ}` (`one_mem_chamberActivitySpace`) at `L = 3`, `k = 1`,
`N = 5`, `M = 3`, `K = 5` (`L N = M K = 15`), the constant `c = 1` and the potential
`λ(x) = (x₀).val`, whose gradient is `1 ≠ 0` on the link `(0, 0)` (the gauge change is genuine);
the remaining data are arbitrary. The membership hypothesis is discharged and the ratio identity
is recorded at this family. -/
theorem chamberTerminalDensity_probeRatio_sub_gradient_witness {ρ μk : ℝ}
    [LinearOrder ((Fin 3 → ZMod (3 * 5)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (3 ^ 1 * (3 * 5)) (3 ^ 1 * 3) (Fin 2 ⊕ Fin 2))]
    {cube : ChamberSite (3 ^ 1 * (3 * 5)) → Fin 3 → ZMod 5} {e ε α κ R₀ αd : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ} {εv m : ℂ} {Pol : Finset (Finset (Fin 3 → ZMod 5))}
    {𝔓 : Finset (Fin 3 → ZMod 5) →
      (LatticeLink (Fin 3 → ZMod (3 ^ 1 * (3 * 5))) (Fin 3) → ℂ) → ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ĉ : ι → LatticeLink (Fin 3 → ZMod (3 ^ 1 * (3 * 5))) (Fin 3) → ℝ) (c : ι) (s : ℂ)
    (A : LatticeLink (Fin 3 → ZMod (3 * 5)) (Fin 3) → ℝ) :
    ∃ (𝓔 : Finset (Fin 3 → ZMod 5) →
      connectionDomain (ι := Fin 3) (3 ^ 1) (3 * 5) 3 R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (3 ^ 1 * (3 * 5)) (3 ^ 1 * 3) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (hE : 𝓔 ∈ chamberActivitySpace (3 ^ 1) (3 * 5) 3 5 e ε α κ R₀),
      (∀ X ζ, 𝓔 X ζ = 1) ∧
      gradient (Pi.single · 1) (fun x : Fin 3 → ZMod (3 * 5) ↦ ((x 0).val : ℝ)) ⟨0, 0⟩ = 1 ∧
      chamberTerminalDensity ρ μk 3 1 (3 * 5) (3 ^ 1 * 3) rfl cube e αd αχ εv m Pol 𝔓
          (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
          (A + fun l ↦ (1 : Fin 3 → ℝ) l.dir)
          (fun l ↦ ∑ u, (Pi.single c s : ι → ℂ) u * (ĉ u l : ℂ)) /
        chamberTerminalDensity ρ μk 3 1 (3 * 5) (3 ^ 1 * 3) rfl cube e αd αχ εv m Pol 𝔓
          (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
          (A + fun l ↦ (1 : Fin 3 → ℝ) l.dir) (fun l ↦ ∑ u, (0 : ι → ℂ) u * (ĉ u l : ℂ)) =
      chamberTerminalDensity ρ μk 3 1 (3 * 5) (3 ^ 1 * 3) rfl cube e αd αχ εv m Pol 𝔓
          (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
          (fun l ↦ (A - gradient (Pi.single · 1)
            (fun x : Fin 3 → ZMod (3 * 5) ↦ ((x 0).val : ℝ))) l + (1 : Fin 3 → ℝ) l.dir)
          (fun l ↦ s * (ĉ c l : ℂ)) /
        chamberTerminalDensity ρ μk 3 1 (3 * 5) (3 ^ 1 * 3) rfl cube e αd αχ εv m Pol 𝔓
          (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
          (fun l ↦ (A - gradient (Pi.single · 1)
            (fun x : Fin 3 → ZMod (3 * 5) ↦ ((x 0).val : ℝ))) l + (1 : Fin 3 → ℝ) l.dir)
          (fun l ↦ 0 * (ĉ c l : ℂ)) := by
  have hE : (fun _ _ ↦ 1 : Finset (Fin 3 → ZMod 5) →
      connectionDomain (ι := Fin 3) (3 ^ 1) (3 * 5) 3 R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (3 ^ 1 * (3 * 5)) (3 ^ 1 * 3) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      ∈ chamberActivitySpace (3 ^ 1) (3 * 5) 3 5 e ε α κ R₀ :=
    one_mem_chamberActivitySpace ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  refine ⟨_, hE, fun _ _ ↦ rfl, ?_,
    chamberTerminalDensity_probeRatio_sub_gradient hE ĉ c s A _ 1⟩
  have h1 : (1 : ZMod (3 * 5)).val = 1 := (ZMod.val_one_eq_one_mod _).trans (by norm_num)
  simp only [gradient_apply, LatticeLink.target_mk, zero_add, Pi.single_eq_same, Pi.zero_apply,
    ZMod.val_zero, h1, Nat.cast_zero, Nat.cast_one, sub_zero]

open Finset ChamberDirac AffineSignedPerm CubicalCell ExteriorAlgebra in
/-- **Witness** for `exists_analyticOnNhd_chamberStepInteraction_probe` at non-constant data: the
disc of invertibility of `exists_det_ne_zero_chamberPhotonField_probe` at `ρ = 1`, `L = 3`,
`k = 1`, the window `sc = 3 (2c + 1)`, `K' = 4`, `N = 4 (2c + 1)` with `c = ⌈max(M₀, 5)⌉`,
`μ = μ_m = 1`, the photon constants of `exists_photonConstants`, `C_F = γ_F = 1`, `e = h = 1`,
`C_β = 3`, `ε = 1/2`, the stop charge `q = min(1/(22 · 1328 𝒮²), c_δ²)`, the two-link field `A` of
`twoLink_mem_terminalSmall_and_curl` at `p_t = 4 t₀ > 0` (curl `2 t₀ ≠ 0`; the fourth stop
condition is exercised), the twist `f = 1` and the indicator `ĉ` of the link `(0, 0)`; the even
family `𝓔 = 1` on the whole space of pairs (`D = univ`), the Hölder exponent `1/2`, the mass
`m = 1` and one polymer. Every hypothesis is discharged and the analytic interaction on the disc
of radius `q^{3/2}/3` is recorded. LIMIT, said: the domain `D` is the whole space here; at the g
package the probe line lies in the connection domain
(`prod_mem_connectionDomain_chamberPhotonField_mul_probe`). -/
theorem exists_analyticOnNhd_chamberStepInteraction_probe_witness
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (q τ t₀ : ℝ)
      (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (ĉ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℝ),
      0 < q ∧ 0 < τ ∧ 0 < t₀ ∧ A ∈ terminalSmall (Fin 3) N (4 * t₀) ∧
      Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ ≠ 0 ∧ ĉ ⟨0, 0⟩ = 1 ∧
      ∃ W : ℂ → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
        (∀ t, WeightedEven.val _ 1 (W t) =
          chamberStepInteraction 1 1 3 1 N 3 rfl (fun _ : ChamberSite (3 ^ 1 * N) ↦ ()) q (1 / 2)
            (fun _ ↦ Real.pi / q) 1 {Finset.univ} (fun _ _ ↦ 1)
            (chamberPhotonField 3 1 N rfl (fun l ↦ A l + (1 : Fin 3 → ℝ) l.dir))
            (fun l ↦ t * (ĉ l : ℂ))) ∧
        AnalyticOnNhd ℂ W (Metric.ball 0 τ) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_det_ne_zero_chamberPhotonField_probe (ρ := 1) one_pos le_rfl
  obtain ⟨CP, γP, hCP, hγP, -, hKer, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  -- the stop charge
  have h𝒮0 : 0 < 𝒮 := lt_of_lt_of_le one_pos h𝒮
  have hX : (0 : ℝ) < 22 * 1328 * 𝒮 ^ 2 := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min (1 / (22 * 1328 * 𝒮 ^ 2)) (cδ ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact lt_min (one_div_pos.2 hX) (pow_pos hcδ 2)
  have hqS : q ≤ 1 / (22 * 1328 * 𝒮 ^ 2) := by rw [hq]; exact min_le_left _ _
  have hq1 : q ≤ 1 := by
    refine hqS.trans ((div_le_one hX).2 ?_)
    calc (1 : ℝ) ≤ 22 * 1328 := by norm_num
      _ ≤ 22 * 1328 * 𝒮 ^ 2 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h𝒮)
  have hcond : 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) *
      q ^ (2 * (1 / 2 : ℝ)) ≤ 1 / 2 := by
    have e1 : (2 : ℝ) * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) = 11 := by norm_num
    have e2 : q ^ (2 * (1 / 2 : ℝ)) = q := by norm_num
    rw [e1, e2]
    calc 11 * (1328 * 𝒮 ^ 2) * q ≤ 11 * (1328 * 𝒮 ^ 2) * (1 / (22 * 1328 * 𝒮 ^ 2)) :=
          mul_le_mul_of_nonneg_left hqS (by positivity)
      _ = 1 / 2 := by
          rw [mul_one_div, div_eq_iff hX.ne']
          ring
  have hecδ : q ^ (1 - 1 / 2 : ℝ) ≤ 2 * cδ := by
    have h1 : q ^ (1 - 1 / 2 : ℝ) ≤ (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow hq0.le (by rw [hq]; exact min_le_right _ _) (by norm_num)
    have h2 : (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) = cδ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hcδ.le]
    rw [h2] at h1
    linarith
  -- the carrier window, as in the two-mark witness of the merged kernel statement
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈max M₀ 5⌉₊ := ⟨_, rfl⟩
  have hc5 : 5 ≤ c := by
    have h1 : (5 : ℝ) ≤ c := by rw [hc]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcM : M₀ ≤ c := by rw [hc]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (2 * c + 1) * 4 := ⟨_, rfl⟩
  have hN44 : 44 ≤ N := by rw [hN]; omega
  have hN0 : NeZero N := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * N) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hNK : 3 ^ 1 * (2 * c + 1) * 4 = 3 ^ 1 * N := by rw [hN]; ring
  have hdvd : 3 ^ 1 ∣ 3 ^ 1 * (2 * c + 1) := Dvd.intro _ rfl
  have hodd : Odd (3 ^ 1 * (2 * c + 1) / 3 ^ 1) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨c, rfl⟩
  have hN3 : 3 * (3 ^ 1 * (2 * c + 1)) + 3 ^ 1 ≤ 3 ^ 1 * N := by
    rw [hN]
    simp only [pow_one]
    omega
  have h4 : 4 * 3 ^ 1 < 3 ^ 1 * (2 * c + 1) := by
    simp only [pow_one]
    omega
  have hM : M₀ * ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) := by
    rw [show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num,
      show ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) by push_cast; ring]
    linarith [hcM, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  -- the positive curvature bound and the fourth stop condition, exercised
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = terminalCalibConst CP γP 1 1 := ⟨_, rfl⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 1 / (16 * (|C₀| + 1) * (N : ℝ) ^ 2) := ⟨_, rfl⟩
  have ht₀pos : 0 < t₀ := by rw [ht₀]; positivity
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * (N : ℝ) ^ 2 * (4 * t₀) ≤
      q ^ (-(1 / 2 : ℝ)) := by
    have hC1 : (|C₀| + 1) ≠ 0 := by positivity
    have hN2 : (N : ℝ) ^ 2 ≠ 0 := by positivity
    have h1 : 4 * terminalCalibConst CP γP 1 1 * (N : ℝ) ^ 2 * (4 * t₀) = C₀ / (|C₀| + 1) := by
      rw [ht₀, ← hC₀]
      field_simp
      ring
    have h2 : C₀ / (|C₀| + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [le_abs_self C₀])
    have h3 : 1 ≤ q ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq0 hq1 (by norm_num)
    linarith
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hA, -, hcurl⟩ := twoLink_mem_terminalSmall_and_curl N hN2 ht₀pos
  obtain ⟨A, hAdef⟩ : ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
      A = fun l ↦ (if l = ⟨0, 0⟩ then t₀ else 0) -
        if l = ⟨(Pi.single 1 1 : Fin 3 → ZMod N), 0⟩ then t₀ else 0 := ⟨_, rfl⟩
  have hAs : A ∈ terminalSmall (Fin 3) N (4 * t₀) := by rw [hAdef]; exact hA
  have hAc : Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ ≠ 0 := by
    rw [hAdef, hcurl]
    positivity
  -- the probe and the disc of invertibility
  obtain ⟨ĉ, hĉdef⟩ : ∃ ĉ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℝ,
      ĉ = fun l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦
        if l = ⟨0, 0⟩ then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have hĉ : ∀ l, ((3 ^ 1 : ℕ) : ℝ) * |ĉ l| ≤ ((3 ^ 1 : ℕ) : ℝ) / 1 := fun l ↦ by
    simp only [hĉdef]
    split_ifs <;> norm_num
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  have hqe : q ≤ 1 * √1 := by rw [Real.sqrt_one, one_mul]; exact hq1
  have Hd := H hCP0 hγP hKer 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl N 1 1 one_pos le_rfl
    le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 hM q (4 * t₀) ĉ 1 1 ((3 ^ 1 : ℕ) : ℝ)
    (1 / 2) hq0 hq1 one_pos hCβ hqe (by norm_num) hĉ hcond (by positivity) hs₄ hecδ 1 A hAs
  -- the interaction along the probe
  obtain ⟨W, hW, hWa⟩ := exists_analyticOnNhd_chamberStepInteraction_probe 1 1 3 1 N 3 rfl
    (fun _ : ChamberSite (3 ^ 1 * N) ↦ ()) q (1 / 2) (fun _ ↦ Real.pi / q) 1 {Finset.univ}
    (𝓔 := fun _ _ ↦ 1) (fun _ _ ↦ one_mem _) (D := Set.univ)
    (fun _ S ↦ differentiableOn_const ((Pi.basisFun ℂ _).ExteriorAlgebra.repr 1 S))
    (chamberPhotonField 3 1 N rfl (fun l ↦ A l + (1 : Fin 3 → ℝ) l.dir)) ĉ
    (fun _ _ ↦ Set.mem_univ _) Hd
  refine ⟨N, hN0, hTN, q, q ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), t₀, A, ĉ, hq0,
    div_pos (Real.rpow_pos_of_pos hq0 _) (by positivity), ht₀pos, hAs, hAc, ?_, W, hW, hWa⟩
  rw [hĉdef]
  exact ite_eq_left rfl

end AbelianGauge

/-- info: 'AbelianGauge.eventually_oneCellLog_photonBase_massScalars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_oneCellLog_photonBase_massScalars

/-- info: 'AbelianGauge.eventually_oneCellLog_photonBase_stripScalars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_oneCellLog_photonBase_stripScalars

/-- info: 'AbelianGauge.eventually_oneCellLog_photonBase_sideScalars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_oneCellLog_photonBase_sideScalars

/-- info: 'AbelianGauge.eventually_oneCellLog_photonBase_tauScalar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_oneCellLog_photonBase_tauScalar

/-- info: 'AbelianGauge.pow_three_div_add_le_of_mesh' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.pow_three_div_add_le_of_mesh

/-- info: 'AbelianGauge.eventually_oneCellLog_photonBase_stopScalars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_oneCellLog_photonBase_stopScalars

/-- info: 'AbelianGauge.eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_oneCellLog_photonBase_stopRows_leafData

/-- info: 'AbelianGauge.exists_oneCellLog_photonBase_stopRows_leafData_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_oneCellLog_photonBase_stopRows_leafData_witness

/-- info: 'AbelianGauge.sum_norm_bondHopping_neg_transpose_chamberGamma_standard_last_le'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_bondHopping_neg_transpose_chamberGamma_standard_last_le

/-- info: 'AbelianGauge.photonBound_basePoint_add_dirConst_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.photonBound_basePoint_add_dirConst_witness

/-- info: 'AbelianGauge.chamberTerminalDensity_probeRatio_sub_gradient_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberTerminalDensity_probeRatio_sub_gradient_witness

/-- info: 'AbelianGauge.exists_analyticOnNhd_chamberStepInteraction_probe_witness'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_analyticOnNhd_chamberStepInteraction_probe_witness
