/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Asymptotics.PolynomialExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ordered constants for the Abelian-gauge renormalization group

This file owns the numerical constants chosen before the charge, mesh, volume and probe in the
QED₃ construction. It proves that the base-scale and block-scale windows are nonempty, that the
reference-response exponent remains positive after the volume-transfer loss, and that every
finite inventory of polynomial-exponential charge conditions holds on one half-line.

## Main results

* `AbelianGauge.exists_odd_baseScale`: the four base-scale inequalities admit an odd scale;
* `AbelianGauge.exists_blockScale_power`: after the base scale is fixed, all six block-scale
  inequalities admit a common power of it;
* `AbelianGauge.orderedSigma_pos`, `AbelianGauge.sigma_pos_of_le_orderedEpsilon`: the
  reference-response exponent after transfer is positive, at `ε̄` and at every `ε ≤ ε̄`;
* `AbelianGauge.abs_lt_one_eighth_of_le_bareMassWindow`: the bare mass window
  `⅛ q^{3/4-8ε}` of `eq:rgfl-bare-mass-bound` lies below `1/8`;
* `AbelianGauge.probeChargeCeiling`, `AbelianGauge.mul_rpow_le_half_of_le_probeChargeCeiling`:
  the probe ceiling of `eq:constants-probe-charge` and `C_f e^σ ≤ b/2` below it;
* `Real.exists_forall_ge_sum_mul_rpow_mul_exp_neg_le`: the reusable half-line theorem consumed by
  the running and terminal inventories.

## References

* QED3 (current `QED3/QED3.tex`, upstream 31a47c5): `prop:ordered-constants` L20854–20870 and its
  proof L20872–21290 (`eq:constants-L`, `eq:constants-M`, the exponents L20930–20946,
  `eq:constants-physical-charge` L21229–21236, `eq:constants-probe-charge` L21274–21283);
  `eq:rgfl-bare-mass-bound` L13765–13768.
* OLD: QEM1, Proposition 4.1 `prop:ordered-constants`, equations `eq:constants-L` and
  `eq:constants-M`, lines 23791--23864 of `qed3.tex`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace AbelianGauge

/-- The fixed small exponent `ε̄ = 1/200`. -/
def orderedEpsilon : ℝ := 1 / 200

/-- The three-dimensional polymer volume constant `c_X = 54`. -/
def orderedVolumeConstant : ℝ := 54

/-- The polymer decay offset `κ₀ = 54 log 72`. -/
def orderedKappaZero : ℝ := 54 * Real.log 72

/-- The polymer counting constant `K₀ = 72^54 / 36`. -/
def orderedKZero : ℝ := 72 ^ (54 : ℕ) / 36

/-- The reblocking constant `c_rb = 54 K₀`. -/
def orderedReblockingConstant : ℝ := 54 * orderedKZero

/-- The fluctuation constant `c_fl = 61 c_X K₀`. -/
def orderedFluctuationConstant : ℝ :=
  61 * orderedVolumeConstant * orderedKZero

/-- The two powers governing the first base-scale inequalities are positive. -/
theorem ordered_scale_exponents_pos :
    0 < 1 / 8 - 3 * orderedEpsilon / 2 ∧
      0 < 3 / 8 - 6 * orderedEpsilon := by
  norm_num [orderedEpsilon]

/-- The fixed counting and decay constants are positive. -/
theorem ordered_constants_pos :
    0 < orderedKappaZero ∧ 0 < orderedKZero ∧
      0 < orderedReblockingConstant ∧ 0 < orderedFluctuationConstant := by
  have hlog : 0 < Real.log 72 := Real.log_pos (by norm_num)
  have hκ : 0 < orderedKappaZero := by
    unfold orderedKappaZero
    positivity
  have hK : 0 < orderedKZero := by
    unfold orderedKZero
    positivity
  refine ⟨hκ, hK, ?_, ?_⟩
  · unfold orderedReblockingConstant
    positivity
  · unfold orderedFluctuationConstant orderedVolumeConstant
    positivity

/-- **The base-scale window is nonempty.** If `κ ≥ 7κ₀ + 7`, some odd integer `L ≥ 5`
satisfies all four inequalities in QEM1 `eq:constants-L`. The witness is explicitly chosen as
`2n + 1` beyond a common half-line threshold. -/
theorem exists_odd_baseScale {κ : ℝ} (hκ : 7 * orderedKappaZero + 7 ≤ κ) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      2400 ≤ Real.rpow L (1 / 8 - 3 * orderedEpsilon / 2) ∧
      orderedFluctuationConstant * Real.rpow L (-3 / 8 + 6 * orderedEpsilon) ≤ 1 / 16 ∧
      κ ≤ L * (κ - 6 * orderedKappaZero - 4) - 1 ∧
      orderedReblockingConstant * Real.rpow L 3 *
          Real.exp (-L * (κ - orderedKappaZero - 1) + κ) ≤ 1 / 2 := by
  obtain ⟨hpow, hdecay⟩ := ordered_scale_exponents_pos
  obtain ⟨hκ₀, -, -, -⟩ := ordered_constants_pos
  have hlinear : 0 < κ - 6 * orderedKappaZero - 4 := by linarith
  have hexp : 0 < κ - orderedKappaZero - 1 := by linarith
  have hlarge := (tendsto_rpow_atTop hpow).eventually_ge_atTop 2400
  have hsmall : Tendsto
      (fun x : ℝ ↦ orderedFluctuationConstant *
        Real.rpow x (-3 / 8 + 6 * orderedEpsilon)) atTop (𝓝 0) := by
    have heq : -3 / 8 + 6 * orderedEpsilon = -(3 / 8 - 6 * orderedEpsilon) := by ring
    rw [heq]
    have hconst : Tendsto (fun _ : ℝ ↦ orderedFluctuationConstant) atTop
        (𝓝 orderedFluctuationConstant) := tendsto_const_nhds
    simpa using hconst.mul (tendsto_rpow_neg_atTop hdecay)
  have hsmall' : ∀ᶠ x : ℝ in atTop,
      orderedFluctuationConstant * Real.rpow x (-3 / 8 + 6 * orderedEpsilon) ≤ 1 / 16 :=
    hsmall.eventually (Iic_mem_nhds (by norm_num))
  have htail : Tendsto
      (fun x : ℝ ↦ orderedReblockingConstant * Real.rpow x 3 *
        Real.exp (-x * (κ - orderedKappaZero - 1) + κ)) atTop (𝓝 0) := by
    have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3
      (κ - orderedKappaZero - 1) hexp
    have hconst : Tendsto (fun _ : ℝ ↦ orderedReblockingConstant * Real.exp κ) atTop
        (𝓝 (orderedReblockingConstant * Real.exp κ)) := tendsto_const_nhds
    have hmul := hconst.mul hbase
    have hmul0 : Tendsto
        (fun x : ℝ ↦ (orderedReblockingConstant * Real.exp κ) *
          (Real.rpow x 3 * Real.exp (-(κ - orderedKappaZero - 1) * x))) atTop (𝓝 0) := by
      simpa using hmul
    refine hmul0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.exp_add]
    ring_nf
  have htail' : ∀ᶠ x : ℝ in atTop,
      orderedReblockingConstant * Real.rpow x 3 *
        Real.exp (-x * (κ - orderedKappaZero - 1) + κ) ≤ 1 / 2 :=
    htail.eventually (Iic_mem_nhds (by norm_num))
  have hall := hlarge.and (hsmall'.and htail')
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hall
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt
    (max x₀ (max 5 ((κ + 1) / (κ - 6 * orderedKappaZero - 4))))
  have h5max : (5 : ℝ) ≤
      max x₀ (max 5 ((κ + 1) / (κ - 6 * orderedKappaZero - 4))) :=
    (le_max_left 5 _).trans (le_max_right x₀ _)
  have hn5R : (5 : ℝ) < n := h5max.trans_lt hn
  have hn5 : 5 < n := by exact_mod_cast hn5R
  have hcast : (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * n + 1 by omega)
  have hx : x₀ ≤ ((2 * n + 1 : ℕ) : ℝ) :=
    (le_max_left _ _).trans (hn.le.trans hcast)
  obtain ⟨hLlarge, ⟨hLsmall, hLtail⟩⟩ := hx₀ _ hx
  have hratio : (κ + 1) / (κ - 6 * orderedKappaZero - 4) ≤
      ((2 * n + 1 : ℕ) : ℝ) := by
    have hratioMax : (κ + 1) / (κ - 6 * orderedKappaZero - 4) ≤
        max x₀ (max 5 ((κ + 1) / (κ - 6 * orderedKappaZero - 4))) :=
      (le_max_right 5 _).trans (le_max_right x₀ _)
    exact hratioMax.trans (hn.le.trans hcast)
  have hlinear' := (div_le_iff₀ hlinear).1 hratio
  push_cast at hlinear'
  refine ⟨2 * n + 1, by simp, by omega, ?_, ?_, ?_, ?_⟩
  · simpa using hLlarge
  · simpa using hLsmall
  · have hreal : κ ≤ (2 * (n : ℝ) + 1) *
        (κ - 6 * orderedKappaZero - 4) - 1 := by linarith
    convert hreal using 1
    all_goals norm_num
  · simpa using hLtail

/-- **The block-scale window is nonempty.** For a natural base `L ≥ 2`, positive primitive
decay rates `γ_w, γ_P` and positive radius exponent `α₀`, some real power `M = L^n` satisfies
the six conditions in QEM1 `eq:constants-M`. -/
theorem exists_blockScale_power {L : ℕ} (hL : 2 ≤ L) {γ_w γ_P α₀ κHat M_F : ℝ}
    (hγw : 0 < γ_w) (hγP : 0 < γ_P) (hα₀ : 0 < α₀) :
    ∃ n : ℕ, let M : ℝ := L ^ n
      (L : ℝ) ^ 2 ≤ M ∧ 4 * L < M ∧ 16 ≤ γ_w * M ∧
        1 + Real.exp κHat ≤ Real.rpow M α₀ ∧ M_F ≤ M ∧
          804 * α₀ * Real.log M ≤ γ_P * M := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le one_lt_two hL)
  have hMtop : Tendsto (fun n : ℕ ↦ ((L : ℝ) ^ n)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hL'
  have hL2 := hMtop.eventually_ge_atTop ((L : ℝ) ^ 2)
  have h4L := hMtop.eventually_gt_atTop (4 * (L : ℝ))
  have hγwM := (hMtop.const_mul_atTop hγw).eventually_ge_atTop 16
  have hα := ((tendsto_rpow_atTop hα₀).comp hMtop).eventually_ge_atTop
    (1 + Real.exp κHat)
  have hMF := hMtop.eventually_ge_atTop M_F
  have hratio : Tendsto (fun x : ℝ ↦ (804 * α₀) * Real.log x / x) atTop (𝓝 0) := by
    simpa only [id_eq] using
      (Real.isLittleO_log_id_atTop.const_mul_left (804 * α₀)).tendsto_div_nhds_zero
  have hratioM : Tendsto (fun n : ℕ ↦
      (804 * α₀) * Real.log ((L : ℝ) ^ n) / ((L : ℝ) ^ n)) atTop (𝓝 0) :=
    hratio.comp hMtop
  have hlog := hratioM.eventually (Iic_mem_nhds hγP)
  have hev : ∀ᶠ n : ℕ in atTop, let M : ℝ := L ^ n
      (L : ℝ) ^ 2 ≤ M ∧ 4 * L < M ∧ 16 ≤ γ_w * M ∧
        1 + Real.exp κHat ≤ Real.rpow M α₀ ∧ M_F ≤ M ∧
          804 * α₀ * Real.log M ≤ γ_P * M := by
    filter_upwards [hL2, h4L, hγwM, hα, hMF, hlog] with n hnL2 hn4L hnγw hnα hnMF hnlog
    have hMpos : 0 < ((L : ℝ) ^ n) := pow_pos (zero_lt_one.trans hL') _
    have hnlog' := (div_le_iff₀ hMpos).1 hnlog
    exact ⟨hnL2, hn4L, hnγw, hnα, hnMF, by simpa [mul_assoc] using hnlog'⟩
  exact hev.exists

/-- The response exponent before the transfer loss, at `s = 1/2`, is `17/400`. -/
def orderedReferenceExponent : ℝ :=
  1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon

/-- The loss `2a_L/N_*`, where `a_L = (L³-1)/(L-1)³` and `N_* = 8L³`. -/
def orderedTransferLoss (L : ℝ) : ℝ :=
  2 * ((L ^ 3 - 1) / (L - 1) ^ 3) / (8 * L ^ 3)

/-- The exponent left after transferring from the reference tori. -/
def orderedSigma (L : ℝ) : ℝ :=
  orderedReferenceExponent - orderedTransferLoss L

theorem orderedReferenceExponent_eq : orderedReferenceExponent = 17 / 400 := by
  norm_num [orderedReferenceExponent, orderedEpsilon]

/-- **The transfer exponent is positive.** For `L ≥ 5`, `2a_L/N_* < 1/256 < 17/400`, so
`σ = 𝔢 - 2a_L/N_* > 0`. -/
theorem orderedSigma_pos {L : ℝ} (hL : 5 ≤ L) : 0 < orderedSigma L := by
  have hL0 : 0 < L := by linarith
  have hLm : 0 < L - 1 := by linarith
  have hcub : (64 : ℝ) ≤ (L - 1) ^ 3 := by
    have h4 : (4 : ℝ) ≤ L - 1 := by linarith
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 3]
  have hnonneg : 0 ≤ L ^ 3 * ((L - 1) ^ 3 - 64) :=
    mul_nonneg (pow_nonneg hL0.le 3) (sub_nonneg.2 hcub)
  have hpoly : 64 * (L ^ 3 - 1) < L ^ 3 * (L - 1) ^ 3 := by linarith
  have hden : 0 < 4 * L ^ 3 * (L - 1) ^ 3 := by positivity
  have hloss : orderedTransferLoss L < 1 / 256 := by
    rw [orderedTransferLoss]
    have heq : 2 * ((L ^ 3 - 1) / (L - 1) ^ 3) / (8 * L ^ 3) =
        (L ^ 3 - 1) / (4 * L ^ 3 * (L - 1) ^ 3) := by
      field_simp
      ring
    rw [heq, div_lt_iff₀ hden]
    nlinarith
  rw [orderedSigma, orderedReferenceExponent_eq]
  linarith

/-- **The response exponent at a smaller `ε`** (QED3.tex 31a47c5, L20930–20940: for
`1 - α < ε ≤ ε̄` and `s = 1/2`, `𝔢 = s(1/4 - 9ε) - 12ε ≥ 17/400`): `𝔢` decreases in `ε`, so its
value at `ε̄` (`orderedReferenceExponent`) is a lower bound. -/
theorem orderedReferenceExponent_le {ε : ℝ} (hε : ε ≤ orderedEpsilon) :
    orderedReferenceExponent ≤ 1 / 2 * (1 / 4 - 9 * ε) - 12 * ε := by
  rw [orderedReferenceExponent]
  linarith

/-- **The transfer exponent is positive at every `ε ≤ ε̄`** (QED3.tex 31a47c5, L20941–20946 and
`eq:transfer-charge-exponents` L19818–19822): for `L ≥ 5` and `ε ≤ 1/200`,
`σ = 𝔢 - 2a_L/N_* > 0` with `𝔢 = (1/2)(1/4 - 9ε) - 12ε`, `N_* = 8L³`, `a_L = (L³-1)/(L-1)³`. -/
theorem sigma_pos_of_le_orderedEpsilon {ε L : ℝ} (hL : 5 ≤ L) (hε : ε ≤ orderedEpsilon) :
    0 < 1 / 2 * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L := by
  have h₁ := orderedSigma_pos hL
  have h₂ := orderedReferenceExponent_le hε
  rw [orderedSigma] at h₁
  linarith

/-- The physical charge ceiling chosen after the reference mass is positive. -/
def physicalChargeCeiling (e₁ h : ℝ) : ℝ :=
  if h = 1 then e₁ else min (e₁ / Real.sqrt h) (1 / (Real.sqrt h * Real.log h))

theorem physicalChargeCeiling_pos {e₁ h : ℝ} (he₁ : 0 < e₁) (hh : 1 ≤ h) :
    0 < physicalChargeCeiling e₁ h := by
  rw [physicalChargeCeiling]
  split_ifs with heq
  · exact he₁
  · have hh' : 1 < h := lt_of_le_of_ne hh (Ne.symm heq)
    exact lt_min (div_pos he₁ (Real.sqrt_pos.2 (zero_lt_one.trans_le hh)))
      (one_div_pos.2 (mul_pos (Real.sqrt_pos.2 (zero_lt_one.trans_le hh))
        (Real.log_pos hh')))

/-- **The physical charge ceiling has both advertised consequences.** If
`e ≤ e_G`, then the largest running charge is at most `e₁`, and
`e √h log h ≤ 1`. This is `eq:constants-physical-charge` and the sentence after it (current
QED3.tex 31a47c5, L21229–21240; OLD QEM1 lines 1198--1208). -/
theorem physicalChargeCeiling_spec {e₁ h e : ℝ} (hh : 1 ≤ h)
    (heG : e ≤ physicalChargeCeiling e₁ h) :
    e * Real.sqrt h ≤ e₁ ∧ e * Real.sqrt h * Real.log h ≤ 1 := by
  rw [physicalChargeCeiling] at heG
  split_ifs at heG with h1
  · subst h
    simpa using heG
  · have hh' : 1 < h := lt_of_le_of_ne hh (Ne.symm h1)
    have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 (zero_lt_one.trans hh')
    have hlog : 0 < Real.log h := Real.log_pos hh'
    refine ⟨?_, ?_⟩
    · calc
        e * Real.sqrt h ≤ (e₁ / Real.sqrt h) * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (heG.trans (min_le_left _ _)) hsqrt.le
        _ = e₁ := div_mul_cancel₀ e₁ hsqrt.ne'
    · calc
        e * Real.sqrt h * Real.log h
            ≤ (1 / (Real.sqrt h * Real.log h)) *
                (Real.sqrt h * Real.log h) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (heG.trans (min_le_right _ _))
                (mul_nonneg hsqrt.le hlog.le)
        _ = 1 := one_div_mul_cancel (mul_ne_zero hsqrt.ne' hlog.ne')

/-- **The physical ceiling is below the terminal ceiling**: `e_G ≤ ē₁` for `h ≥ 1`, `ē₁ ≥ 0`
(`eq:constants-physical-charge`, QED3.tex 31a47c5 L21229–21236). -/
theorem physicalChargeCeiling_le {e₁ h : ℝ} (he₁ : 0 ≤ e₁) (hh : 1 ≤ h) :
    physicalChargeCeiling e₁ h ≤ e₁ := by
  rw [physicalChargeCeiling]
  split_ifs with h1
  · exact le_rfl
  · refine (min_le_left _ _).trans (div_le_self he₁ ?_)
    rw [Real.one_le_sqrt]
    exact hh

/-- **The bare charge is below the running charges** (QED3.tex 31a47c5,
`eq:rgfl-physical-scales` L13337–13341 at `j = 0`): `q = e √η ≤ e √h` for `η = L^{-N}`, `L ≥ 1`,
`h ≥ 1`. -/
theorem mul_sqrt_zpow_le_mul_sqrt {e h L : ℝ} (N : ℕ) (he : 0 ≤ e) (hL : 1 ≤ L) (hh : 1 ≤ h) :
    e * Real.sqrt (L ^ (-(N : ℤ))) ≤ e * Real.sqrt h := by
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) he
  exact (zpow_le_one_of_nonpos₀ hL (by simp)).trans hh

/-- **The bare mass window is below `1/8`** (the strict inequality of `eq:rgfl-bare-mass-bound`,
QED3.tex 31a47c5 L13765–13768: `|m_{0,N}(e)| ≤ ⅛ q^{3/4-8ε} < ⅛`, `q = e L^{-N/2}`): on the
charge range `0 < e √h ≤ ē₁ < 1` of the flow (L13379–13380; `ē₁ ≤ 1/3`, L13362), for `h ≥ 1`
and `ε < 3/32`. -/
theorem abs_lt_one_eighth_of_le_bareMassWindow {m e h e₁ ε L : ℝ} (N : ℕ) (hL : 1 ≤ L)
    (hh : 1 ≤ h) (he : 0 < e) (heh : e * Real.sqrt h ≤ e₁) (he₁ : e₁ < 1) (hε : ε < 3 / 32)
    (hm : |m| ≤ 1 / 8 * (e * Real.sqrt (L ^ (-(N : ℤ)))) ^ (3 / 4 - 8 * ε)) :
    |m| < 1 / 8 := by
  have hq0 : 0 ≤ e * Real.sqrt (L ^ (-(N : ℤ))) := mul_nonneg he.le (Real.sqrt_nonneg _)
  have hq1 : e * Real.sqrt (L ^ (-(N : ℤ))) < 1 :=
    ((mul_sqrt_zpow_le_mul_sqrt N he.le hL hh).trans heh).trans_lt he₁
  have hlt := Real.rpow_lt_one hq0 hq1 (by linarith : (0 : ℝ) < 3 / 4 - 8 * ε)
  linarith

/-- `(√L e)^a = L^{a/2} e^a` for `L, e ≥ 0`: one level up, the running charge `e_{j+1} = √L e_j`
of `eq:rgfl-physical-scales` (QED3.tex 31a47c5 L13337–13341) scales every weight `e^a` by
`L^{a/2}`. -/
theorem rpow_sqrt_mul {L e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e) (a : ℝ) :
    (Real.sqrt L * e) ^ a = L ^ (a / 2) * e ^ a := by
  rw [Real.mul_rpow (Real.sqrt_nonneg L) he, Real.sqrt_eq_rpow, ← Real.rpow_mul hL]
  congr 2
  ring

/-- **The charge ratio** (eq:rgfl-summable-charge, QED3.tex 31a47c5 L13591–13596):
`e_j^ε = L^{-ε/2} e_{j+1}^ε` for `e_{j+1} = √L e_j`. -/
theorem rpow_eq_rpow_neg_mul_rpow_sqrt_mul {L e : ℝ} (hL : 0 < L) (he : 0 ≤ e) (ε : ℝ) :
    e ^ ε = L ^ (-ε / 2) * (Real.sqrt L * e) ^ ε := by
  rw [rpow_sqrt_mul hL.le he, ← mul_assoc, ← Real.rpow_add hL,
    show -ε / 2 + ε / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- **The mass window ratio** (eq:rgfl-window-estimates, QED3.tex 31a47c5 L13561–13564:
`L⁻¹ w_{j+1}^m / w_j^m = L^{-5/8-4ε} ≤ 1/4` for `w_j^m = e_j^{3/4-8ε}`), from the scale
condition `L^{-5/8} ≤ 1/4` (L13378). -/
theorem inv_mul_massWindow_le {L e ε : ℝ} (hL : 1 ≤ L) (he : 0 ≤ e) (hε : 0 ≤ ε)
    (hL58 : L ^ (-5 / 8 : ℝ) ≤ 1 / 4) :
    L⁻¹ * (Real.sqrt L * e) ^ (3 / 4 - 8 * ε) ≤ e ^ (3 / 4 - 8 * ε) / 4 := by
  have hL0 : 0 < L := by linarith
  rw [rpow_sqrt_mul hL0.le he, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hL0]
  have h1 : L ^ (-1 + (3 / 4 - 8 * ε) / 2) ≤ 1 / 4 :=
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans hL58
  have h2 := Real.rpow_nonneg he (3 / 4 - 8 * ε)
  nlinarith

/-- **The vacuum window ratio** (proof of `thm:rgfl-terminal-zero-pair`, QED3.tex 31a47c5
L13710–13725: `L^{-3} e_{j+1}^b / e_j^b = L^{-23/8-3ε} ≤ 1/16` for `b = 1/4 - 6ε`, `L ≥ 13`):
for `L ≥ 4` and `0 ≤ b ≤ 2`. -/
theorem inv_pow_three_mul_vacuumWindow_le {L e b : ℝ} (hL : 4 ≤ L) (he : 0 ≤ e) (hb : b ≤ 2) :
    (L ^ 3)⁻¹ * (Real.sqrt L * e) ^ b ≤ e ^ b / 16 := by
  have hL0 : 0 < L := by linarith
  rw [rpow_sqrt_mul hL0.le he, ← mul_assoc]
  have h1 : (L ^ 3)⁻¹ * L ^ (b / 2) ≤ 1 / 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]
    have h3 : L ^ (-((3 : ℕ) : ℝ) + b / 2) ≤ L ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    refine h3.trans ?_
    rw [Real.rpow_neg hL0.le, Real.rpow_two, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 := Real.rpow_nonneg he b
  nlinarith

/-- **The reference-volume massive tail.** With `R* = h M r_K / L`, the scale inequalities
`1 / L < m̄ h`, `M ≥ L²` and `r_K ≥ -log (e √h)` imply
`exp (-m̄ R*) ≤ e √h`. This is VTM1 `eq:transfer-volume-error`, lines 1111--1119. -/
theorem exp_neg_mass_mul_referenceScale_le {mBar h M rK L e : ℝ} (hh : 0 < h)
    (hL : 0 < L) (he : 0 < e) (hrK : 0 ≤ rK) (hmh : 1 / L < mBar * h)
    (hM : L ^ 2 ≤ M) (hvK : -Real.log (e * Real.sqrt h) ≤ rK) :
    Real.exp (-(mBar * (h * M * rK / L))) ≤ e * Real.sqrt h := by
  have hM0 : 0 ≤ M := le_trans (sq_nonneg L) hM
  have hfactor : 0 ≤ M * rK / L := div_nonneg (mul_nonneg hM0 hrK) hL.le
  have hfirst : (1 / L) * (M * rK / L) ≤
      (mBar * h) * (M * rK / L) :=
    mul_le_mul_of_nonneg_right hmh.le hfactor
  have hsecond : rK ≤ M * rK / L ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hL)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hM hrK
  have hscale : rK ≤ mBar * (h * M * rK / L) := by
    calc
      rK ≤ M * rK / L ^ 2 := hsecond
      _ = (1 / L) * (M * rK / L) := by field_simp
      _ ≤ (mBar * h) * (M * rK / L) := hfirst
      _ = mBar * (h * M * rK / L) := by ring
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  calc
    Real.exp (-(mBar * (h * M * rK / L)))
        ≤ Real.exp (Real.log (e * Real.sqrt h)) := by
          apply Real.exp_le_exp.mpr
          linarith
    _ = e * Real.sqrt h := Real.exp_log (mul_pos he hsqrt)

/-- The connected-logarithm constant `c_S` in the running-charge inventory. -/
def orderedConnectedLogConstant (κ : ℝ) : ℝ :=
  10 ^ (5 : ℕ) * orderedVolumeConstant ^ (5 : ℕ) * orderedKZero ^ (5 : ℕ) *
    Real.exp (6 * κ)

/-- **One half-line satisfies the full running-charge inventory.** This is the explicit
instantiation of `Real.exists_forall_ge_mul_rpow_mul_exp_neg_le` with all 26 conditions in QEM1
`eq:constants-running-inventory`, lines 1064--1097. The four two-term conditions are obtained by
assigning half of their common budget to each summand. -/
theorem exists_runningChargeThreshold {ε L M Cw cGamma cC CT CB CV aPrime κ : ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon) :
    ∃ V > 0, ∀ v ≥ V,
      v ^ (9 : ℝ) * Real.exp (-(ε / 4) * v) ≤ 1 ∧
      Real.exp (-(5 * ε / 2) * v) ≤ 1 / 2 ∧
      orderedFluctuationConstant * Real.exp (-ε * v) ≤ 1 ∧
      3 * M * Real.exp (-ε * v) ≤ 1 ∧
      2 * Cw ^ 2 * cGamma ^ 2 * cC * Real.exp (-(ε / 4) * v) ≤ 1 ∧
      16 * orderedVolumeConstant * cGamma * Cw * CT ^ 2 * M ^ 3 *
          Real.exp (-(ε / 2) * v) ≤ 1 ∧
      96 * M ^ 3 * Real.exp (-(1 / 4) * v) ≤ 1 ∧
      32 * Cw * CT * Real.exp (-(3 * ε / 2) * v) ≤ 1 ∧
      88 * M ^ 3 * Real.exp (-(1 / 4 - 6 * ε) * v) ≤ 1 ∧
      112 * Cw ^ 2 * cGamma * Real.exp (-(2 * ε) * v) ≤ 3 ∧
      orderedConnectedLogConstant κ * Real.exp (-(1 / 4 - 5 * ε) * v) ≤ 1 ∧
      orderedConnectedLogConstant κ * L ^ 3 * Real.exp (-ε * v) ≤ 1 ∧
      36 * orderedVolumeConstant ^ 2 * orderedKZero ^ 2 *
          Real.exp (-(1 / 4 - 5 * ε) * v) ≤ 1 ∧
      Real.exp (-ε * v) ≤ 1 / 4 ∧
      3 * M * Real.exp (-(1 / 4 + ε) * v) +
          3 * M * Real.exp (-(2 * ε) * v) ≤ 1 ∧
      Real.exp (-(1 / 4) * v) + Real.exp (-ε * v) ≤ 1 ∧
      160 * L ^ (1 + 3 * ε / 2) * M * Real.exp (-ε * v) ≤ 1 ∧
      90 * orderedVolumeConstant * L * M * Real.exp (-ε * v) ≤ 1 ∧
      9 * M * L ^ ε * Real.exp (-(2 * ε) * v) ≤ 1 ∧
      2 * M * v * Real.exp (-ε * v) + 32 * M * Real.exp (-ε * v) ≤ 1 ∧
      8 * CB * v ^ (19 : ℝ) * Real.exp (-(3 / 4 - 3 * ε) * v) ≤ 1 ∧
      8 * Real.exp (-(3 / 4 - 7 * ε / 2) * v) ≤ 1 ∧
      6 * L * Real.exp (-ε * v) ≤ 1 ∧
      4 * CV * aPrime * Real.exp (-ε * v) ≤ 1 ∧
      4 * Real.exp (-(1 / 4 + 2 * ε) * v) +
          2 * Real.exp (-(3 * ε) * v) ≤ 1 ∧
      8 * orderedReblockingConstant * L ^ 3 * cC * M ^ 3 *
          Real.exp (-(2 * ε) * v) ≤ 1 := by
  let A : Fin 30 → ℝ := ![
    1, 1, orderedFluctuationConstant, 3 * M,
    2 * Cw ^ 2 * cGamma ^ 2 * cC,
    16 * orderedVolumeConstant * cGamma * Cw * CT ^ 2 * M ^ 3,
    96 * M ^ 3, 32 * Cw * CT, 88 * M ^ 3, 112 * Cw ^ 2 * cGamma,
    orderedConnectedLogConstant κ, orderedConnectedLogConstant κ * L ^ 3,
    36 * orderedVolumeConstant ^ 2 * orderedKZero ^ 2, 1,
    3 * M, 3 * M, 1, 1, 160 * L ^ (1 + 3 * ε / 2) * M,
    90 * orderedVolumeConstant * L * M, 9 * M * L ^ ε, 2 * M, 32 * M,
    8 * CB, 8, 6 * L, 4 * CV * aPrime, 4, 2,
    8 * orderedReblockingConstant * L ^ 3 * cC * M ^ 3]
  let d : Fin 30 → ℝ := ![
    9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 19, 0, 0, 0, 0, 0, 0]
  let rate : Fin 30 → ℝ := ![
    ε / 4, 5 * ε / 2, ε, ε, ε / 4, ε / 2, 1 / 4, 3 * ε / 2,
    1 / 4 - 6 * ε, 2 * ε, 1 / 4 - 5 * ε, ε, 1 / 4 - 5 * ε, ε,
    1 / 4 + ε, 2 * ε, 1 / 4, ε, ε, ε, 2 * ε, ε, ε,
    3 / 4 - 3 * ε, 3 / 4 - 7 * ε / 2, ε, ε, 1 / 4 + 2 * ε, 3 * ε, 2 * ε]
  let budget : Fin 30 → ℝ := ![
    1, 1 / 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1 / 4,
    1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 1, 1, 1 / 2, 1 / 2, 1,
    1, 1, 1, 1 / 2, 1 / 2, 1]
  have hεbound : ε ≤ 1 / 200 := by simpa [orderedEpsilon] using hεmax
  obtain ⟨V, hV, htail⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    A d rate budget (by
      intro i
      fin_cases i <;> dsimp [rate] <;> nlinarith [hε, hεbound]) (by
      intro i
      fin_cases i <;> norm_num [budget])
  refine ⟨V, hV, fun v hv ↦ ?_⟩
  have h := htail v hv
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  have h14 := h 14
  have h15 := h 15
  have h16 := h 16
  have h17 := h 17
  have h18 := h 18
  have h19 := h 19
  have h20 := h 20
  have h21 := h 21
  have h22 := h 22
  have h23 := h 23
  have h24 := h 24
  have h25 := h 25
  have h26 := h 26
  have h27 := h 27
  have h28 := h 28
  have h29 := h 29
  dsimp [A, d, rate, budget] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  dsimp [A, d, rate, budget] at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  dsimp [A, d, rate, budget] at h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  simp only [Real.rpow_zero, one_mul, mul_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [Real.rpow_zero, one_mul, mul_one] at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  simp only [Real.rpow_zero, Real.rpow_one, mul_one] at h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  have h1415 : 3 * M * Real.exp (-(1 / 4 + ε) * v) +
      3 * M * Real.exp (-(2 * ε) * v) ≤ 1 := by linarith
  have h1617 : Real.exp (-(1 / 4) * v) + Real.exp (-ε * v) ≤ 1 := by linarith
  have h2122 : 2 * M * v * Real.exp (-ε * v) +
      32 * M * Real.exp (-ε * v) ≤ 1 := by linarith
  have h2728 : 4 * Real.exp (-(1 / 4 + 2 * ε) * v) +
      2 * Real.exp (-(3 * ε) * v) ≤ 1 := by linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h1415, h1617, h18, h19, h20, h2122, h23, h24, h25, h26, h2728, h29⟩

/-- **One half-line satisfies every polynomial-exponential terminal bound.** The second, third,
fifth, eighth and ninth clauses are the terminal inventory after moving the positive exponential
on the right to the left. The sixth clause is the common bound for the two superlinear tails, and
the seventh is the residual twist tail. Together with the displayed geometric thresholds these
are exactly the reductions in QEM1 lines 1126--1181. -/
theorem exists_terminalChargeThreshold {ε L M C0 bMinus cKappa CSigma gammaSigma NStar : ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon) (hL : 1 < L) :
    ∃ V > 0, ∀ v ≥ V,
      8 ≤ v ∧ 31 * L + 17 ≤ v ∧ 28 ≤ 9 * v ^ (8 : ℕ) ∧
      4 * C0 ^ 2 ≤ v ∧ 2 / (gammaSigma * M) ≤ v ∧
      (orderedFluctuationConstant + 2) * Real.exp (-ε * v) ≤
        (1 / 16) * (1 - L ^ (-ε / 2)) ∧
      8 * C0 ^ 2 * (L * M) ^ 6 * bMinus⁻¹ * v ^ (12 : ℝ) *
          Real.exp (-(ε / 2) * v) +
        8 * C0 ^ 2 * L * (L * M) ^ 7 * v ^ (14 : ℝ) *
          Real.exp (-(ε / 2) * v) ≤ 1 ∧
      4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
          (L * M) ^ 3 * v ^ (6 : ℝ) * Real.exp (-ε * v) ≤ 1 ∧
      Real.exp (-(1 / 4 - 9 * ε) * v) ≤ 1 / 8 ∧
      4 * C0 * (L * M) ^ 2 * v ^ (23 : ℝ) * Real.exp (-ε * v) ≤ 1 / 2 ∧
      24 * (L * M) ^ 3 * v ^ (6 : ℝ) * Real.exp (-v) ≤ 1 ∧
      CSigma * Real.exp (-v) ≤ 1 ∧
      L ^ 3 * M * v ^ (2 : ℝ) * Real.exp (-(2 * v)) ≤ 1 ∧
      6 * NStar * M * v ^ (3 : ℝ) * Real.exp (-(2 * v)) +
          3 * NStar * M * v ^ (2 : ℝ) * Real.exp (-v) ≤ Real.pi ^ 2 := by
  have hLpow : L ^ (-ε / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
  have hbudget0 : 0 < (1 / 16 : ℝ) * (1 - L ^ (-ε / 2)) := by positivity
  let A : Fin 11 → ℝ := ![
    orderedFluctuationConstant + 2,
    8 * C0 ^ 2 * (L * M) ^ 6 * bMinus⁻¹,
    8 * C0 ^ 2 * L * (L * M) ^ 7,
    4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (L * M) ^ 3,
    1, 4 * C0 * (L * M) ^ 2, 24 * (L * M) ^ 3, CSigma,
    L ^ 3 * M, 6 * NStar * M, 3 * NStar * M]
  let d : Fin 11 → ℝ := ![0, 12, 14, 6, 0, 23, 6, 0, 2, 3, 2]
  let rate : Fin 11 → ℝ := ![
    ε, ε / 2, ε / 2, ε, 1 / 4 - 9 * ε, ε, 1, 1, 2, 2, 1]
  let budget : Fin 11 → ℝ := ![
    (1 / 16) * (1 - L ^ (-ε / 2)), 1 / 2, 1 / 2, 1, 1 / 8,
    1 / 2, 1, 1, 1, Real.pi ^ 2 / 2, Real.pi ^ 2 / 2]
  have hεbound : ε ≤ 1 / 200 := by simpa [orderedEpsilon] using hεmax
  obtain ⟨V0, hV0, htail⟩ := Real.exists_forall_ge_mul_rpow_mul_exp_neg_le
    A d rate budget (by
      intro i
      fin_cases i <;> dsimp [rate] <;> nlinarith [hε, hεbound]) (by
      intro i
      fin_cases i <;> dsimp [budget]
      · exact hbudget0
      all_goals positivity)
  let V := max V0
    (max 8 (max (31 * L + 17) (max (4 * C0 ^ 2) (2 / (gammaSigma * M)))))
  refine ⟨V, hV0.trans_le (le_max_left _ _), fun v hv ↦ ?_⟩
  have hv0 : V0 ≤ v := (le_max_left _ _).trans hv
  have hv8 : 8 ≤ v :=
    (le_max_left 8 _).trans ((le_max_right V0 _).trans hv)
  have hvL : 31 * L + 17 ≤ v :=
    (le_max_left (31 * L + 17) _).trans
      ((le_max_right 8 _).trans ((le_max_right V0 _).trans hv))
  have hvC : 4 * C0 ^ 2 ≤ v :=
    (le_max_left (4 * C0 ^ 2) _).trans
      ((le_max_right (31 * L + 17) _).trans
        ((le_max_right 8 _).trans ((le_max_right V0 _).trans hv)))
  have hvGamma : 2 / (gammaSigma * M) ≤ v :=
    (le_max_right (4 * C0 ^ 2) _).trans
      ((le_max_right (31 * L + 17) _).trans
        ((le_max_right 8 _).trans ((le_max_right V0 _).trans hv)))
  have hv4 : (4 : ℝ) ≤ v := by linarith
  have hvpow : (4 : ℝ) ^ 8 ≤ v ^ 8 :=
    pow_le_pow_left₀ (by norm_num) hv4 8
  have hp0 : 28 ≤ 9 * v ^ (8 : ℕ) := by nlinarith
  have h := htail v hv0
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  dsimp [A, d, rate, budget] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [Real.rpow_zero, mul_one, one_mul] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h12 := add_le_add h1 h2
  have h910 := add_le_add h9 h10
  have h12' : 8 * C0 ^ 2 * (L * M) ^ 6 * bMinus⁻¹ * v ^ (12 : ℝ) *
        Real.exp (-(ε / 2) * v) +
      8 * C0 ^ 2 * L * (L * M) ^ 7 * v ^ (14 : ℝ) *
        Real.exp (-(ε / 2) * v) ≤ 1 := by linarith
  have h910' : 6 * NStar * M * v ^ (3 : ℝ) * Real.exp (-(2 * v)) +
      3 * NStar * M * v ^ (2 : ℝ) * Real.exp (-v) ≤ Real.pi ^ 2 := by
    calc
      _ ≤ Real.pi ^ 2 / 2 + Real.pi ^ 2 / 2 := by
        simpa only [neg_mul, neg_one_mul, one_mul] using h910
      _ = Real.pi ^ 2 := by ring
  have h6' : 24 * (L * M) ^ 3 * v ^ (6 : ℝ) * Real.exp (-v) ≤ 1 := by
    simpa only [neg_one_mul] using h6
  have h7' : CSigma * Real.exp (-v) ≤ 1 := by
    simpa only [neg_one_mul] using h7
  have h8' : L ^ 3 * M * v ^ (2 : ℝ) * Real.exp (-(2 * v)) ≤ 1 := by
    simpa only [neg_mul] using h8
  exact ⟨hv8, hvL, hp0, hvC, hvGamma, h0, h12', h3, h4, h5, h6', h7', h8',
    h910'⟩

/-- **The probe charge ceiling** (QED3.tex 31a47c5, `eq:constants-probe-charge`, L21274–21283):
`min {e_G, e_♯(β), 1, (b(dd*β)/(2C_f))^{1/σ}}`, the largest charge `e_β` the source admits, for
the physical ceiling `e_G`, the probe threshold `e_♯(β)` of `prop:interacting-positive-threshold`,
the one-loop coefficient `b`, the constant `C_f = 8C_U + 3C_U²` (L20851–20852) and the exponent
`σ`. -/
def probeChargeCeiling (eG eSharp b Cf σ : ℝ) : ℝ :=
  min eG (min eSharp (min 1 ((b / (2 * Cf)) ^ (1 / σ))))

theorem probeChargeCeiling_pos {eG eSharp b Cf σ : ℝ} (heG : 0 < eG) (heSharp : 0 < eSharp)
    (hb : 0 < b) (hCf : 0 < Cf) : 0 < probeChargeCeiling eG eSharp b Cf σ :=
  lt_min heG (lt_min heSharp (lt_min zero_lt_one
    (Real.rpow_pos_of_pos (div_pos hb (mul_pos two_pos hCf)) _)))

theorem probeChargeCeiling_le_physical (eG eSharp b Cf σ : ℝ) :
    probeChargeCeiling eG eSharp b Cf σ ≤ eG :=
  min_le_left _ _

theorem probeChargeCeiling_le_sharp (eG eSharp b Cf σ : ℝ) :
    probeChargeCeiling eG eSharp b Cf σ ≤ eSharp :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem probeChargeCeiling_le_one (eG eSharp b Cf σ : ℝ) :
    probeChargeCeiling eG eSharp b Cf σ ≤ 1 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- **`C_f e^σ ≤ b/2` on the probe interval** (QED3.tex 31a47c5, L21282: "In particular
`C_f e^σ ≤ b(dd*β)/2`"): for every `0 ≤ e ≤ e_β`, `b > 0`, `C_f > 0`, `σ > 0`. -/
theorem mul_rpow_le_half_of_le_probeChargeCeiling {eG eSharp b Cf σ e : ℝ} (hb : 0 < b)
    (hCf : 0 < Cf) (hσ : 0 < σ) (he : 0 ≤ e) (heβ : e ≤ probeChargeCeiling eG eSharp b Cf σ) :
    Cf * e ^ σ ≤ b / 2 := by
  have hbase : 0 < b / (2 * Cf) := div_pos hb (mul_pos two_pos hCf)
  have hle : e ≤ (b / (2 * Cf)) ^ (1 / σ) :=
    heβ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  calc Cf * e ^ σ ≤ Cf * ((b / (2 * Cf)) ^ (1 / σ)) ^ σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he hle hσ.le) hCf.le
    _ = b / 2 := by
        rw [← Real.rpow_mul hbase.le, one_div, inv_mul_cancel₀ hσ.ne', Real.rpow_one]
        field_simp

/-- A probe ceiling obtained by taking the minimum of the construction, response and cumulant
ceilings is positive (`probeChargeCeiling`). -/
theorem exists_probeChargeCeiling {eG eSharp b C σ : ℝ} (heG : 0 < eG)
    (heSharp : 0 < eSharp) (hb : 0 < b) (hC : 0 < C) (hσ : 0 < σ) :
    ∃ eβ > 0, eβ ≤ eG ∧ eβ ≤ eSharp ∧ eβ ≤ 1 ∧ C * eβ ^ σ ≤ b / 2 :=
  ⟨probeChargeCeiling eG eSharp b C σ, probeChargeCeiling_pos heG heSharp hb hC,
    probeChargeCeiling_le_physical .., probeChargeCeiling_le_sharp .., probeChargeCeiling_le_one ..,
    mul_rpow_le_half_of_le_probeChargeCeiling hb hC hσ
      (probeChargeCeiling_pos heG heSharp hb hC).le le_rfl⟩

end AbelianGauge
