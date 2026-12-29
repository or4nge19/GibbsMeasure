/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedRate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData

/-!
# The trajectory bounds at the stop at the tuned masses, and a witness of the stop bound

lem:terminal-common-perturbation (QED3.tex 31a47c5 l.14899–14902) takes, at the stop, the
activity bound `‖𝓔‖ ≤ e^{1/4-7ε}` and the mass bound `|m| ≤ e^{3/4-8ε}` of the controlled
trajectory (l.13547–13550, by prop:rgfl-continuation l.13602–13634). The stop form along every
mass sequence in the window is
`exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate` (ChamberFlowPairStop), with
the mass bound up to the stop as a hypothesis. This file states it at
the tuned masses of thm:rgfl-terminal-zero-pair, where the mass hypothesis is a theorem, and gives
a witness that the data of the stop bound exist below every charge ceiling:

* `exists_chargeCeiling_activityNorm_chamberFlowPairActivity_tunedFlowMass_le_of_rate`: THEOREM.
  At the tuned masses `m_j` the terminal mass vanishes, `m_{k_*} = 0` (l.13649–13650), and at every
  level `1 ≤ j + 1 ≤ k_*` the pair activity of the trajectory along `m_j` and the mass satisfy the
  two bounds in the terminal form.
* `exists_scales_exp_neg_depthLogCharge_stopLevel_le`: data with the hypotheses of
  prop:rgfl-scales, `m̄ > 0`, the stop charge below any given ceiling and `k_* ≥ 1`.
* `exists_data_activityNorm_chamberFlowPairActivity_le_of_rate`: WITNESS of the stop bound.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGFL the controlled trajectory (l.13547–13550), prop:rgfl-scales
  (l.13403–13431), prop:rgfl-continuation (l.13602–13634), thm:rgfl-terminal-zero-pair
  (l.13647–13733); §TERM lem:terminal-common-perturbation (l.14899–14902).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

section EveryRate

/-- WEAKER than the print, said first: the existential frame (for each rate `κ_d` and each `ε` an
existential threshold on the exponent `m` of the cube side `L^m` and, for each `p₀`, an existential
charge ceiling `ē` asked of `e_{k_*}`: that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies
it is not shown); the printed charge hypothesis at the stop `hcharge` (l.13369–13370), the
hypotheses of prop:rgfl-scales (l.13403–13431) with `v_K ≥ 15`, `c ≥ 61 c_X K_pol`, `p₀ ≥ 1`,
`m̄ > 0` (l.13335) and the numerical hypotheses of the window estimates (odd `L ≥ 4^8`,
`2400 ≤ L^{1/8-3/400}`, `c_fl L^{-3/8+6/200} ≤ 1/16`, l.13377) are hypotheses; the domain clause
of the terminal step (the photon field at the zero external connection lies in the domain,
l.14903) is NOT given: with the domain of this statement it says that the photon field lies in the
connection domain of the level. The rate is NOT a weakening: every rate of the window.

ORDER OF THE BINDERS: the fixed parameters; the rate `κ_d` (exactly the window), then `ε`, then
the threshold on `m` (eventually), then `p₀`, then the ceiling `ē`, then the data
`r, T, K, v_K, m̄, c, e` and their hypotheses; the tuned masses `m_j` (`tunedFlowMass` at the stop
`t = k_*`); then the level `j + 1 ≤ k_*`.

**The activity and mass bounds of the trajectory at the stop at the TUNED masses, in the terminal
form, at EVERY decay rate** (QED3.tex 31a47c5 l.13547–13550 and l.14899–14902, with
thm:rgfl-terminal-zero-pair l.13647–13664): at the tuned masses `m_j` the terminal mass is
`m_{k_*} = 0` (l.13650), and for every level `1 ≤ j + 1 ≤ k_*` (the stop at `j + 1 = k_*`), with
`e = e_{j+1}`, the leg weights `h = (e^{-1/4}, e^{-1/4+ε})`, the size `d` of the polymers of
`L K'_{j+1}` cubes and the connection domain `dom = R̃_{j+1} × 𝔛_{j+1}` of the level:
`‖𝓔_{j+1}‖_{h, κ_d, d, dom} ≤ e^{1/4-7ε}` for the pair activity `𝓔_{j+1}` of the trajectory along
`m_j`, extended by zero off `dom`, and `‖m_{j+1}‖ ≤ e^{3/4-8ε}` as a complex number. These are the
premises `hE` and `hm` of the terminal remainder step at the stop (`k = k_*`, `m = m_{k_*}`). Proof:
lane C9-B's `exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate` discharges the level-zero
premise of `exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate`, whose
conclusion gives `m_{k_*} = 0` and `|m_i| ≤ w_i^m / 8` for `i ≤ k_*`; then
`exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate` along `m_j`; the three
filters in `m` are intersected and the smallest of the three ceilings is taken.

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_chargeCeiling_activityNorm_chamberFlowPairActivity_tunedFlowMass_le_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ) (e : ℕ → ℝ),
      e = (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) →
      (c + 2) * e (stopLevel L m r T K vK) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      e (stopLevel L m r T K vK) ≤ ē →
    let t := stopLevel L m r T K vK
    let mj := tunedFlowMass t L (fun j ↦ e j ^ (3 / 4 - 8 * ε)) (fun j ↦ e j ^ (1 / 4 - 7 * ε))
      (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)
    mj t = 0 ∧
    ∀ j, j + 1 ≤ t →
        activityNorm (fun g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1) κd
          (size (L * chamberFlowSide L m T K (j + 1)))
          (connectionDomain (ι := Fin 3) (L ^ (j + 1))
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 mj (j + 1)).1.1) ≤
          ENNReal.ofReal (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε)) ∧
        ‖((mj (j + 1) : ℝ) : ℂ)‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate hρ hρ1 L hL hL8 hα0 hα1
      bE hbE κd hκd1 hκd2 ε hε hεbar,
    exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero_of_rate hρ hρ1 L hL hL8 hL2400
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate hρ hρ1 L hL hL8 hL2400
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HZ HT HS
  intro p0
  obtain ⟨ē₀, hē₀, H₀⟩ := HZ p0
  obtain ⟨ē₁, hē₁, H₁⟩ := HT p0
  obtain ⟨ē₂, hē₂, H₂⟩ := HS p0
  refine ⟨min (min ē₀ ē₁) ē₂, lt_min (lt_min hē₀ hē₁) hē₂,
    fun r T K vK mbar c e he hcharge hvK hr hscale h31 hT hK hc hp0 hmbar hstop ↦ ?_⟩
  subst he
  have hvK1 : 1 ≤ vK := le_trans (by norm_num) hvK
  have hspec := H₁ r T K vK mbar c _
    (H₀ r T K vK mbar hvK1 hr hscale h31 hT hK hmbar
      (hstop.trans ((min_le_left _ _).trans (min_le_left _ _))))
    rfl hcharge hvK hr hscale h31 hT hK hc hp0 hmbar
    (hstop.trans ((min_le_left _ _).trans (min_le_right _ _)))
  dsimp only at hspec ⊢
  refine ⟨hspec.2.1, fun j hj ↦ H₂ r T K vK mbar hvK1 hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _)) _ (fun i hi ↦ ?_) j hj⟩
  have hw : 0 ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) :=
    Real.rpow_nonneg (Real.exp_pos _).le _
  have h8 := (hspec.2.2.2.2.2 i hi).1
  linarith

/-- **The hypotheses of prop:rgfl-scales hold below every charge ceiling** (QED3.tex 31a47c5
prop:rgfl-scales l.13403–13431, the data of eq:rgfl-scale-ranges l.13410–13422): for every odd
`L ≥ 13`, every exponent `m` of the cube side and every ceiling `ē > 0`, the data `r = 2`,
`v_K = 31 L + 17 + |log ē|`, the top side `T = m + i_0` (`𝔫_0 = 0`), the cutoff `K = s_* + 1` and
`m̄ = 1` satisfy `v_K ≥ 1`, `r ≥ 2`, the scale condition `(1 + 3 log L/(2v))^r < L` for `v ≥ v_K`,
`v_K^r > 31 L + 16`, `𝔫_0 ≤ 0`, `K > s_*`, `m̄ > 0`, `e_{k_*} = exp(-v̂_{K-k_*}) ≤ ē` and
`k_* ≥ 1`. A WITNESS of the data frame of the flow statements: their hypotheses are jointly
satisfiable at every ceiling, with at least one level below the stop. It does NOT show that the
print's data are of this form: the choice of `v_K`, `r`, `T`, `K` and `m̄` here is not the
print's. -/
theorem exists_scales_exp_neg_depthLogCharge_stopLevel_le {L : ℕ} (hL : 13 ≤ L) (hLo : Odd L)
    (m : ℕ) {ē : ℝ} (hē : 0 < ē) :
    ∃ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK ∧ 2 ≤ r ∧
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) ∧ (31 * L + 16 : ℝ) < vK ^ r ∧
      depthSizeIndex L m r T vK 0 ≤ 0 ∧ stopDepth L m r T vK < K ∧ 0 < mbar ∧
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē ∧
      1 ≤ stopLevel L m r T K vK := by
  have hL0 : (13 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have ha := abs_nonneg (Real.log ē)
  have hvK : (1 : ℝ) ≤ 31 * L + 17 + |Real.log ē| := by linarith
  have hscale : ∀ v ≥ (31 * L + 17 + |Real.log ē| : ℝ),
      (1 + 3 * Real.log L / (2 * v)) ^ 2 < L := by
    intro v hv
    have hv0 : 0 < v := by linarith
    have hx : 3 * Real.log L / (2 * v) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hx0 : 0 ≤ 3 * Real.log L / (2 * v) := by positivity
    nlinarith [mul_le_mul hx hx hx0 zero_le_one]
  have h31 : (31 * L + 16 : ℝ) < (31 * L + 17 + |Real.log ē|) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hvK (by linarith : (0 : ℝ) ≤ 31 * L + 17 + |Real.log ē|)]
  have hT : depthSizeIndex L m 2 (m + depthSizeExp L 2 (31 * L + 17 + |Real.log ē|) 0)
      (31 * L + 17 + |Real.log ē|) 0 ≤ 0 := by
    simp only [depthSizeIndex]
    omega
  have hK := Nat.lt_add_one (stopDepth L m 2 (m + depthSizeExp L 2 (31 * L + 17 + |Real.log ē|) 0)
    (31 * L + 17 + |Real.log ē|))
  have hdat := chamberFlowSide_data_of_stopDepth_lt hL hLo (by linarith) hscale h31 hT hK
  refine ⟨2, _, _, _, 1, hvK, le_rfl, hscale, h31, hT, hK, one_pos, ?_, hdat.1⟩
  refine (Real.exp_le_exp.2 (neg_le_neg (le_depthLogCharge (by omega) _))).trans ?_
  exact (Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log ē)])).trans_eq (Real.exp_log hē)

/-- **WITNESS of the activity bound of the trajectory at the stop**
(`exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate`, QED3.tex 31a47c5
l.13547–13550, l.14899–14902): for every rate `κ_d` of the window, every `0 < ε ≤ 1/200` with
`1 - ε < α`, every large `m` and every `p₀`, there are data `r, T, K, v_K, m̄` with the hypotheses
of prop:rgfl-scales and `m̄ > 0`, chosen below the charge ceiling of that statement
(`exists_scales_exp_neg_depthLogCharge_stopLevel_le`), with at least one level below the stop
(`k_* ≥ 1`), at which the bound applies along the zero mass sequence `μ ≡ 0` (whose mass
hypothesis `|μ_i| ≤ w_i^m` holds at every level): `‖𝓔_{j+1}‖_{h, κ_d, d, dom} ≤ e_{j+1}^{1/4-7ε}`
for every `1 ≤ j + 1 ≤ k_*`. It shows that the hypotheses of the applied bound are jointly
satisfiable and that its conclusion is about a non-empty range of levels. It does NOT show: a
non-zero activity `𝓔_{j+1}`, a non-zero mass, the bound at the tuned masses (that is
`exists_chargeCeiling_activityNorm_chamberFlowPairActivity_tunedFlowMass_le_of_rate`), the print's
choice of the data or of the ceiling (`e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415).

HYPOTHESES ON `L`, named: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)`, beside the print's odd
`L ≥ 13` (l.13358) with `c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): they
follow from the print's condition `c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377)
(`four_pow_le_and_le_rpow_of_flowParameter`). `1 - ε < α` at the levels `≥ 1`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print. -/
theorem exists_data_activityNorm_chamberFlowPairActivity_le_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK ∧ 2 ≤ r ∧
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) ∧ (31 * L + 16 : ℝ) < vK ^ r ∧
      depthSizeIndex L m r T vK 0 ≤ 0 ∧ stopDepth L m r T vK < K ∧ 0 < mbar ∧
      1 ≤ stopLevel L m r T K vK ∧
      ∀ j, j + 1 ≤ stopLevel L m r T K vK →
        activityNorm (fun g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1) κd
          (size (L * chamberFlowSide L m T K (j + 1)))
          (connectionDomain (ι := Fin 3) (L ^ (j + 1))
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun _ ↦ (0 : ℝ)) (j + 1)).1.1) ≤
          ENNReal.ofReal (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε)) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate hρ hρ1 L hL
      hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  refine (H p0).elim fun ē hē ↦ ?_
  exact (exists_scales_exp_neg_depthLogCharge_stopLevel_le (le_trans (by norm_num) hL8) hL m
    hē.1).imp fun r ↦ Exists.imp fun T ↦ Exists.imp fun K ↦ Exists.imp fun vK ↦
      Exists.imp fun mbar h ↦
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2, fun j hj ↦ (hē.2 r T K vK mbar h.1 h.2.1 h.2.2.1 h.2.2.2.1
            h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 (fun _ ↦ 0)
            (fun i _ ↦ by simp only [abs_zero]; positivity) j hj).1⟩

end EveryRate

end AbelianGauge
