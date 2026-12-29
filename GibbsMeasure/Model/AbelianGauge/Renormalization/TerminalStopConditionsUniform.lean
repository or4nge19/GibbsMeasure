/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStopScales
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalStopConditions
public import GibbsMeasure.Model.ChamberDirac.Penalty

/-!
# The stop conditions hold together, uniformly in the cutoff

QED3.tex 31a47c5 eq:term-stop-conditions (l.14830–14843) and the paragraph after it
(l.14844–14852): "the scale estimates give `M v_*^r ≤ ℓ_* < L M v_*^r` and `μ_*⁻¹ < L ℓ_*`.
Substitute the latter two bounds in the first four inequalities; use the lower bound in the last
exponential inequality. Thus the conditions are uniform in the cutoff." The choice is that of
prop:ordered-constants (l.20854–20870; the terminal inventory eq:constants-terminal-inventory
l.21151–21169 at every `v ≥ -log ē₁`, and the ceiling `ē₁` of l.21210–21225, with
`0 < e√h ≤ ē₁`, l.13379–13380). This file states the six inequalities at the stop LEVEL of the
flow, in the objects of the stop statements (the unit side `L (L^m K'_{k_*})`, the log-charge
`v̂_{K-k_*}`, the mass `L^{k_*} μ̂_K` and the operator's block coefficient `b_{k_*}`), with two
further conditions of the terminal statements at the same stop (`p₀ v_*^{p₀-1} ≥ 28`,
l.21210–21211, and `(c_fl + 2) e_*^ε ≤ (1 - L^{-ε/2})/16`, eq:rgfl-scale-smallness l.13364–13369):

* `exists_min_mem_terminalCeilingSet_of_one_le`: the terminal ceiling set has a positive element
  at every `C₀ ≥ 1` (the calibrated `C₀` is a case, shown by an example below);
* `scaleHypotheses_of_mem_terminalCeilingSet`: below a ceiling of the set, `L > 1`, `v_K ≥ 15`,
  the scale condition at every `v ≥ v_K` and `v_K² > 31 L + 16`;
* `stopConditions_stopLevel_of_mem_terminalCeilingSet`: the eight conditions at the stop of any
  side with `𝔫_0 ≤ 0`, at every cutoff `K > s_*`;
* `exists_chargeCeiling_stopConditions_reference_top`: ONE ceiling `ē > 0`, depending only on
  `ε`, `L`, `m`, `C₀`, `c_κ`, `C_Σ`, `γ_Σ`, below which (`e^{-v_K} = e√h ≤ ē`) the eight
  conditions hold at the stop of the reference torus `R^* = R_top/L` and at the stop of the top
  torus `R_top`, for every cutoff level `K ≥ 3` and every mass `m̄ > 0`, with the scale data of
  both tori.

Weaker than the print, first: the integers `r = 2`, `p₀ = 9`, `p = 19` and `b_- = 1 - L⁻¹` of
the carrier's ceiling set `terminalCeilingSet` (the print's choice in prop:ordered-constants,
l.20922–20923; the print keeps `r`, `p`, `p₀` as letters in the section of the flow, l.13356);
`c_fl` is `orderedFluctuationConstant` and `c_κ`, `C_Σ`, `γ_Σ` are letters fixed before the
ceiling.

## References

* QED3.tex 31a47c5: l.13356–13380, l.13424–13428, l.14814–14852, l.20854–20870,
  l.21151–21225.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

open AffineSignedPerm

/-- **The terminal ceiling set has a positive element at every `C₀ ≥ 1`** (QED3.tex 31a47c5
l.21210–21217: "these bounds give a finite threshold `V₁` … It contains
`min(ē₀, 1/3, exp(-V₁)) > 0`"), for `L ≥ 2`, `M ≥ 1`, `γ_Σ > 0`, `0 < ε ≤ 1/200`, `ē₀ > 0` and
every `c_κ`, `C_Σ`. The proof reads only `C₀ ≥ 1` of the terminal constant: the threshold of
`exists_terminalChargeThreshold`, the two superlinear tails (`superlinearTail_le`) and the twist
tail (`twistTail_le`). -/
theorem exists_min_mem_terminalCeilingSet_of_one_le {ε : ℝ} (hε : 0 < ε)
    (hεmax : ε ≤ orderedEpsilon) {L : ℕ} (hL : 2 ≤ L) {M : ℝ} (hM : 1 ≤ M) {C0 : ℝ}
    (hC0 : 1 ≤ C0) (cKappa CSigma : ℝ) {gammaSigma : ℝ} (hγS : 0 < gammaSigma) {eBar0 : ℝ}
    (he0 : 0 < eBar0) :
    ∃ V₁ > 0, min eBar0 (min (1 / 3) (Real.exp (-V₁))) ∈
      terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨V, hV, h⟩ := exists_terminalChargeThreshold (ε := ε) (L := (L : ℝ)) (M := M)
    (C0 := C0) (bMinus := 1 - (L : ℝ)⁻¹) (cKappa := cKappa) (CSigma := CSigma)
    (gammaSigma := gammaSigma) (NStar := 8 * (L : ℝ) ^ 3) hε hεmax hL1
  have hγM : 0 < gammaSigma * M := mul_pos hγS (by linarith)
  have hLM : 1 ≤ (L : ℝ) * M := one_le_mul_of_one_le_of_one_le hL1.le hM
  obtain ⟨V', hV'0, hVV, hBV, hAV⟩ : ∃ V' > 0, V ≤ V' ∧ 2 * (2 * 2 + 1) / (gammaSigma * M) ≤ V' ∧
      √(2 * (Real.posLog CSigma + 2 * Real.log ((L : ℝ) * M)) / (gammaSigma * M)) ≤ V' :=
    ⟨max V (max (2 * (2 * 2 + 1) / (gammaSigma * M))
        √(2 * (Real.posLog CSigma + 2 * Real.log ((L : ℝ) * M)) / (gammaSigma * M))),
      lt_max_of_lt_left hV, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hx0 : 0 < min eBar0 (min (1 / 3) (Real.exp (-V'))) :=
    lt_min he0 (lt_min (by norm_num) (Real.exp_pos _))
  refine ⟨V', hV'0, hx0, min_le_min le_rfl (min_le_left _ _), fun v hv ↦ ?_⟩
  have hvV' : V' ≤ v := by
    have hlog := Real.log_le_log hx0 ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.log_exp] at hlog
    linarith
  obtain ⟨h8, h31, h28, hC0v, -, t1, t2, t3, t4, t5, t6, -, t8, t9⟩ := h v (hVV.trans hvV')
  obtain ⟨s1, s2⟩ := superlinearTail_le (C := C0) (by linarith : (0 : ℝ) < C0).ne' (by linarith)
    hC0v
  have e1 : Real.exp (-(v ^ 9 / 2)) ≤ Real.exp (-(2 * v)) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-(v ^ 38 / (2 * C0 ^ 2))) ≤ Real.exp (-(2 * v)) :=
    Real.exp_le_exp.2 (by linarith)
  have h6 : v ^ (6 : ℝ) = v ^ 6 := by exact_mod_cast Real.rpow_natCast v 6
  have hℓ : 0 ≤ (L : ℝ) * M * v ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM0) (sq_nonneg v)
  have T6 : 12 * ((L : ℝ) * M * v ^ 2) ^ 3 * (Real.exp (-(v ^ 9 / 2)) +
      Real.exp (-(v ^ 38 / (2 * C0 ^ 2)))) ≤ Real.exp (-v) := by
    calc 12 * ((L : ℝ) * M * v ^ 2) ^ 3 * (Real.exp (-(v ^ 9 / 2)) +
          Real.exp (-(v ^ 38 / (2 * C0 ^ 2))))
        ≤ 12 * ((L : ℝ) * M * v ^ 2) ^ 3 * (Real.exp (-(2 * v)) + Real.exp (-(2 * v))) :=
          mul_le_mul_of_nonneg_left (add_le_add e1 e2)
            (mul_nonneg (by norm_num) (pow_nonneg hℓ 3))
      _ = (24 * ((L : ℝ) * M) ^ 3 * v ^ 6 * Real.exp (-v)) * Real.exp (-v) := by
          rw [show -(2 * v) = -v + -v by ring, Real.exp_add]
          ring
      _ ≤ 1 * Real.exp (-v) := mul_le_mul_of_nonneg_right (h6 ▸ t6) (Real.exp_pos _).le
      _ = Real.exp (-v) := one_mul _
  obtain ⟨g2, p2, p3, p5, p8, p9⟩ := terminalInventory_printed hL1 h8 t2 t3 t5 t8 t9
  exact ⟨h8, g2, h31, h28, t1, p2, p3, t4, p5, T6,
    twistTail_le hγM hLM (by linarith) (hBV.trans hvV') (hAV.trans hvV'), p8, p9⟩

/-- The calibrated statement `exists_min_mem_terminalCeilingSet` is the case
`C₀ = terminalCalibConst C_P^ph γ_P C^F γ^F` at `C^F = fermionCalibConst L a' κ' M`. -/
example {ε : ℝ} (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon) {L : ℕ} (hL : 2 ≤ L) {M : ℝ}
    (hM : 1 ≤ M) (a' κ' CPph γP : ℝ) {γF : ℝ} (hγF : 0 < γF) (cKappa CSigma : ℝ)
    {gammaSigma : ℝ} (hγS : 0 < gammaSigma) {eBar0 : ℝ} (he0 : 0 < eBar0) :
    ∃ V₁ > 0, min eBar0 (min (1 / 3) (Real.exp (-V₁))) ∈ terminalCeilingSet eBar0 ε L M
      (terminalCalibConst CPph γP (fermionCalibConst L a' κ' M) γF) cKappa CSigma gammaSigma :=
  exists_min_mem_terminalCeilingSet_of_one_le hε hεmax hL hM
    (one_le_terminalCalibConst CPph γP
      (zero_le_four.trans (four_le_fermionCalibConst L a' κ' M)) hγF) cKappa CSigma hγS he0

/-- **The scale hypotheses of the flow below a ceiling of the terminal set** (QED3.tex 31a47c5
eq:rgfl-scale-smallness l.13364–13369, the geometric conditions of l.21210–21211, at `r = 2`): if
`e^{-v_K} ≤ e'` for a ceiling `e'` of the set, then `L > 1`, `v_K ≥ 15`, the scale condition
`(1 + 3 log L/(2v))² < L` at every `v ≥ v_K`, and `v_K² > 31 L + 16`. -/
theorem scaleHypotheses_of_mem_terminalCeilingSet {eBar0 ε : ℝ} {L : ℕ}
    {M C0 cKappa CSigma gammaSigma e' vK : ℝ}
    (he' : e' ∈ terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma)
    (hvK : Real.exp (-vK) ≤ e') :
    1 < L ∧ 15 ≤ vK ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L) ∧
      (31 * L + 16 : ℝ) < vK ^ 2 := by
  obtain ⟨hL, h8, hlog, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have h31 : 31 * (L : ℝ) + 17 ≤ vK := (he'.2.2 vK hlog).2.2.1
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hsq : vK ≤ vK ^ 2 := le_self_pow₀ (by linarith only [h8]) two_ne_zero
  exact ⟨hL, by linarith only [h31, hL0], hscale, by linarith only [h31, hsq]⟩

/-- **eq:term-stop-conditions at the stop level of the flow, at every cutoff** (QED3.tex 31a47c5
l.14830–14843, by the substitution of l.14844–14852): on a side `R = h L^T` with `𝔫_0 ≤ 0`, at a
ceiling `e'` of the terminal set with `e^{-v_K} ≤ e'`, for every cutoff level `K > s_*`, every
`m̄ > 0` and the stop `j + 1 = k_* = stopLevel L m 2 T K v_K`: with the unit side
`ℓ_* = L (L^m K'_{k_*})`, the log-charge `v_* = v̂_{K-k_*}`, the charge `e_* = e^{-v_*}`, the mass
`μ_* = L^{k_*} μ̂_K` and the block coefficient `b_{k_*}`, `p_* = v_*^{19}` and `p_{0,*} = v_*^9`:
`8 C₀² ℓ_*⁶ (b_{k_*}⁻¹ + μ_*⁻¹) ≤ e_*^{-ε/2}`, `4 (2 C₀ + c_κ + 5 c_fl + 6) ℓ_*³ ≤ e_*^{-ε}`,
`e_*^{1/4-9ε} ≤ 1/8`, `4 C₀ ℓ_*² p_* < e_*^{-ε}`,
`12 ℓ_*³ (e^{-p_{0,*}/2} + e^{-p_*²/(2C₀²)}) ≤ e_*` and `C_Σ ℓ_*² e^{-γ_Σ ℓ_*} ≤ e_*`, in the
token form of the per-stop hypotheses of the terminal comparison; then `9 v_*^8 ≥ 28` and
`(c_fl + 2) e_*^ε ≤ (1 - L^{-ε/2})/16`. Proof: the stop scales at the stop level
(`stopLevel_scales`) turn the statement at the stop level into the one at the stop depth
(`stopConditions_of_mem_terminalCeilingSet`), and `b_{k_*} ≥ 1 - L⁻¹` (`sub_le_blockPenaltyCoeff`)
gives the first condition at the operator's coefficient. -/
theorem stopConditions_stopLevel_of_mem_terminalCeilingSet {eBar0 ε : ℝ} {L m T K : ℕ}
    {C0 cKappa CSigma gammaSigma e' vK mbar : ℝ}
    (he' : e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) C0 cKappa CSigma gammaSigma)
    (hvK : Real.exp (-vK) ≤ e') (hT : depthSizeIndex L m 2 T vK 0 ≤ 0)
    (hK : stopDepth L m 2 T vK < K) (hm : 0 < mbar) (hC0 : 0 ≤ C0) (hcK : 0 ≤ cKappa)
    (hCS : 0 ≤ CSigma) (hgS : 0 ≤ gammaSigma) {j : ℕ} (hj : j + 1 = stopLevel L m 2 T K vK) :
    8 * C0 ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 6 *
        ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ +
          ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) ∧
    4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
        ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) ∧
    Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
    4 * C0 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 *
        depthLogCharge L vK (K - (j + 1)) ^ 19 <
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) ∧
    12 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
        (Real.exp (-depthLogCharge L vK (K - (j + 1)) ^ 9 / 2) +
          Real.exp (-(depthLogCharge L vK (K - (j + 1)) ^ 19) ^ 2 / (2 * C0 ^ 2))) ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ∧
    CSigma * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 *
        Real.exp (-(gammaSigma *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ∧
    28 ≤ ((9 : ℕ) : ℝ) * depthLogCharge L vK (K - (j + 1)) ^ (9 - 1) ∧
    (orderedFluctuationConstant + 2) *
        Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ^ ε ≤
      (1 - (L : ℝ) ^ (-ε / 2)) / 16 := by
  obtain ⟨hL, h15, hscale, h31⟩ := scaleHypotheses_of_mem_terminalCeilingSet he' hvK
  have hvK1 : 1 ≤ vK := by linarith only [h15]
  have hvK0 : 0 < vK := by linarith only [h15]
  have A := stopLevel_scales hL hvK1 hscale h31 hT hK hm
  have hk1 := (stopLevel_eq hL hvK0 hscale hT hK).2
  obtain ⟨c1, c2, c3, c4, c5, c6, -, c28, -⟩ := stopConditions_of_mem_terminalCeilingSet he' hvK
    hT hm hC0 hcK hCS hgS rfl rfl rfl rfl rfl rfl
  have hlogK := (scale_of_mem_terminalCeilingSet he' hvK).2.2.1
  have hvs : vK ≤ depthLogCharge L vK (stopDepth L m 2 T vK) := le_depthLogCharge hL.le _
  have t1 := (he'.2.2 _ (hlogK.trans hvs)).2.2.2.2.1
  rw [hj, A.1, A.2.1, A.2.2.1]
  refine ⟨?_, c2, c3, c4, c5, c6, c28, ?_⟩
  · have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    have hbm : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
    have hb : (blockPenaltyCoeff (L : ℝ) (stopLevel L m 2 T K vK))⁻¹ ≤ (1 - (L : ℝ)⁻¹)⁻¹ :=
      inv_anti₀ hbm (sub_le_blockPenaltyCoeff hL1 hk1)
    refine le_trans ?_ c1
    exact mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) (by positivity)
  · have he : Real.exp (-depthLogCharge L vK (stopDepth L m 2 T vK)) ^ ε =
        Real.exp (-ε * depthLogCharge L vK (stopDepth L m 2 T vK)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [he]
    exact t1.trans_eq (by ring)

/-- **The stop conditions hold together on both tori, uniformly in the cutoff** (QED3.tex 31a47c5
l.14844–14852: "the scale estimates give `M v_*^r ≤ ℓ_* < L M v_*^r` and `μ_*⁻¹ < L ℓ_*` …
Thus the conditions are uniform in the cutoff"; prop:ordered-constants l.20854–20870: "The
terminal conditions eq:term-stop-conditions hold on the top and reference tori"): for
`0 < ε ≤ 1/200`, `L ≥ 2`, every block exponent `m` (`M = L^m`), `C₀ ≥ 1`, `c_κ ≥ 0`, `C_Σ ≥ 0`
and `γ_Σ > 0` there is ONE ceiling `ē ∈ (0, 1/3]` of the terminal set such that for every
reference side `T + 1 = m + i_0` (`R^* = R_top/L`; the top side is `T + 1`, `R_top = h M r_K`),
every charge with `e√h = e^{-v_K} ≤ ē`, every cutoff level `K ≥ 3` (l.13456–13462) and every
mass `m̄ > 0`: the scale hypotheses of `v_K` (`v_K ≥ 15`, the scale condition,
`v_K² > 31 L + 16`); on the reference torus its scale data (`𝔫_0 ≤ 0`, `s_* < K`) and the eight
conditions of `stopConditions_stopLevel_of_mem_terminalCeilingSet` at its stop
`j₁ + 1 = k_*(R^*)`; on the top torus the same at `j₂ + 1 = k_*(R_top)`. The ceiling depends only
on `ε`, `L`, `m`, `C₀`, `c_κ`, `C_Σ`, `γ_Σ`: not on the cutoff, the side, the mass or the
charge. -/
theorem exists_chargeCeiling_stopConditions_reference_top {ε : ℝ} (hε : 0 < ε)
    (hεmax : ε ≤ orderedEpsilon) {L : ℕ} (hL : 2 ≤ L) (m : ℕ)
    {C0 cKappa CSigma gammaSigma : ℝ} (hC0 : 1 ≤ C0) (hcK : 0 ≤ cKappa) (hCS : 0 ≤ CSigma)
    (hgS : 0 < gammaSigma) :
    ∃ ebar : ℝ, 0 < ebar ∧ ebar ≤ 1 / 3 ∧
      ebar ∈ terminalCeilingSet (1 / 3) ε L ((L : ℝ) ^ m) C0 cKappa CSigma gammaSigma ∧
      ∀ (T K : ℕ) (vK mbar : ℝ), Real.exp (-vK) ≤ ebar → T + 1 = m + depthSizeExp L 2 vK 0 →
        3 ≤ K → 0 < mbar → ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 T K vK →
        ∀ j₂ : ℕ, j₂ + 1 = stopLevel L m 2 (T + 1) K vK →
        (15 ≤ vK ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L) ∧
          (31 * L + 16 : ℝ) < vK ^ 2) ∧
        (depthSizeIndex L m 2 T vK 0 ≤ 0 ∧ stopDepth L m 2 T vK < K) ∧
        (8 * C0 ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K (j₁ + 1)) : ℕ) : ℝ) ^ 6 *
              ((blockPenaltyCoeff (L : ℝ) (j₁ + 1))⁻¹ +
                ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)⁻¹) ≤
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε / 2) ∧
          4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
              ((L * (L ^ m * chamberFlowSide L m T K (j₁ + 1)) : ℕ) : ℝ) ^ 3 ≤
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε) ∧
          Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
          4 * C0 * ((L * (L ^ m * chamberFlowSide L m T K (j₁ + 1)) : ℕ) : ℝ) ^ 2 *
              depthLogCharge L vK (K - (j₁ + 1)) ^ 19 <
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε) ∧
          12 * ((L * (L ^ m * chamberFlowSide L m T K (j₁ + 1)) : ℕ) : ℝ) ^ 3 *
              (Real.exp (-depthLogCharge L vK (K - (j₁ + 1)) ^ 9 / 2) +
                Real.exp (-(depthLogCharge L vK (K - (j₁ + 1)) ^ 19) ^ 2 / (2 * C0 ^ 2))) ≤
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ∧
          CSigma * ((L * (L ^ m * chamberFlowSide L m T K (j₁ + 1)) : ℕ) : ℝ) ^ 2 *
              Real.exp (-(gammaSigma *
                ((L * (L ^ m * chamberFlowSide L m T K (j₁ + 1)) : ℕ) : ℝ))) ≤
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ∧
          28 ≤ ((9 : ℕ) : ℝ) * depthLogCharge L vK (K - (j₁ + 1)) ^ (9 - 1) ∧
          (orderedFluctuationConstant + 2) *
              Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ^ ε ≤
            (1 - (L : ℝ) ^ (-ε / 2)) / 16) ∧
        (depthSizeIndex L m 2 (T + 1) vK 0 ≤ 0 ∧ stopDepth L m 2 (T + 1) vK < K) ∧
        (8 * C0 ^ 2 * ((L * (L ^ m * chamberFlowSide L m (T + 1) K (j₂ + 1)) : ℕ) : ℝ) ^ 6 *
              ((blockPenaltyCoeff (L : ℝ) (j₂ + 1))⁻¹ +
                ((L : ℝ) ^ (j₂ + 1) * depthMass L mbar K)⁻¹) ≤
            Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε / 2) ∧
          4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
              ((L * (L ^ m * chamberFlowSide L m (T + 1) K (j₂ + 1)) : ℕ) : ℝ) ^ 3 ≤
            Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε) ∧
          Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
          4 * C0 * ((L * (L ^ m * chamberFlowSide L m (T + 1) K (j₂ + 1)) : ℕ) : ℝ) ^ 2 *
              depthLogCharge L vK (K - (j₂ + 1)) ^ 19 <
            Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε) ∧
          12 * ((L * (L ^ m * chamberFlowSide L m (T + 1) K (j₂ + 1)) : ℕ) : ℝ) ^ 3 *
              (Real.exp (-depthLogCharge L vK (K - (j₂ + 1)) ^ 9 / 2) +
                Real.exp (-(depthLogCharge L vK (K - (j₂ + 1)) ^ 19) ^ 2 / (2 * C0 ^ 2))) ≤
            Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ∧
          CSigma * ((L * (L ^ m * chamberFlowSide L m (T + 1) K (j₂ + 1)) : ℕ) : ℝ) ^ 2 *
              Real.exp (-(gammaSigma *
                ((L * (L ^ m * chamberFlowSide L m (T + 1) K (j₂ + 1)) : ℕ) : ℝ))) ≤
            Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ∧
          28 ≤ ((9 : ℕ) : ℝ) * depthLogCharge L vK (K - (j₂ + 1)) ^ (9 - 1) ∧
          (orderedFluctuationConstant + 2) *
              Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 (T + 1) K vK)) ^ ε ≤
            (1 - (L : ℝ) ^ (-ε / 2)) / 16) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨V₁, -, hmem⟩ := exists_min_mem_terminalCeilingSet_of_one_le hε hεmax hL
    (one_le_pow₀ hL1 : (1 : ℝ) ≤ (L : ℝ) ^ m) hC0 cKappa CSigma hgS
    (by norm_num : (0 : ℝ) < 1 / 3)
  refine ⟨_, hmem.1, hmem.2.1.trans (min_le_right _ _), hmem,
    fun T K vK mbar hvK hT hK hm j₁ hj₁ j₂ hj₂ ↦ ?_⟩
  have S := scaleHypotheses_of_mem_terminalCeilingSet hmem hvK
  have hvK1 : 1 ≤ vK := by linarith only [S.2.1]
  have R₁ := stopLevel_scales_of_three_le (T := T) S.1 hvK1 S.2.2.1 S.2.2.2 (Or.inr hT) hK hm
  have R₂ := stopLevel_scales_of_three_le (T := T + 1) S.1 hvK1 S.2.2.1 S.2.2.2 (Or.inl hT) hK
    hm
  exact ⟨S.2, ⟨R₁.1, R₁.2.1⟩,
    stopConditions_stopLevel_of_mem_terminalCeilingSet hmem hvK R₁.1 R₁.2.1 hm
      (zero_le_one.trans hC0) hcK hCS hgS.le hj₁, ⟨R₂.1, R₂.2.1⟩,
    stopConditions_stopLevel_of_mem_terminalCeilingSet hmem hvK R₂.1 R₂.2.1 hm
      (zero_le_one.trans hC0) hcK hCS hgS.le hj₂⟩

end AbelianGauge
