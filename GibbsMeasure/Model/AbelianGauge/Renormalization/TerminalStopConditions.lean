/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.OrderedChoice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges

/-!
# The stop conditions at each stop from the terminal inventory

QED3.tex 31a47c5 eq:term-stop-conditions (l.14831–14843) are six inequalities at the stop of the
flow: `8C₀²ℓ_*⁶(b_-⁻¹ + μ_*⁻¹) ≤ e_*^{-ε/2}`, `4(2C₀ + c_κ + 5c_fl + 6)ℓ_*³ ≤ e_*^{-ε}`,
`e_*^{1/4-9ε} ≤ 1/8`, `4C₀ℓ_*²p_* < e_*^{-ε}`,
`12ℓ_*³(e^{-p_{0,*}/2} + e^{-p_*²/(2C₀²)}) ≤ e_*` and `C_Σℓ_*²e^{-γ_Σℓ_*} ≤ e_*`. The print derives
them (l.14844–14850) from the choice of prop:ordered-constants: the terminal inventory
eq:constants-terminal-inventory (l.21153–21169) holds at `ℓ(v) = LMv^r` for every `v ≥ -log ē₁`,
and the stop scales eq:rgfl-terminal-scales (l.13424–13428) give `Mv_*^r ≤ ℓ_* < LMv_*^r` and
`μ_*⁻¹ < Lℓ_*`; the upper bounds are substituted in the first four inequalities and the lower
bound in the last exponential. This file states that substitution at the carrier objects, at each
stop separately: the letters of a stop are read off its depth `s_*` (l.13433–13453:
`v_* = v_K + (s_*/2) log L`, `p_* = v_*^p`, `p_{0,*} = v_*^{p₀}`, l.13352–13354).

* `stopConditions_of_scale_bounds`: the substitution itself, for real letters;
* `scale_of_mem_terminalCeilingSet`: `L > 1`, `v_K ≥ 8` and the scale condition from the set;
* `stopConditions_of_mem_terminalCeilingSet`: the six inequalities at one stop;
* `stopDepth_top_lt_reference`: the two stop depths never agree, `s_*(R_top) < s_*(R_top/L)`;
* `stopConditions_perStop_of_mem_terminalCeilingSet`: the six at each of the two stops, the
  letters of the two stops distinct, and the tower relation of the two fine tori;
* `exists_stopConditions_perStop_witness`: its hypotheses at one datum, and its conclusions.

## References

* QED3.tex 31a47c5: l.13352–13380, l.13424–13453, l.14814–14850, l.21151–21169.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The substitution of l.14844–14850, for real letters** (QED3.tex 31a47c5
eq:term-stop-conditions l.14831–14843 from eq:constants-terminal-inventory l.21153–21169, entries
2–7, at `r = 2`, `p₀ = 9`, `p = 19`): if the inventory holds at `v ≥ 0` with `ℓ(v) = LMv²` and the
side satisfies `Mv² ≤ ℓ < LMv²` and `μ⁻¹ < Lℓ` (eq:rgfl-terminal-scales l.13424–13428), then the
six stop conditions hold at `ℓ`, `μ` and the charge `e = e^{-v}`, with `p_* = v^{19}`,
`p_{0,*} = v^9`. The upper bound on `ℓ` enters the first five, the lower bound the exponential of
the sixth (the print names the first four, l.14850). -/
theorem stopConditions_of_scale_bounds {ε C0 cKappa cfl CSigma gammaSigma Lr M v ℓ μ binv : ℝ}
    (hv0 : 0 ≤ v) (hℓ0 : 0 ≤ ℓ) (hlo : M * v ^ 2 ≤ ℓ) (hhi : ℓ < Lr * M * v ^ 2)
    (hμ : μ⁻¹ < Lr * ℓ) (hμ0 : 0 < μ) (hb : 0 ≤ binv) (hLr : 0 ≤ Lr) (hC0 : 0 ≤ C0)
    (hcK : 0 ≤ cKappa) (hcfl : 0 ≤ cfl) (hCS : 0 ≤ CSigma) (hgS : 0 ≤ gammaSigma)
    (t2 : 8 * C0 ^ 2 * (Lr * M * v ^ 2) ^ 6 * (binv + Lr * (Lr * M * v ^ 2)) ≤
      Real.exp (ε * v / 2))
    (t3 : 4 * (2 * C0 + cKappa + 5 * cfl + 6) * (Lr * M * v ^ 2) ^ 3 ≤ Real.exp (ε * v))
    (t4 : Real.exp (-(1 / 4 - 9 * ε) * v) ≤ 1 / 8)
    (t5 : 4 * C0 * (Lr * M * v ^ 2) ^ 2 * v ^ 19 < Real.exp (ε * v))
    (t6 : 12 * (Lr * M * v ^ 2) ^ 3 *
      (Real.exp (-(v ^ 9 / 2)) + Real.exp (-(v ^ 38 / (2 * C0 ^ 2)))) ≤ Real.exp (-v))
    (t7 : CSigma * (Lr * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2)) ≤
      Real.exp (-v)) :
    8 * C0 ^ 2 * ℓ ^ 6 * (binv + μ⁻¹) ≤ Real.exp (-v) ^ (-ε / 2) ∧
      4 * (2 * C0 + cKappa + 5 * cfl + 6) * ℓ ^ 3 ≤ Real.exp (-v) ^ (-ε) ∧
      Real.exp (-v) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
      4 * C0 * ℓ ^ 2 * v ^ 19 < Real.exp (-v) ^ (-ε) ∧
      12 * ℓ ^ 3 * (Real.exp (-v ^ 9 / 2) + Real.exp (-(v ^ 19) ^ 2 / (2 * C0 ^ 2))) ≤
        Real.exp (-v) ∧
      CSigma * ℓ ^ 2 * Real.exp (-(gammaSigma * ℓ)) ≤ Real.exp (-v) := by
  have hpow : ∀ a : ℝ, Real.exp (-v) ^ a = Real.exp (-(a * v)) := fun a ↦ by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hℓLv : ℓ ≤ Lr * M * v ^ 2 := hhi.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum : binv + μ⁻¹ ≤ binv + Lr * (Lr * M * v ^ 2) :=
      add_le_add le_rfl (hμ.le.trans (mul_le_mul_of_nonneg_left hℓLv hLr))
    calc 8 * C0 ^ 2 * ℓ ^ 6 * (binv + μ⁻¹)
        ≤ 8 * C0 ^ 2 * (Lr * M * v ^ 2) ^ 6 * (binv + Lr * (Lr * M * v ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓLv 6) (by positivity))
            hsum (add_nonneg hb (inv_pos.2 hμ0).le) (by positivity)
      _ ≤ Real.exp (ε * v / 2) := t2
      _ = Real.exp (-v) ^ (-ε / 2) := by
          rw [hpow]
          congr 1
          ring
  · calc 4 * (2 * C0 + cKappa + 5 * cfl + 6) * ℓ ^ 3
        ≤ 4 * (2 * C0 + cKappa + 5 * cfl + 6) * (Lr * M * v ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓLv 3)
            (mul_nonneg (by norm_num) (by linarith only [hC0, hcK, hcfl]))
      _ ≤ Real.exp (ε * v) := t3
      _ = Real.exp (-v) ^ (-ε) := by
          rw [hpow]
          congr 1
          ring
  · rw [hpow]
    calc Real.exp (-((1 / 4 - 9 * ε) * v)) = Real.exp (-(1 / 4 - 9 * ε) * v) := by
          congr 1
          ring
      _ ≤ 1 / 8 := t4
  · calc 4 * C0 * ℓ ^ 2 * v ^ 19 ≤ 4 * C0 * (Lr * M * v ^ 2) ^ 2 * v ^ 19 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓLv 2)
              (by linarith only [hC0]))
            (pow_nonneg hv0 19)
      _ < Real.exp (ε * v) := t5
      _ = Real.exp (-v) ^ (-ε) := by
          rw [hpow]
          congr 1
          ring
  · have hexp : Real.exp (-v ^ 9 / 2) + Real.exp (-(v ^ 19) ^ 2 / (2 * C0 ^ 2)) =
        Real.exp (-(v ^ 9 / 2)) + Real.exp (-(v ^ 38 / (2 * C0 ^ 2))) := by
      rw [neg_div, neg_div, ← pow_mul]
    rw [hexp]
    calc 12 * ℓ ^ 3 * (Real.exp (-(v ^ 9 / 2)) + Real.exp (-(v ^ 38 / (2 * C0 ^ 2))))
        ≤ 12 * (Lr * M * v ^ 2) ^ 3 *
            (Real.exp (-(v ^ 9 / 2)) + Real.exp (-(v ^ 38 / (2 * C0 ^ 2)))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓLv 3) (by norm_num))
            (by positivity)
      _ ≤ Real.exp (-v) := t6
  · have hE : Real.exp (-(gammaSigma * ℓ)) ≤ Real.exp (-(gammaSigma * M * v ^ 2)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlo hgS
    calc CSigma * ℓ ^ 2 * Real.exp (-(gammaSigma * ℓ))
        ≤ CSigma * (Lr * M * v ^ 2) ^ 2 * Real.exp (-(gammaSigma * M * v ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ0 hℓLv 2) hCS) hE
            (Real.exp_pos _).le (mul_nonneg hCS (sq_nonneg _))
      _ ≤ Real.exp (-v) := t7

/-- **`L > 1`, `v_K ≥ 8` and the scale condition from the terminal ceiling set** (QED3.tex
31a47c5 l.21210–21218 with eq:rgfl-scale-smallness l.13364–13369): a ceiling `e'` of the set with
`e^{-v_K} ≤ e'` has `-log e' ≤ v_K`, so the set's geometric conditions hold at every `v ≥ v_K`;
at `v_K` the scale condition `(1 + 3 log L/(2v_K))² < L` forces `L > 1` (for `L ≤ 1` its left side
is `1`). -/
theorem scale_of_mem_terminalCeilingSet {eBar0 ε : ℝ} {L : ℕ}
    {M C0 cKappa CSigma gammaSigma e' vK : ℝ}
    (he' : e' ∈ terminalCeilingSet eBar0 ε L M C0 cKappa CSigma gammaSigma)
    (hvK : Real.exp (-vK) ≤ e') :
    1 < L ∧ 8 ≤ vK ∧ -Real.log e' ≤ vK ∧
      ∀ x ≥ vK, (1 + 3 * Real.log L / (2 * x)) ^ 2 < L := by
  have hlogK : -Real.log e' ≤ vK := by
    have h := Real.log_le_log (Real.exp_pos _) hvK
    rw [Real.log_exp] at h
    linarith only [h]
  obtain ⟨g8K, g2K, -⟩ := he'.2.2 vK hlogK
  refine ⟨?_, g8K, hlogK, fun x hx ↦ (he'.2.2 x (hlogK.trans hx)).2.1⟩
  rcases Nat.lt_or_ge 1 L with h | h
  · exact h
  · exfalso
    have hlog0 : Real.log L = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h0 <;> simp [h0]
    have hL1 : (L : ℝ) ≤ 1 := by exact_mod_cast h
    rw [hlog0] at g2K
    simp only [mul_zero, zero_div, add_zero, one_pow] at g2K
    exact absurd g2K (not_lt.2 hL1)

/-- **eq:term-stop-conditions at one stop from the terminal inventory** (QED3.tex 31a47c5
l.14831–14843, by the substitution of l.14844–14850). Weaker than the print, first: the integers
`r = 2`, `p₀ = 9`, `p = 19` and `b_- = 1 - L⁻¹` of the carrier's terminal ceiling set
`terminalCeilingSet` (the print keeps `r ≥ 2`, `p`, `p₀` as fixed integers, l.13356); the
membership of the ceiling `e'` in that set (eq:constants-terminal-inventory, l.21151–21169, at
`ℓ(v) = LMv²`) and `e√h = e^{-v_K} ≤ e'` (l.13379–13380) are hypotheses; `c_κ`, `C_Σ`, `γ_Σ` are
nonnegative letters. The side `R = hL^T` is any side with `𝔫_0 ≤ 0` (`R ≤ R_top`, l.13384–13392),
so the statement holds at each of the two stops with its own letters. The letters of the stop are
given by their defining equations at the stop depth `s_* = stopDepth L m 2 T v_K`: the log-charge
`v = v̂_{s_*}`, the charge `e = e^{-v}`, the curvature threshold `p = v^{19}`, `p₀ = 9`, the unit
side `N = L^{T+s_*}` (`ℓ_*`) and the mass `μ = μ̂_{s_*}`. The conclusion lists the six inequalities
in the print's order, the third, fifth and sixth in the token form of the per-stop hypotheses of
`exists_matterDefect_matterPartition_le_of_remainder_perStop`, then `1 ≤ v`,
`28 ≤ p₀ v^{p₀-1}`, `0 ≤ p`, `0 < e`; the first, second and fourth in the token form of the
hypotheses `hs₁`, `hs₂` of `termStop_covariance_le`, `termStop_interaction_le` at `b = 1 - L⁻¹`,
`c_fl = orderedFluctuationConstant`; then `e ≤ 1`, the stop scales `Mv² ≤ ℓ_* < LMv²`,
`μ_*⁻¹ < Lℓ_*` (eq:rgfl-terminal-scales, l.13426–13427), `0 < μ_*` and `1 ≤ ℓ_*`. The upper bound
`ℓ_* < LMv_*²` is used in the first five and the lower bound `Mv_*² ≤ ℓ_*` in the exponential of
the sixth (the print names the first four, l.14850). -/
theorem stopConditions_of_mem_terminalCeilingSet {eBar0 ε : ℝ} {L m T : ℕ}
    {C0 cKappa CSigma gammaSigma e' vK mbar : ℝ}
    (he' : e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) C0 cKappa CSigma gammaSigma)
    (hvK : Real.exp (-vK) ≤ e') (hT : depthSizeIndex L m 2 T vK 0 ≤ 0) (hm : 0 < mbar)
    (hC0 : 0 ≤ C0) (hcK : 0 ≤ cKappa) (hCS : 0 ≤ CSigma) (hgS : 0 ≤ gammaSigma)
    {p₀ N : ℕ} {v e p μ : ℝ} (hv : v = depthLogCharge L vK (stopDepth L m 2 T vK))
    (he : e = Real.exp (-v)) (hp : p = v ^ 19) (hp₀ : p₀ = 9)
    (hN : N = L ^ (T + stopDepth L m 2 T vK))
    (hμ : μ = depthMass L mbar (stopDepth L m 2 T vK)) :
    8 * C0 ^ 2 * (N : ℝ) ^ 6 * ((1 - (L : ℝ)⁻¹)⁻¹ + μ⁻¹) ≤ e ^ (-ε / 2) ∧
      4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε) ∧
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
      4 * C0 * (N : ℝ) ^ 2 * p < e ^ (-ε) ∧
      12 * (N : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C0 ^ 2))) ≤ e ∧
      CSigma * (N : ℝ) ^ 2 * Real.exp (-(gammaSigma * N)) ≤ e ∧
      1 ≤ v ∧ 28 ≤ p₀ * v ^ (p₀ - 1) ∧ 0 ≤ p ∧ 0 < e ∧ e ≤ 1 ∧
      (L : ℝ) ^ m * v ^ 2 ≤ N ∧ (N : ℝ) < L * (L : ℝ) ^ m * v ^ 2 ∧ μ⁻¹ < L * N ∧ 0 < μ ∧
      1 ≤ (N : ℝ) := by
  subst he hp hp₀ hN hμ
  obtain ⟨hL, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.le
  have hvK1 : 1 ≤ vK := by linarith only [h8K]
  have hvs : vK ≤ v := by
    rw [hv]
    exact le_depthLogCharge hL.le _
  obtain ⟨g1, -, -, g4, -, t2, t3, t4, t5, t6, t7, -, -⟩ := he'.2.2 v (hlogK.trans hvs)
  obtain ⟨hlo, hhi⟩ := stopSide_bounds (m := m) (T := T) hL hvK1 hscale hT
  have hμlt := inv_depthMass_lt hL hm T (stopDepth L m 2 T vK)
  have hNc : ((L ^ (T + stopDepth L m 2 T vK) : ℕ) : ℝ) =
      (L : ℝ) ^ (T + stopDepth L m 2 T vK) := Nat.cast_pow L _
  rw [← hv, ← hNc] at hlo hhi
  rw [← hNc] at hμlt
  have hv0 : 0 ≤ v := by linarith only [g1]
  have hℓ1 : (1 : ℝ) ≤ ((L ^ (T + stopDepth L m 2 T vK) : ℕ) : ℝ) := by
    rw [hNc]
    exact one_le_pow₀ hL1
  have hcfl : 0 ≤ orderedFluctuationConstant := by
    unfold orderedFluctuationConstant orderedVolumeConstant orderedKZero
    positivity
  have hb : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1))
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := stopConditions_of_scale_bounds hv0
    (zero_le_one.trans hℓ1) hlo hhi hμlt (depthMass_pos hL hm _) hb (zero_le_one.trans hL1) hC0
    hcK hcfl hCS hgS t2 t3 t4 t5 t6 t7
  have h98 : ((9 : ℕ) : ℝ) * v ^ (9 - 1) = 9 * v ^ 8 := by norm_num
  refine ⟨c1, c2, c3, c4, c5, c6, by linarith only [g1], ?_, pow_nonneg hv0 19, Real.exp_pos _,
    Real.exp_le_one_iff.2 (by linarith only [hv0]), hlo, hhi, hμlt, depthMass_pos hL hm _, hℓ1⟩
  rw [h98]
  exact g4

/-- **The two stop depths never agree** (QED3.tex 31a47c5 l.13433–13453): on the top side
(`T = m + i_0`, `R_top`) and the reference side (`T' + 1 = m + i_0`, `R_top/L`) at the same `v_K`,
`s_*(R_top) < s_*(R_top/L)`. The print's case list gives `s_*(R_top) ∈ {0, 1}`,
`s_*(R_top/L) ∈ {1, 2}` (l.13448–13453); the pair `(1, 1)` is excluded because the size index of
the reference side is that of the top side minus one (`n̂_s(R) = s - p - log_L(r̂_s/r_K)`,
l.13438): a zero of the top index at depth `1` is `-1` on the reference side. Hence the stop
log-charges `v_* = v_K + (s_*/2) log L` (l.13436) of the two stops always differ. -/
theorem stopDepth_top_lt_reference {L m r : ℕ} {vK : ℝ} (hL : 1 < L) (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) {T T' : ℕ}
    (hT : T = m + depthSizeExp L r vK 0) (hT' : T' + 1 = m + depthSizeExp L r vK 0) :
    stopDepth L m r T vK < stopDepth L m r T' vK := by
  have h0 : depthSizeIndex L m r T vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have h0' : depthSizeIndex L m r T' vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  rcases stopDepth_top hL hvK hscale hT with h | h
  · rcases (stopDepth_reference hL hvK hscale hT').1 with h' | h' <;> omega
  · have hz : depthSizeIndex L m r T vK 1 = 0 := by
      have hmem := (stopDepth_spec hL hvK hscale h0).1.1
      rw [h] at hmem
      exact hmem
    have hz' : depthSizeIndex L m r T' vK 1 ≠ 0 := by
      simp only [depthSizeIndex] at hz ⊢
      push_cast at hz ⊢
      omega
    rcases (stopDepth_reference hL hvK hscale hT').1 with h' | h'
    · exfalso
      have hmem := (stopDepth_spec hL hvK hscale h0').1.1
      rw [h'] at hmem
      exact hz' hmem
    · omega

/-- Label RV130-ac. eq:term-stop-conditions AT BOTH STOPS, A LETTER SET PER STOP. QED3.tex 31a47c5
l.14832–14844 by l.14846–14851: the six inequalities at stop 1 = the reference side R^* = R_top/L
(the torus n_*, l.15104) and at stop 2 = the top side R_top (the torus Ln_*), with b₋ = 1 − L⁻¹
(l.14724), μ_i = m̄hL^{−s_i}, c_fl = orderedFluctuationConstant; then the stop scales
(l.13424–13427), v₂ < v₁, k_i ≥ 1 and the tower relation. WEAKER: r = 2, p₀ = 9, p = 19 (the print:
letters, l.13356). HYPOTHESES, not discharged: e′ in the ceiling set, e^{−v_K} ≤ e′, T₂ = m + i₀, K
≥ 3, m̄ > 0. What the consumers need beyond it: C₀ ≥ 1; C_Σ, γ_Σ equal to the twist constants; the
first condition at the operator's b_k and μ_k (it follows from the one here by b_k ≥ b₋ once μ_k =
μ_i is supplied); the vacuum and remainder premises. The fourth inequality has no consumer on the
carrier yet.

**eq:term-stop-conditions at both stops of thm:term-common-partition, a letter set per stop**
(QED3.tex 31a47c5 l.14831–14843 by l.14844–14850, at the two tori of l.15103–15105). Weaker than
the print, first: those of `stopConditions_of_mem_terminalCeilingSet` (the integers `r = 2`,
`p₀ = 9`, `p = 19` of the carrier's ceiling set; the membership of `e'` and `e^{-v_K} ≤ e'` are
hypotheses). Stop `1` is the reference side `R_top/L` (`T₁ + 1 = T₂`), stop `2` the top side
`R_top = hMr_K` (`T₂ = m + i_0`, l.13384–13392), at one `v_K`, one mesh level `K ≥ 3` (the
threshold of l.13456–13462) and one mass `m̄`. Each stop has its own letters, read at its own depth
`s_i`: `v_i`, `e_i`, `p_i`, `N_i` (`ℓ_*`), `μ_i` and the level count `k_i = K - s_i`. The
conclusion: the conclusion of `stopConditions_of_mem_terminalCeilingSet` at each stop (all six
conditions and the stop scales), then `v₂ < v₁` (the letters of the two stops are never equal,
`stopDepth_top_lt_reference`), `1 ≤ k_i`, and the tower relation `L^{k₂} N₂ = L · L^{k₁} N₁` of the
two fine tori (`towerSize`). These are the per-stop hypotheses of
`exists_matterDefect_matterPartition_le_of_remainder_perStop` that concern the stops (with
`p₀ = 9`, `Cs = C_Σ`, `γs = γ_Σ`), and `hs₁`, `hs₂` of `termStop_covariance_le`,
`termStop_interaction_le` at each stop. -/
theorem stopConditions_perStop_of_mem_terminalCeilingSet {eBar0 ε : ℝ} {L m T₁ T₂ K : ℕ}
    {C0 cKappa CSigma gammaSigma e' vK mbar : ℝ}
    (he' : e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) C0 cKappa CSigma gammaSigma)
    (hvK : Real.exp (-vK) ≤ e') (hT₂ : T₂ = m + depthSizeExp L 2 vK 0) (hT₁ : T₁ + 1 = T₂)
    (hK : 3 ≤ K) (hm : 0 < mbar) (hC0 : 0 ≤ C0) (hcK : 0 ≤ cKappa) (hCS : 0 ≤ CSigma)
    (hgS : 0 ≤ gammaSigma) {p₀ N₁ N₂ k₁ k₂ : ℕ} {v₁ v₂ e₁ e₂ p₁ p₂ μ₁ μ₂ : ℝ}
    (hv₁ : v₁ = depthLogCharge L vK (stopDepth L m 2 T₁ vK))
    (hv₂ : v₂ = depthLogCharge L vK (stopDepth L m 2 T₂ vK))
    (he₁ : e₁ = Real.exp (-v₁)) (he₂ : e₂ = Real.exp (-v₂)) (hp₁ : p₁ = v₁ ^ 19)
    (hp₂ : p₂ = v₂ ^ 19) (hp₀ : p₀ = 9) (hN₁ : N₁ = L ^ (T₁ + stopDepth L m 2 T₁ vK))
    (hN₂ : N₂ = L ^ (T₂ + stopDepth L m 2 T₂ vK)) (hk₁ : k₁ = K - stopDepth L m 2 T₁ vK)
    (hk₂ : k₂ = K - stopDepth L m 2 T₂ vK)
    (hμ₁ : μ₁ = depthMass L mbar (stopDepth L m 2 T₁ vK))
    (hμ₂ : μ₂ = depthMass L mbar (stopDepth L m 2 T₂ vK)) :
      (8 * C0 ^ 2 * (N₁ : ℝ) ^ 6 * ((1 - (L : ℝ)⁻¹)⁻¹ + μ₁⁻¹) ≤ e₁ ^ (-ε / 2) ∧
        4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (N₁ : ℝ) ^ 3 ≤ e₁ ^ (-ε) ∧
        e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
        4 * C0 * (N₁ : ℝ) ^ 2 * p₁ < e₁ ^ (-ε) ∧
        12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-p₁ ^ 2 / (2 * C0 ^ 2))) ≤ e₁ ∧
        CSigma * (N₁ : ℝ) ^ 2 * Real.exp (-(gammaSigma * N₁)) ≤ e₁ ∧
        1 ≤ v₁ ∧ 28 ≤ p₀ * v₁ ^ (p₀ - 1) ∧ 0 ≤ p₁ ∧ 0 < e₁ ∧ e₁ ≤ 1 ∧
        (L : ℝ) ^ m * v₁ ^ 2 ≤ N₁ ∧ (N₁ : ℝ) < L * (L : ℝ) ^ m * v₁ ^ 2 ∧ μ₁⁻¹ < L * N₁ ∧ 0 < μ₁ ∧
        1 ≤ (N₁ : ℝ)) ∧
      (8 * C0 ^ 2 * (N₂ : ℝ) ^ 6 * ((1 - (L : ℝ)⁻¹)⁻¹ + μ₂⁻¹) ≤ e₂ ^ (-ε / 2) ∧
        4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (N₂ : ℝ) ^ 3 ≤ e₂ ^ (-ε) ∧
        e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
        4 * C0 * (N₂ : ℝ) ^ 2 * p₂ < e₂ ^ (-ε) ∧
        12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-p₂ ^ 2 / (2 * C0 ^ 2))) ≤ e₂ ∧
        CSigma * (N₂ : ℝ) ^ 2 * Real.exp (-(gammaSigma * N₂)) ≤ e₂ ∧
        1 ≤ v₂ ∧ 28 ≤ p₀ * v₂ ^ (p₀ - 1) ∧ 0 ≤ p₂ ∧ 0 < e₂ ∧ e₂ ≤ 1 ∧
        (L : ℝ) ^ m * v₂ ^ 2 ≤ N₂ ∧ (N₂ : ℝ) < L * (L : ℝ) ^ m * v₂ ^ 2 ∧ μ₂⁻¹ < L * N₂ ∧ 0 < μ₂ ∧
        1 ≤ (N₂ : ℝ)) ∧
      v₂ < v₁ ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧
      LatticeGauge.towerSize L N₂ k₂ = L * LatticeGauge.towerSize L N₁ k₁ := by
  have hT₁' : T₁ + 1 = m + depthSizeExp L 2 vK 0 := hT₁.trans hT₂
  have h0₁ : depthSizeIndex L m 2 T₁ vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have h0₂ : depthSizeIndex L m 2 T₂ vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    push_cast
    omega
  have A₁ := stopConditions_of_mem_terminalCeilingSet he' hvK h0₁ hm hC0 hcK hCS hgS hv₁ he₁ hp₁
    hp₀ hN₁ hμ₁
  have A₂ := stopConditions_of_mem_terminalCeilingSet he' hvK h0₂ hm hC0 hcK hCS hgS hv₂ he₂ hp₂
    hp₀ hN₂ hμ₂
  obtain ⟨hL, h8, -, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hvK0 : 0 < vK := by linarith only [h8]
  have hlt := stopDepth_top_lt_reference hL hvK0 hscale hT₂ hT₁'
  have hs₁ := stopDepth_lt_of_three_le hL hvK0 hscale (Or.inr hT₁') hK
  have hs₂ := stopDepth_lt_of_three_le hL hvK0 hscale (Or.inl hT₂) hK
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hcast : ((stopDepth L m 2 T₂ vK : ℕ) : ℝ) < (stopDepth L m 2 T₁ vK : ℕ) := by
    exact_mod_cast hlt
  have hv21 : v₂ < v₁ := by
    rw [hv₁, hv₂]
    simp only [depthLogCharge]
    have h2 : ((stopDepth L m 2 T₂ vK : ℕ) : ℝ) / 2 < ((stopDepth L m 2 T₁ vK : ℕ) : ℝ) / 2 := by
      linarith only [hcast]
    linarith only [mul_lt_mul_of_pos_right h2 hlogL]
  have htower : LatticeGauge.towerSize L N₂ k₂ = L * LatticeGauge.towerSize L N₁ k₁ := by
    rw [LatticeGauge.towerSize_eq, LatticeGauge.towerSize_eq, hN₁, hN₂, hk₁, hk₂, ← pow_add,
      ← pow_add, ← pow_succ']
    congr 1
    omega
  refine ⟨A₁, A₂, hv21, ?_, ?_, htower⟩
  · rw [hk₁]
    omega
  · rw [hk₂]
    omega

/-- **A datum at which the two-stop statement applies** (a WITNESS of the hypotheses of
`stopConditions_perStop_of_mem_terminalCeilingSet`, and the statement applied there). For every
`C_Σ ≥ 0`, `γ_Σ > 0` and every value of the photon and fermion constants `a'`, `κ'`, `C_P^ph`,
`γ_P`: the block factor `L = 13` (odd, `≥ 13`, l.13358), `M = L²` (l.13358), `ε = 1/200`,
`ē₀ = 1/3`, the calibrated `C₀ = terminalCalibConst` at `γ^F = 1` (`≥ 1`), `c_κ = K_pol`, a ceiling
`e'` of the terminal ceiling set (`exists_min_mem_terminalCeilingSet`), `v_K = -log e'`, the top
side `T₂ = m + i_0` and the reference side `T₁ = T₂ - 1`, `K = 3`, `m̄ = 1`; at the letters of the
two stops (their defining equations) the conclusion of the two-stop statement holds. It does NOT
show: the identification of `C_Σ`, `γ_Σ` with the twist constants of the per-stop common partition
(its `hCs`, `hγs`), the remainder `hrem_i`, the terminal vacuum `|V_i| ≤ e_i^{1/4-9ε}`, the
zero-flux and mass data, nor that the constants `a'`, `κ'`, `C_P^ph`, `γ_P` are those of the
photon and fermion estimates (they are free here). -/
theorem exists_stopConditions_perStop_witness (a' κ' CPph γP : ℝ) {CSigma gammaSigma : ℝ}
    (hCS : 0 ≤ CSigma) (hgS : 0 < gammaSigma) :
    ∃ (eBar0 ε C0 cKappa e' vK mbar : ℝ) (L m T₁ T₂ K : ℕ),
      Odd L ∧ 13 ≤ L ∧ 0 < ε ∧ ε ≤ 1 / 200 ∧
      C0 = terminalCalibConst CPph γP (fermionCalibConst L a' κ' ((L : ℝ) ^ m)) 1 ∧ 1 ≤ C0 ∧
      cKappa = orderedKZero ∧
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) C0 cKappa CSigma gammaSigma ∧
      Real.exp (-vK) ≤ e' ∧ T₂ = m + depthSizeExp L 2 vK 0 ∧ T₁ + 1 = T₂ ∧ 3 ≤ K ∧ 0 < mbar ∧
      0 ≤ C0 ∧ 0 ≤ cKappa ∧
      ∃ (p₀ N₁ N₂ k₁ k₂ : ℕ) (v₁ v₂ e₁ e₂ p₁ p₂ μ₁ μ₂ : ℝ),
        v₁ = depthLogCharge L vK (stopDepth L m 2 T₁ vK) ∧
        v₂ = depthLogCharge L vK (stopDepth L m 2 T₂ vK) ∧
        e₁ = Real.exp (-v₁) ∧ e₂ = Real.exp (-v₂) ∧ p₁ = v₁ ^ 19 ∧ p₂ = v₂ ^ 19 ∧ p₀ = 9 ∧
        N₁ = L ^ (T₁ + stopDepth L m 2 T₁ vK) ∧ N₂ = L ^ (T₂ + stopDepth L m 2 T₂ vK) ∧
        k₁ = K - stopDepth L m 2 T₁ vK ∧ k₂ = K - stopDepth L m 2 T₂ vK ∧
        μ₁ = depthMass L mbar (stopDepth L m 2 T₁ vK) ∧
        μ₂ = depthMass L mbar (stopDepth L m 2 T₂ vK) ∧
        (8 * C0 ^ 2 * (N₁ : ℝ) ^ 6 * ((1 - (L : ℝ)⁻¹)⁻¹ + μ₁⁻¹) ≤ e₁ ^ (-ε / 2) ∧
          4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (N₁ : ℝ) ^ 3 ≤ e₁ ^ (-ε) ∧
          e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
          4 * C0 * (N₁ : ℝ) ^ 2 * p₁ < e₁ ^ (-ε) ∧
          12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-p₁ ^ 2 / (2 * C0 ^ 2))) ≤ e₁ ∧
          CSigma * (N₁ : ℝ) ^ 2 * Real.exp (-(gammaSigma * N₁)) ≤ e₁ ∧
          1 ≤ v₁ ∧ 28 ≤ p₀ * v₁ ^ (p₀ - 1) ∧ 0 ≤ p₁ ∧ 0 < e₁ ∧ e₁ ≤ 1 ∧
          (L : ℝ) ^ m * v₁ ^ 2 ≤ N₁ ∧ (N₁ : ℝ) < L * (L : ℝ) ^ m * v₁ ^ 2 ∧ μ₁⁻¹ < L * N₁ ∧ 0 < μ₁ ∧
          1 ≤ (N₁ : ℝ)) ∧
        (8 * C0 ^ 2 * (N₂ : ℝ) ^ 6 * ((1 - (L : ℝ)⁻¹)⁻¹ + μ₂⁻¹) ≤ e₂ ^ (-ε / 2) ∧
          4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) * (N₂ : ℝ) ^ 3 ≤ e₂ ^ (-ε) ∧
          e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 ∧
          4 * C0 * (N₂ : ℝ) ^ 2 * p₂ < e₂ ^ (-ε) ∧
          12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-p₂ ^ 2 / (2 * C0 ^ 2))) ≤ e₂ ∧
          CSigma * (N₂ : ℝ) ^ 2 * Real.exp (-(gammaSigma * N₂)) ≤ e₂ ∧
          1 ≤ v₂ ∧ 28 ≤ p₀ * v₂ ^ (p₀ - 1) ∧ 0 ≤ p₂ ∧ 0 < e₂ ∧ e₂ ≤ 1 ∧
          (L : ℝ) ^ m * v₂ ^ 2 ≤ N₂ ∧ (N₂ : ℝ) < L * (L : ℝ) ^ m * v₂ ^ 2 ∧ μ₂⁻¹ < L * N₂ ∧ 0 < μ₂ ∧
          1 ≤ (N₂ : ℝ)) ∧
      v₂ < v₁ ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧
      LatticeGauge.towerSize L N₂ k₂ = L * LatticeGauge.towerSize L N₁ k₁ := by
  have hC1 : 1 ≤ terminalCalibConst CPph γP (fermionCalibConst 13 a' κ' (((13 : ℕ) : ℝ) ^ 2)) 1 :=
    one_le_terminalCalibConst CPph γP
      (zero_le_four.trans (four_le_fermionCalibConst 13 a' κ' _)) one_pos
  obtain ⟨V₁, -, hmem⟩ := exists_min_mem_terminalCeilingSet (ε := 1 / 200) (L := 13)
    (M := ((13 : ℕ) : ℝ) ^ 2) (γF := 1) (eBar0 := 1 / 3) (by norm_num)
    (by unfold orderedEpsilon; norm_num) (by norm_num) (by norm_num) a' κ' CPph γP one_pos
    orderedKZero CSigma hgS (by norm_num)
  generalize hC0 : terminalCalibConst CPph γP (fermionCalibConst 13 a' κ' (((13 : ℕ) : ℝ) ^ 2)) 1
    = C0 at hmem hC1
  generalize he' : min (1 / 3 : ℝ) (min (1 / 3) (Real.exp (-V₁))) = e' at hmem
  have hvK : Real.exp (-(-Real.log e')) ≤ e' := by
    rw [neg_neg, Real.exp_log hmem.1]
  have hcK : 0 ≤ orderedKZero := by
    unfold orderedKZero
    positivity
  have hT₁ : 1 + depthSizeExp 13 2 (-Real.log e') 0 + 1 = 2 + depthSizeExp 13 2 (-Real.log e') 0 :=
    by omega
  exact ⟨1 / 3, 1 / 200, C0, orderedKZero, e', -Real.log e', 1, 13, 2,
    1 + depthSizeExp 13 2 (-Real.log e') 0, 2 + depthSizeExp 13 2 (-Real.log e') 0, 3,
    ⟨6, rfl⟩, le_rfl, by norm_num, le_rfl, hC0.symm, hC1, rfl, hmem, hvK, rfl, hT₁, le_rfl,
    one_pos, zero_le_one.trans hC1, hcK, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    stopConditions_perStop_of_mem_terminalCeilingSet hmem hvK rfl hT₁ le_rfl one_pos
      (zero_le_one.trans hC1) hcK hCS hgS.le rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

end AbelianGauge
