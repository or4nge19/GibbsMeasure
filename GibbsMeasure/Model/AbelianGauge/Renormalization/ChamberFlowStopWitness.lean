/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepWindowWitness
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceSymmetry

/-!
# The hypotheses of the tuned flow below the stop can be met together

The premise `hprint` of the tuned pair at the levels below the stop
(`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel`, ChamberSingleStepFlowStop) and
the specification of the tuned pair with those levels discharged
(`exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero`, TunedPairPrintedLevels) take,
after their charge ceiling `ē`, the hypotheses of prop:rgfl-scales (QED3.tex 31a47c5
l.13403–13431), the printed scale smallness eq:rgfl-scale-smallness (l.13364–13372) at the stop,
`m̄ > 0` (l.13335) and the charge at the stop below `ē`. This file shows that they can be met
together, at the odd `L` of `exists_odd_baseScale_chamberWindow`, with a level below the stop, so
that the first is not void in `j`; the second is not shown non-void (the first is applied to these
data in ChamberFlowLevelOne):

* `exists_chargeCeiling_mul_rpow_le_one_sub_rpow`: the printed charge condition
  `(c + 2) q^ε ≤ (1 - L^{-ε/2})/16` holds for every small positive charge `q`;
* `exists_odd_baseScale_chamberFlowStop_hypotheses`: the joint witness, at `r = 2`, the print's
  top torus `T = m + i₀`, `K = s_* + m + 4`, `m̄ = 1` and every large `v_K` (the print's "for all
  `v ≥ -log ē₁`").

## References

* QED3.tex (31a47c5): §RGFL subsec:rgfl-scales (l.13333–13431), eq:rgfl-scale-smallness
  (l.13364–13372), the levels of the flow (l.13672–13673); §RG the parameter choice
  (l.10187–10188).
-/

@[expose] public section

noncomputable section

open Filter Topology LatticeGauge.Abelian

namespace AbelianGauge

open Polymer

section Witness

/-- **The printed charge condition below a ceiling** (QED3.tex 31a47c5 eq:rgfl-scale-smallness
l.13369–13370 at the charge `q = e^{-v}`): for every `c`, `ε > 0` and `L > 1` there is `ē > 0` such
that every charge `0 < q ≤ ē` has `(c + 2) q^ε ≤ (1 - L^{-ε/2})/16`. -/
theorem exists_chargeCeiling_mul_rpow_le_one_sub_rpow (c : ℝ) {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (hL : 1 < L) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      (c + 2) * q ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hδ : 0 < (1 - (L : ℝ) ^ (-ε / 2)) / 16 :=
    div_pos (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1 (by linarith))) (by norm_num)
  exact exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le (c + 2) hδ hε)

/-- **Label RV127-e.** "the hypotheses after the ceiling of the flow-level statement and of the
tuned-pair statement, hprint₀ excepted, written as hypothesis texts and met together at the print's
top torus R_top (T = m + i₀, 𝔫₀ = 0), r = 2, K = s_* + m + 4 (k_* = m + 4), m̄ = 1, for every m, ε >
0, c and ceiling ē. Checked by Lean for the flow-level statement only. Not shown: the smaller torus
R^*; hprint₀; the tuned pair applied; any rate but the one existential rate."

**The hypotheses of the tuned flow below the stop can be met together** (applied to the first
statement in `exists_odd_baseScale_chamberFlowLevel_printed_one`). There is an odd `L` (that of
`exists_odd_baseScale_chamberWindow`: `L ≥ 4^8`, RN1's window condition `2400 ≤ L^{1/8-3/400}`
and the printed parameter choice `c_fl L^{-3/8+6/200} ≤ 1/16`, QED3.tex 31a47c5 l.10187–10188,
l.13377) with a reflection eigenbasis of `ker τ_0` (`exists_isReflectionEigenbasis`) such that, for
every cube exponent `m`, every `ε > 0`, every `c` and every charge ceiling `ē > 0`, there are data
`r = 2`, the print's top torus `T = m + i₀` (`i₀ = depthSizeExp L r v_K 0`; `R_top = h M r_K`, one
of the two tori `𝒯(e) = {R^*, R_top}` of l.13384–13392, as in `stopDepth_top`; the two
statements leave `T` free with `𝔫_0 ≤ 0`),
`K = s_* + m + 4`, a large `v_K` and `m̄ = 1` at which every hypothesis of
`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel` and of
`exists_chargeCeiling_chamberTunedFlowPair_spec_of_printed_zero` that comes after the charge
ceiling holds, the level-zero premise `hprint₀` (lane C9-B) excepted: `v_K ≥ 1`, `v_K ≥ 15`, the
hypotheses of prop:rgfl-scales (l.13403–13431: `r ≥ 2`, the scale condition, `v_K^r > 31 L + 16`,
`𝔫_0 ≤ 0`, `s_* < K`), `m̄ > 0` (l.13335), the charge at the stop below the ceiling, the printed
charge hypothesis `(c + 2) e_*^ε ≤ (1 - L^{-ε/2})/16` (eq:rgfl-scale-smallness l.13369–13370, with
`he_def : e = (j ↦ exp(-v̂_{K-j}))` substituted), and the level `0 + 1` lies below the stop
`k_* = m + 4` with its level data (so the first statement is not void in `j`); also the level-zero
data of `hprint₀` hold. Each conjunct after the first (the torus) is the text of that hypothesis.
The ceiling `ē` of the first
statement is chosen after `p₀` and depends on it (through the box radius), as the print fixes `p₀`
before the charge (l.13356–13357: the integers `r, p, p₀` and the constants are fixed); the box
radius and the fixed charge condition (l.12689–12691) are entries of the print's ceiling inventory
eq:constants-running-inventory (l.21094, l.21119), from which the print chooses its ceiling
(l.6250–6252, l.21146–21148). The witness holds for EVERY ceiling, so for that one.
Not repeated here (each is met trivially): `ρ = 1`, `ε = 1/200` with `α = 1 - 1/400`, `p₀ = 1`,
`c = 61 c_X K_pol`, the linear orders on the leg types. Proof: `v_K` above the scale threshold
(`exists_forall_ge_one_add_three_mul_log_div_pow_lt`), `31 L + 17` and `-log` of the two charge
ceilings; `k_* = K - s_*` (`stopLevel_eq`); the charge at the stop is at most `e^{-v_K}`
(`exp_neg_depthLogCharge_le`). -/
theorem exists_odd_baseScale_chamberFlowStop_hypotheses :
    ∃ L : ℕ, Odd L ∧ 4 ^ 8 ≤ L ∧ 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ∧
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 ∧
      (∃ bE : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
        (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis bE) ∧
      ∀ (m : ℕ) (ε c ē : ℝ), 0 < ε → 0 < ē →
      ∃ (r T K : ℕ) (vK mbar : ℝ), T = m + depthSizeExp L r vK 0 ∧ 1 ≤ vK ∧ 15 ≤ vK ∧ 2 ≤ r ∧
        (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) ∧ (31 * L + 16 : ℝ) < vK ^ r ∧
        depthSizeIndex L m r T vK 0 ≤ 0 ∧ stopDepth L m r T vK < K ∧ 0 < mbar ∧
        Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē ∧
        (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
          (1 - (L : ℝ) ^ (-ε / 2)) / 16 ∧
        0 + 1 < stopLevel L m r T K vK ∧
        (1 < L ∧ 0 < depthLogCharge L vK (K - (0 + 1)) ∧ 0 + 1 + 1 ≤ K ∧
          m + 2 ≤ T + (K - (0 + 1 + 1))) ∧
        (1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1))) := by
  obtain ⟨L, hLo, h8, hw, hf⟩ := exists_odd_baseScale_chamberWindow
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) h8
  refine ⟨L, hLo, h8, hw, hf, exists_isReflectionEigenbasis (ι := Fin 3) hLo,
    fun m ε c ē hε hē ↦ ?_⟩
  obtain ⟨V, -, hV⟩ := exists_forall_ge_one_add_three_mul_log_div_pow_lt hL1 2
  obtain ⟨ē₁, hē₁, h₁⟩ := exists_chargeCeiling_mul_rpow_le_one_sub_rpow c hε hL1
  have hpos : 0 < min ē ē₁ := lt_min hē hē₁
  obtain ⟨vK, hvK⟩ : ∃ vK : ℝ,
      vK = max (max 15 V) (max (31 * L + 17) (-Real.log (min ē ē₁))) := ⟨_, rfl⟩
  have h15 : (15 : ℝ) ≤ vK := by
    rw [hvK]
    exact le_max_of_le_left (le_max_left _ _)
  have hVv : V ≤ vK := by
    rw [hvK]
    exact le_max_of_le_left (le_max_right _ _)
  have h31v : (31 * L + 17 : ℝ) ≤ vK := by
    rw [hvK]
    exact le_max_of_le_right (le_max_left _ _)
  have hlog : -Real.log (min ē ē₁) ≤ vK := by
    rw [hvK]
    exact le_max_of_le_right (le_max_right _ _)
  have hvK1 : (1 : ℝ) ≤ vK := by linarith
  have hvK0 : 0 < vK := by linarith
  have hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L := fun v hv ↦
    hV v (hVv.trans hv)
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by
    have hsq : vK ≤ vK ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hvK1) hvK0.le]
    linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = m + depthSizeExp L 2 vK 0 := ⟨_, rfl⟩
  have hT : depthSizeIndex L m 2 T vK 0 ≤ 0 := by
    simp only [depthSizeIndex]
    omega
  have hK : stopDepth L m 2 T vK < stopDepth L m 2 T vK + m + 4 := by omega
  have hstop := stopLevel_eq hL1 hvK0 hscale hT hK
  have hkst : stopLevel L m 2 T (stopDepth L m 2 T vK + m + 4) vK = m + 4 := by
    rw [hstop.1]
    omega
  have hexp : Real.exp (-vK) ≤ min ē ē₁ :=
    calc Real.exp (-vK) ≤ Real.exp (Real.log (min ē ē₁)) := Real.exp_le_exp.2 (by linarith)
      _ = min ē ē₁ := Real.exp_log hpos
  have hch : Real.exp (-depthLogCharge L vK (stopDepth L m 2 T vK + m + 4 -
      stopLevel L m 2 T (stopDepth L m 2 T vK + m + 4) vK)) ≤ min ē ē₁ :=
    ((exp_neg_depthLogCharge_le (vK := vK) hL1.le (Nat.zero_le _)).trans_eq
      (by rw [depthLogCharge_zero])).trans hexp
  refine ⟨2, T, stopDepth L m 2 T vK + m + 4, vK, 1, hTdef, hvK1, h15, le_rfl, hscale, h31, hT,
    hK, one_pos, hch.trans (min_le_left _ _),
    h₁ _ (Real.exp_pos _) (hch.trans (min_le_right _ _)), ?_,
    ⟨hL1, lt_of_lt_of_le hvK0 (le_depthLogCharge hL1.le _), by omega, by omega⟩,
    ⟨hL1, lt_of_lt_of_le hvK0 (le_depthLogCharge hL1.le _), by omega, by omega⟩⟩
  rw [hkst]
  omega

end Witness

end AbelianGauge
