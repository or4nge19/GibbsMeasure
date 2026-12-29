/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevels
public import GibbsMeasure.Model.ChamberDirac.Penalty

/-!
# The side at the stop against the charge

QED3.tex 31a47c5 prop:rgfl-scales (l.13403–13431) and eq:constants-terminal-inventory
(l.21151–21212, `r = 2`, `ℓ(v) = L M v²`, `b_- = 1 - L⁻¹`): at the stop of the flow with `r = 2`
the side `N = L^{T+s_*} = M r_*` is below `L M v_*²`, the blocking coefficient is at least
`1 - L⁻¹` and `μ̂_*⁻¹ < L N`, so the two hypotheses of the stop statements that tie powers of the
side to the charge, `8 C₀² N⁶ (b⁻¹ + μ⁻¹) ≤ e_*^{-ε/2}` and
`4 (2 C₀ + c_κ + 5 c_fl + 6) N³ ≤ e_*^{-ε}`, follow from the terminal inventory at `v = v_*`.

In `AbelianGauge`:

* `exists_threshold_forall_stop_side_pow_le_exp_neg_depthLogCharge_rpow`.

## References

* QED3.tex 31a47c5: l.13403–13431, l.21151–21212.
-/

@[expose] public section

open AffineSignedPerm

namespace AbelianGauge

/-- **The side-charge hypotheses at the stop hold above one threshold** (QED3.tex 31a47c5
eq:constants-terminal-inventory l.21151–21212 at `v = v_*`, with the stop data of
prop:rgfl-scales l.13403–13431 at `r = 2`): for `0 < ε ≤ ε̄`, `L > 1`, every exponent `m` of the
cube side `M = L^m` and every two constants `C₀`, `c_κ`, there is `V > 0` such that every datum
`T, K, v_K, m̄` of prop:rgfl-scales with `v_K ≥ V`, `K > s_*` and `m̄ > 0` has, at the stop level
`k_*`, with `N = L (L^m K'_{k_*})` and `e_* = exp(-v̂_{K-k_*})`:
`8 C₀² N⁶ (b_{k_*}⁻¹ + (L^{k_*} μ̂_K)⁻¹) ≤ e_*^{-ε/2}` and
`4 (2 C₀ + c_κ + 5 c_fl + 6) N³ ≤ e_*^{-ε}` with `c_fl` = `orderedFluctuationConstant`.
Proof: `N = L^m L^{i_{s_*}} < L M v_*²` (`stopSide_eq`, `pow_depthSizeExp_lt`),
`b_{k_*} ≥ 1 - L⁻¹` (`sub_le_blockPenaltyCoeff`), `L^{k_*} μ̂_K = μ̂_{s_*}` and
`μ̂_{s_*}⁻¹ < L N` (`inv_depthMass_lt`), then the two entries of
`exists_terminalChargeThreshold` at `v = v_*`. The constants `C₀`, `c_κ`, `m`, `ε` and `L` are
bound before `V`; the data, the cutoff `K` and the mass `m̄` after it. It does NOT show: any
other hypothesis of the stop statements; a free constant `c_fl`; `r ≠ 2`. -/
theorem exists_threshold_forall_stop_side_pow_le_exp_neg_depthLogCharge_rpow {ε : ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon) {L : ℕ} (hL : 1 < L) (m : ℕ) (C0 cKappa : ℝ) :
    ∃ V > 0, ∀ (T K : ℕ) (vK mbar : ℝ), V ≤ vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L) → (31 * L + 16 : ℝ) < vK ^ 2 →
      depthSizeIndex L m 2 T vK 0 ≤ 0 → stopDepth L m 2 T vK < K → 0 < mbar →
      8 * C0 ^ 2 *
          ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m 2 T K vK)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (stopLevel L m 2 T K vK))⁻¹ +
            ((L : ℝ) ^ stopLevel L m 2 T K vK * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ^ (-ε / 2) ∧
      4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (stopLevel L m 2 T K vK)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ^ (-ε) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨V, hV, hVv⟩ := exists_terminalChargeThreshold (ε := ε) (L := (L : ℝ))
    (M := (L : ℝ) ^ m) (C0 := C0) (bMinus := 1 - (L : ℝ)⁻¹) (cKappa := cKappa) (CSigma := 0)
    (gammaSigma := 1) (NStar := 0) hε hεmax hL1
  refine ⟨V, hV, fun T K vK mbar hVK hscale h31 hT hK hmbar ↦ ?_⟩
  have hvK : 0 < vK := hV.trans_le hVK
  obtain ⟨hk, -⟩ := stopLevel_eq hL hvK hscale hT hK
  have hside := stopSide_eq hL hvK hscale hT
  have hi2 := two_le_depthSizeExp hL hvK.le h31 (stopDepth L m 2 T vK)
  rw [hk]
  set s := stopDepth L m 2 T vK
  have hKs : K - (K - s) = s := by omega
  rw [hKs]
  have hv : vK ≤ depthLogCharge L vK s := le_depthLogCharge hL.le s
  obtain ⟨h8, -, -, -, -, -, h6, h3, -⟩ := hVv _ (hVK.trans hv)
  simp only [Real.rpow_ofNat] at h6 h3
  have hN : ((L * (L ^ m * chamberFlowSide L m T K (K - s)) : ℕ) : ℝ) =
      (L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L 2 vK s := by
    have he : T + (K - (K - s)) - m - 1 + 1 = depthSizeExp L 2 vK s := by omega
    simp only [chamberFlowSide]
    push_cast
    rw [← he, pow_succ]
    ring
  have hNT : (L : ℝ) ^ (T + s) = (L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L 2 vK s := by
    rw [hside, pow_add]
  have hX0 : 0 ≤ (L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L 2 vK s := by positivity
  have hNle : (L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L 2 vK s ≤
      (L : ℝ) * (L : ℝ) ^ m * depthLogCharge L vK s ^ 2 := by
    have hlt := pow_depthSizeExp_lt hL
      (one_le_pow₀ (by linarith) : 1 ≤ depthLogCharge L vK s ^ 2)
    calc (L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L 2 vK s
        ≤ (L : ℝ) ^ m * (L * depthLogCharge L vK s ^ 2) :=
          mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = (L : ℝ) * (L : ℝ) ^ m * depthLogCharge L vK s ^ 2 := by ring
  have hbm : 0 < 1 - (L : ℝ)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hL1
    linarith
  have hbl := sub_le_blockPenaltyCoeff hL1 (k := K - s) (by omega)
  have hb : (blockPenaltyCoeff (L : ℝ) (K - s))⁻¹ ≤ (1 - (L : ℝ)⁻¹)⁻¹ := inv_anti₀ hbm hbl
  have hb0 : 0 ≤ (blockPenaltyCoeff (L : ℝ) (K - s))⁻¹ := inv_nonneg.2 (hbm.le.trans hbl)
  have hmass : (L : ℝ) ^ (K - s) * depthMass L mbar K = depthMass L mbar s := by
    simp only [depthMass]
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ hL0.ne']
    congr 2
    rw [Nat.cast_sub hK.le]
    ring
  have hμ0 : 0 ≤ ((L : ℝ) ^ (K - s) * depthMass L mbar K)⁻¹ := by
    rw [hmass]
    exact inv_nonneg.2 (depthMass_pos hL hmbar s).le
  have hμ : ((L : ℝ) ^ (K - s) * depthMass L mbar K)⁻¹ ≤
      L * ((L : ℝ) * (L : ℝ) ^ m * depthLogCharge L vK s ^ 2) := by
    rw [hmass]
    refine (inv_depthMass_lt hL hmbar T s).le.trans ?_
    rw [hNT]
    exact mul_le_mul_of_nonneg_left hNle hL0.le
  refine ⟨?_, ?_⟩
  · rw [hN]
    have he : 0 < Real.exp (-(ε / 2) * depthLogCharge L vK s) := Real.exp_pos _
    have hR : Real.exp (-depthLogCharge L vK s) ^ (-ε / 2) =
        1 / Real.exp (-(ε / 2) * depthLogCharge L vK s) := by
      rw [← Real.exp_mul, one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [hR, le_div_iff₀ he]
    calc 8 * C0 ^ 2 * ((L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L 2 vK s) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (K - s))⁻¹ + ((L : ℝ) ^ (K - s) * depthMass L mbar K)⁻¹) *
          Real.exp (-(ε / 2) * depthLogCharge L vK s)
        ≤ 8 * C0 ^ 2 * ((L : ℝ) * (L : ℝ) ^ m * depthLogCharge L vK s ^ 2) ^ 6 *
          ((1 - (L : ℝ)⁻¹)⁻¹ + L * ((L : ℝ) * (L : ℝ) ^ m * depthLogCharge L vK s ^ 2)) *
          Real.exp (-(ε / 2) * depthLogCharge L vK s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hX0 hNle 6) (by positivity)) (add_le_add hb hμ)
            (add_nonneg hb0 hμ0) (by positivity)) he.le
      _ = 8 * C0 ^ 2 * ((L : ℝ) * (L : ℝ) ^ m) ^ 6 * (1 - (L : ℝ)⁻¹)⁻¹ *
            depthLogCharge L vK s ^ 12 * Real.exp (-(ε / 2) * depthLogCharge L vK s) +
          8 * C0 ^ 2 * L * ((L : ℝ) * (L : ℝ) ^ m) ^ 7 * depthLogCharge L vK s ^ 14 *
            Real.exp (-(ε / 2) * depthLogCharge L vK s) := by ring
      _ ≤ 1 := h6
  · rw [hN]
    have he : 0 < Real.exp (-ε * depthLogCharge L vK s) := Real.exp_pos _
    have hR : Real.exp (-depthLogCharge L vK s) ^ (-ε) =
        1 / Real.exp (-ε * depthLogCharge L vK s) := by
      rw [← Real.exp_mul, one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [hR, le_div_iff₀ he]
    by_cases hD : 0 ≤ 4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6)
    · calc 4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
            ((L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L 2 vK s) ^ 3 *
            Real.exp (-ε * depthLogCharge L vK s)
          ≤ 4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
            ((L : ℝ) * (L : ℝ) ^ m * depthLogCharge L vK s ^ 2) ^ 3 *
            Real.exp (-ε * depthLogCharge L vK s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hNle 3) hD) he.le
        _ = 4 * (2 * C0 + cKappa + 5 * orderedFluctuationConstant + 6) *
            ((L : ℝ) * (L : ℝ) ^ m) ^ 3 * depthLogCharge L vK s ^ 6 *
            Real.exp (-ε * depthLogCharge L vK s) := by ring
        _ ≤ 1 := h3
    · have hX3 : 0 ≤ ((L : ℝ) ^ m * (L : ℝ) ^ depthSizeExp L 2 vK s) ^ 3 := by positivity
      have := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hD).le hX3) he.le
      linarith

end AbelianGauge
