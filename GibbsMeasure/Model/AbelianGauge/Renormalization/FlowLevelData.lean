/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPair

/-!
# The flow on the top torus: the level data below the stop

The step maps `chamberFlowStep` of the tuned flow are truncated off the ball, at degenerate level
data and where the printed output is not a member of the next space (RV115 label b). This file
compiles the part of what makes the truncation invisible that reads the scale hypotheses only
(RV115 finding 2: the non-degeneracy of the level data below the stop and the flow data of the
level family, prop:rgfl-scales l.13403–13431):

* `chamberFlowLevelData_of_lt_stopLevel`: below the stop the level data are non-degenerate, from
  the hypotheses of prop:rgfl-scales (the first branch of the truncation is never entered there).
* `chamberFlowSide_data_of_stopDepth_lt`, `chamberFlowSide_data_witness`: the flow data that lane
  QED-RESP's accumulated determinant takes (`hlev`, `13 ≤ K'_j`, the conditions on `M = L^m`), at
  every datum of prop:rgfl-scales and at the data of `scaleCondition_witness`.
* `exists_ne_zero_chamberFlowSpace`: a nonzero element of every level space `K_j`, `j ≥ 1`.

Not compiled here (owed): the on-the-ball identities of the step maps with the printed output
under the membership premise (`chamberFlowStepSucc`, `chamberFlowStepZero`): the elaboration of
the unfolded step against a restated output did not finish within the default budget.

## References

* QED3.tex 31a47c5 eq:rgfl-activity-recursion (l.13533–13535), the step maps (l.13552–13556),
  prop:rgfl-scales (l.13403–13431), the level-zero output (l.12730–12733).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

/-! ### The level data below the stop -/

/-- **The level data are non-degenerate below the stop** (QED3.tex 31a47c5 prop:rgfl-scales
l.13403–13431 with eq:rgfl-scale-ranges l.13410–13422; RV115 label b clause (i), the first branch of
the truncation): under the hypotheses of prop:rgfl-scales (odd `L ≥ 13`, the scale condition,
`v_K^r > 31 L + 16`, `𝔫_0 ≤ 0`) and `K > s_*`, every level `j < k_*` has `1 < L`, `v̂_{K-j} > 0`,
`j + 1 ≤ K` and `T + (K - (j+1)) ≥ m + 2` (so that `K'_j = L K'_{j+1}`): the degenerate branch of
the truncation of `chamberFlowStepSucc` and `chamberFlowStepZero` is never entered there. -/
theorem chamberFlowLevelData_of_lt_stopLevel {L m r T K : ℕ} {vK : ℝ} (hL : 13 ≤ L)
    (hLo : Odd L) (hvK : 0 < vK) (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0)
    (hK : stopDepth L m r T vK < K) {j : ℕ} (hj : j < stopLevel L m r T K vK) :
    1 < L ∧ 0 < depthLogCharge L vK (K - j) ∧ j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)) := by
  obtain ⟨hk, -⟩ := stopLevel_eq (by omega) hvK hscale hT hK
  exact ⟨by omega, hvK.trans_le (le_depthLogCharge (by omega) _), by omega,
    add_two_le_of_stopDepth_le hL hLo hvK hscale h31 hT (by omega)⟩

/-- **The flow data of the level family** (the hypotheses on the sides of lane QED-RESP's
`exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero` and the stop range of
`chamberTunedFlowPair_spec`; QED3.tex 31a47c5 prop:rgfl-scales l.13403–13431): under the
hypotheses of prop:rgfl-scales and `K > s_*`, `1 ≤ k_* ≤ K`, every level `j < k_*` has
`j + 1 ≤ K` and `T + (K - (j+1)) ≥ m + 2` (QED-RESP's `hlev`), and every level `j ≤ k_*` has
`K'_j` odd and at least `13`. -/
theorem chamberFlowSide_data_of_stopDepth_lt {L m r T K : ℕ} {vK : ℝ} (hL : 13 ≤ L)
    (hLo : Odd L) (hvK : 0 < vK) (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0)
    (hK : stopDepth L m r T vK < K) :
    1 ≤ stopLevel L m r T K vK ∧ stopLevel L m r T K vK ≤ K ∧
      (∀ j, j < stopLevel L m r T K vK → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      ∀ j, j ≤ stopLevel L m r T K vK →
        Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j := by
  obtain ⟨hk, h1⟩ := stopLevel_eq (by omega) hvK hscale hT hK
  refine ⟨h1, by omega, fun j hj ↦
    (chamberFlowLevelData_of_lt_stopLevel hL hLo hvK hscale h31 hT hK hj).2.2, fun j hj ↦ ?_⟩
  obtain ⟨-, h2, h3⟩ := unitSide_eq_chamberFlowSide (K := K) (j := j) hL hLo hvK hscale h31 hT
    (by omega)
  exact ⟨h2, h3⟩

/-- **The flow data at the scale witness** (`scaleCondition_witness`: `L = 13`, `r = 2`,
`v_K = 21`), for every cube side `M = 13^m` with `m ≥ 2`, the top side `T = m + i₀` and every
cutoff `K > s_*`: the conditions of lane QED-RESP on `M` (`L ∣ M`, `M/L` odd, `4 L < M`; its
threshold `M₀ ≤ M` holds for `m` large) and on the sides (`1 ≤ k_*`, `hlev`, `13 ≤ K'_j`). -/
theorem chamberFlowSide_data_witness (m K : ℕ) (hm : 2 ≤ m)
    (hK : stopDepth 13 m 2 (m + depthSizeExp 13 2 21 0) 21 < K) :
    13 ∣ 13 ^ m ∧ Odd (13 ^ m / 13) ∧ 4 * 13 < 13 ^ m ∧
      1 ≤ stopLevel 13 m 2 (m + depthSizeExp 13 2 21 0) K 21 ∧
      (∀ j, j < stopLevel 13 m 2 (m + depthSizeExp 13 2 21 0) K 21 →
        j + 1 ≤ K ∧ m + 2 ≤ m + depthSizeExp 13 2 21 0 + (K - (j + 1))) ∧
      ∀ j, j ≤ stopLevel 13 m 2 (m + depthSizeExp 13 2 21 0) K 21 →
        13 ≤ chamberFlowSide 13 m (m + depthSizeExp 13 2 21 0) K j := by
  obtain ⟨h1, -, hlev, hside⟩ := chamberFlowSide_data_of_stopDepth_lt (L := 13) (r := 2)
    (vK := 21) le_rfl ⟨6, by norm_num⟩ (by norm_num) scaleCondition_witness.1
    scaleCondition_witness.2 (by simp only [depthSizeIndex]; omega) hK
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 + 1 := ⟨m - 2, by omega⟩
  refine ⟨dvd_pow_self 13 (by omega), ?_, ?_, h1, hlev, fun j hj ↦ (hside j hj).2⟩
  · rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    exact Odd.pow ⟨6, by norm_num⟩
  · calc 4 * 13 < 13 ^ 2 := by norm_num
      _ ≤ 13 ^ (m' + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### A nonzero element of a level space -/

section Nonzero

variable (L : ℕ) [NeZero L] (m T K : ℕ) (vK ε α κ : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]

/-- **A nonzero element of every level space `K_j`, `j ≥ 1`** (the owed witness of the level
family; RV115 required edit 4): for odd `L`, the vacuum family `E(X; 𝒜) = 1`
(`one_mem_chamberRealSingleActivitySpace`) moved to level `j + 1` (`castSide`). It is nonzero:
the zero connection lies in the gauge domain (`zero_mem_gaugeDomain_chamber`) and the family is
`1` there. -/
theorem exists_ne_zero_chamberFlowSpace (hL : Odd L) (j : ℕ) :
    ∃ E : chamberFlowSpace L m T K vK ε α κ (j + 1), E ≠ 0 := by
  have hf := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hf₀ : Fact (∀ g : ActivityLeg (L ^ (j + 1) * (L ^ m * (L * chamberFlowSide L m T K (j + 1))))
      (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (Real.exp_pos _)
  let E₀ : chamberRealSingleActivitySpace (L ^ (j + 1))
      (L ^ m * (L * chamberFlowSide L m T K (j + 1))) (L ^ m) (L * chamberFlowSide L m T K (j + 1))
      (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) :=
    ⟨_, one_mem_chamberRealSingleActivitySpace hL.pow hL.pow⟩
  refine ⟨chamberRealSingleActivitySpace.castSide rfl (by ring) rfl rfl E₀, fun h0 ↦ ?_⟩
  have h1 : E₀ = 0 := (LinearIsometryEquiv.map_eq_zero_iff _).1 h0
  have hz := zero_mem_gaugeDomain_chamber (n := L ^ (j + 1))
    (N := L ^ m * (L * chamberFlowSide L m T K (j + 1))) (M := L ^ m)
    (R₀ := (L : ℝ) * ((L ^ m : ℕ) : ℝ)) (θ := α) (ε := ε)
    (Real.exp_pos (-depthLogCharge L vK (K - (j + 1))))
  have h2 := congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val h1)) ∅) ⟨0, hz⟩
  have h3 : (1 : ExteriorAlgebra ℂ _) = 0 := h2
  simpa using congrArg ExteriorAlgebra.algebraMapInv h3

end Nonzero

end AbelianGauge
