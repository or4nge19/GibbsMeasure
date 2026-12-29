/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegFirstRowsPhoton
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegMarkRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegMarkMixed
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceProjectedScalarBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTransferStopData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalStopConditionsUniform
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopSmallnessScales
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStopScales
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeComplexMarks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCopySeparation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonWeakenedBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldJoinBridges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldLeafData

/-!
# The leg rows of the stop at the leaf's data

The join of the reference frame (QED-TWIN r12/r13, premises.md) names, as its premise N3, the leg
rows of the stop's leg substitution: the first line of eq:interacting-leg-first with its weighted
form (`B_hleg`, `B_hfix`) and, for every pair of mark derivatives of the leg map, the three row
majorants (`B_hmaj`, `B_hmaj'`, `B_hmajM`) of prop:interacting-local-insertions (QED3.tex 31a47c5
l.17494-17508, proof l.17610-17660). This file proves N3 at the leaf's data, in the frame's `let`
form.

* `AbelianGauge.disjoint_neighbourhoods_of_admittedPlacement`: the enlarged probe sets `P_c⁺` of
  two distinct cell copies are disjoint once `2 (M + 1) < ℓ_*/(8L) - 1` (with its witness).
* `AbelianGauge.exists_chargeCeiling_stopLegRows_ceilings_leafData`: the further closed
  conditions of the leg rows below one charge ceiling (the charge ceilings of the
  majorants, the separation of the enlarged sets, the torus equation), with its joint
  witness at a leaf datum.
* `AbelianGauge.exists_stopLegRows_chamberPhotonField_joinedPack`: the leg rows and the three
  majorants in the frame's form under one joined pack of constants.
* `AbelianGauge.stopLegRows_leafData`: the premise N3 at the leaf's data, a THEOREM, and
  `AbelianGauge.stopLegRows_leafData_hypotheses_witness`.

## References

* QED3.tex 31a47c5: l.13338-13342, l.13484-13491, l.14838, l.17242-17255, l.17279-17281,
  l.17350-17352, l.17457-17459, l.17494-17508, l.17543-17551, l.17610-17660, l.17919-17935,
  l.18553-18555.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCochain EuclideanSpace
open scoped Real ContDiff

universe u v

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

/-- **The enlarged probe sets of two distinct cell copies are disjoint** (QED3.tex 31a47c5
l.17242-17251 and l.17279-17281, `d_sep ≥ ℓ_*/(8L) - 1`, with the enlargement
`P_B⁺ = {y : d(y, P_B) ≤ M + 1}` of l.17350-17352), a THEOREM: for the data of
`div_sub_one_le_setTorusSupDist_of_admittedPlacement` (the fine torus `(ℤ/tN₁)³ = (ℤ/Lp)³`, the
copies `ĉ_c = κ₀ S_c` of the reference cells at an admitted placement, cells `c ≠ c'` of
`{0, …, 2L - 1}³`), the unit blocks `Q_c`, `Q_{c'}` of the endpoints of their supporting bonds and
`2 (M + 1) < N₁/(8L) - 1`, the `(M + 1)`-neighbourhoods `P_c⁺`, `P_{c'}⁺` are disjoint. This is
the disjointness premise of `exists_referenceTail_hmajM_stopLegMap_chamberPhotonField` at the
frame's sets. Proof: a common unit site puts a block of `Q_c` and one of `Q_{c'}` within
`2 (M + 1)` (`ZMod.torusSupDist_triangle`), against the separation of the nonzero copies
(`div_sub_one_le_setTorusSupDist_of_admittedPlacement`); a zero copy has no blocks. -/
theorem disjoint_neighbourhoods_of_admittedPlacement {L p t N₁ M : ℕ} [NeZero t] [NeZero N₁]
    (hnp : t * N₁ = L * p) (hL : 0 < L) {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    {κ₀ : ℝ} (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (t * N₁)) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = κ₀ * periodizedSource (fun _ ↦ t * N₁) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    {c c' : Fin 3 → ℕ} (hc : ∀ μ, c μ < 2 * L) (hc' : ∀ μ, c' μ < 2 * L) (hcc : c ≠ c')
    (hsep : 2 * ((M : ℝ) + 1) < (N₁ : ℝ) / (8 * L) - 1)
    (Qc Qc' Pc Pc' : Finset (Fin 3 → ZMod N₁))
    (hQc : Qc = ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
      ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁))
    (hQc' : Qc' = ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
      ∃ μ, ĉ c' ⟨x, μ⟩ ≠ 0 ∨ ĉ c' ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁))
    (hPc : Pc = (univ : Finset (Fin 3 → ZMod N₁)).filter fun y ↦
      ∃ b ∈ Qc, ZMod.torusSupDist y b ≤ M + 1)
    (hPc' : Pc' = (univ : Finset (Fin 3 → ZMod N₁)).filter fun y ↦
      ∃ b ∈ Qc', ZMod.torusSupDist y b ≤ M + 1) :
    Disjoint Pc Pc' := by
  subst hPc hPc'
  refine disjoint_left.2 fun y hy hy' ↦ ?_
  obtain ⟨b, hb, hyb⟩ := (mem_filter.1 hy).2
  obtain ⟨b', hb', hyb'⟩ := (mem_filter.1 hy').2
  have hne : ∀ c₁ : Fin 3 → ℕ, ∀ b₁ ∈ ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
      ∃ μ, ĉ c₁ ⟨x, μ⟩ ≠ 0 ∨ ĉ c₁ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁),
      ĉ c₁ ≠ 0 := by
    intro c₁ b₁ hb₁ h0
    obtain ⟨x, hx, -⟩ := mem_image.1 hb₁
    obtain ⟨μ, h1 | h1⟩ := (mem_filter.1 hx).2
    · exact h1 (congrFun h0 _)
    · exact h1 (congrFun h0 _)
  rw [hQc] at hb
  rw [hQc'] at hb'
  have hd := div_sub_one_le_setTorusSupDist_of_admittedPlacement hnp hL hη hη1 hr hβz v hadm ĉ
    hĉ hc hc' hcc (hne c b hb) (hne c' b' hb')
  have h1 := ZMod.setTorusSupDist_le hb hb'
  have h2 := ZMod.torusSupDist_triangle b y b'
  rw [ZMod.torusSupDist_comm b y] at h2
  have h3 : ZMod.torusSupDist b b' ≤ 2 * (M + 1) := by omega
  have h4 : ((ZMod.torusSupDist b b' : ℕ) : ℝ) ≤ 2 * ((M : ℝ) + 1) := by exact_mod_cast h3
  have h5 := (Nat.cast_le (α := ℝ)).2 h1
  linarith

/-- **Witness at two nonzero cell copies** for `disjoint_neighbourhoods_of_admittedPlacement`:
for odd `L ≥ 5` and every stop level `k`, at the data of
`exists_componentBound_admittedPlacement_witness` (the smooth bump source, an admitted placement,
the copies `ĉ_c = e⁻¹ L^{-k/2} S_c` on the stop torus `(ℤ/L^k N')³`, `N' = L L^m ℓ_k`, two distinct
cells whose copies are nonzero, and `3 L^m ≤ N'/(8L) - 1`), every hypothesis of the statement
holds at `M = L^m` (the separation `2 (L^m + 1) < N'/(8L) - 1` from `L^m > 4L ≥ 20`). -/
theorem disjoint_neighbourhoods_of_admittedPlacement_witness {L : ℕ} [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (k : ℕ) :
    ∃ (m T K p : ℕ) (η r : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace) (κ₀ : ℝ)
      (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m T K k)))) (Fin 3) → ℝ) (c c' : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ r ∧
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) ∧
      (∀ c l, ĉ c l = κ₀ * periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m *
        chamberFlowSide L m T K k))) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l)) ∧
      (∀ μ, c μ < 2 * L) ∧ (∀ μ, c' μ < 2 * L) ∧ c ≠ c' ∧ ĉ c ≠ 0 ∧ ĉ c' ≠ 0 ∧
      2 * (((L ^ m : ℕ) : ℝ) + 1) <
        ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 := by
  obtain ⟨_, _, -, -, m, T, K, -, -, h4, -, -, _, _, _, -, β, z, η, r, _, hη, hη1, hr, -, -, hβz,
    -, -, p, v, hp, hadm, F, hF, _, _, e, _, -, -, -, -, -, -, -, -, ĉ, _, S, hĉ, -, -, hSF, hS2,
    h3, hSne⟩ := exists_componentBound_admittedPlacement_witness hL hL5 k 0 0 1 0 one_pos
  obtain ⟨c, c', hcc, rfl⟩ := Finset.card_eq_two.1 hS2
  have hcS : c ∈ ({c, c'} : Finset (Fin 3 → ℕ)) := Finset.mem_insert_self _ _
  have hc'S : c' ∈ ({c, c'} : Finset (Fin 3 → ℕ)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h21 : 21 ≤ L ^ m := by omega
  have hLm : (21 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := by exact_mod_cast h21
  refine ⟨m, T, K, p, η, r, β, z, v, e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹, ĉ, c, c', hp, hη, hη1, hr,
    hβz, hadm, hĉ, hF c (hSF hcS), hF c' (hSF hc'S), hcc, hSne c hcS, hSne c' hc'S, ?_⟩
  linarith

/-- **The further closed conditions of the stop's leg rows at the leaf's data** (QED3.tex 31a47c5
prop:interacting-local-insertions l.17494-17508 with the charge ceiling of the long-pair transport
l.17631-17642, the separation of distinct cells eq:interacting-probe-separation l.17279-17281 and
the enlargement `P_B⁺` of l.17350-17352, at the stop of eq:rgfl-reference-stop l.13484-13491 and
the data of eq:rgfl-physical-scales l.13338-13342), a THEOREM: no premise is another statement's
conclusion. For odd `L ≥ 13` and every `c_δ > 0`, eventually in `m`, for every `0 < m̄ ≤ 1` there
is a ceiling `e₀ > 0` such that at the leaf's data (the charge `e ≤ e₀`, `v_K = -log(e √h)`, the
reference side `T_r + 1 = m + i_0`, `L ℓ = L^{T_r + ⌊log_L m̄⁻¹⌋}`, the cutoff
`K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`, the stop `k = k₀ + 1` and its charge `e_* = q_k = e^{-v̂_{K-k}}`):
`e_*^{3ε̄} ≤ c_δ`, `12 s_c e_*^{3ε̄} ≤ L^k` at the window `s_c = L^k L^m`, the separation
`2 L^m + 2 < N'/(8L) - 1` of the enlarged probe sets on the stop torus `N' = L L^m ℓ_k`, and the
torus equation `L^k N' = L (ℓ L^N)`. These are the hypotheses of
`exists_stopLegRows_chamberPhotonField_joinedPack` at the stop that
`exists_chargeCeiling_stopLegMap_conditions_leafData` does not state. Proof: the ceiling of
`exists_chargeCeiling_leafData_regime` and `e √h ≤ (min c_δ (12 L^m)⁻¹)^{1/(3ε̄)}`, with
`e_* ≤ e √h`; `N' ≥ L^m v̂²` (`stopLevel_scales_of_three_le`) with `v_K² > 31 L + 16` and
`L^m ≥ 8`; the torus equation from the stop side `N' = L^{T_r + s_*}`. -/
theorem exists_chargeCeiling_stopLegRows_ceilings_leafData {L : ℕ} [NeZero L] (hL : Odd L)
    (hL13 : 13 ≤ L) (cδ : ℝ) (hcδ : 0 < cδ) :
    ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (vK : ℝ) (Tr N K ℓ : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK →
    ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
    q (k₀ + 1) ^ (3 * orderedEpsilon) ≤ cδ ∧
    12 * ((L ^ (k₀ + 1) * L ^ m : ℕ) : ℝ) * q (k₀ + 1) ^ (3 * orderedEpsilon) ≤
      ((L ^ (k₀ + 1) : ℕ) : ℝ) ∧
    2 * ((L ^ m : ℕ) : ℝ) + 2 <
      ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) / (8 * L) - 1 ∧
    L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) = L * (ℓ * L ^ N) := by
  have hL1 : 1 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have h3ε : (0 : ℝ) < 3 * orderedEpsilon := by norm_num [orderedEpsilon]
  filter_upwards [eventually_ge_atTop 3] with m hm3
  intro mbar hmbar _
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  have hLm8 : 8 ≤ L ^ m :=
    le_trans (by norm_num)
      (le_trans (Nat.pow_le_pow_left hL2 3) (Nat.pow_le_pow_right (by omega) hm3))
  have hLm0 : (0 : ℝ) < 12 * ((L ^ m : ℕ) : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) hLm8))
  have hd0 : 0 < min cδ (1 / (12 * ((L ^ m : ℕ) : ℝ))) := lt_min hcδ (one_div_pos.2 hLm0)
  have hdd : 0 < (min cδ (1 / (12 * ((L ^ m : ℕ) : ℝ)))) ^ (3 * orderedEpsilon)⁻¹ :=
    Real.rpow_pos_of_pos hd0 _
  refine ⟨min (eb / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ))
    ((min cδ (1 / (12 * ((L ^ m : ℕ) : ℝ)))) ^ (3 * orderedEpsilon)⁻¹ /
      √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)), lt_min (div_pos heb hsh) (div_pos hdd hsh), ?_⟩
  intro e he he₀ vK Tr N K ℓ hvK hTr hℓ hKN hK3 k₀ hk₀ q hq
  have heb' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ eb :=
    (le_div_iff₀ hsh).1 (he₀.trans (min_le_left _ _))
  have hdd' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤
      (min cδ (1 / (12 * ((L ^ m : ℕ) : ℝ)))) ^ (3 * orderedEpsilon)⁻¹ :=
    (le_div_iff₀ hsh).1 (he₀.trans (min_le_right _ _))
  obtain ⟨hv15, hscale, h31, hT0, hsK, -, hexp⟩ := R mbar e vK Tr K hmbar he heb' hvK hTr hK3
  have hvK0 : 0 < vK := by linarith only [hv15]
  have hvK1 : 1 ≤ vK := by linarith only [hv15]
  obtain ⟨-, hkK, -, -⟩ := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT0 hsK
  obtain ⟨-, -, -, ⟨hKs, hN, -, hNv, -⟩, -⟩ :=
    stopLevel_scales_of_three_le hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  rw [← hk₀] at hkK hKs hN hNv
  have hq0 : 0 < q (k₀ + 1) := by
    rw [hq]
    exact Real.exp_pos _
  have hqe : q (k₀ + 1) ≤ e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hq]
    exact hexp _
  have hq3 : q (k₀ + 1) ^ (3 * orderedEpsilon) ≤ min cδ (1 / (12 * ((L ^ m : ℕ) : ℝ))) :=
    calc q (k₀ + 1) ^ (3 * orderedEpsilon)
        ≤ ((min cδ (1 / (12 * ((L ^ m : ℕ) : ℝ)))) ^ (3 * orderedEpsilon)⁻¹) ^
            (3 * orderedEpsilon) := Real.rpow_le_rpow hq0.le (hqe.trans hdd') h3ε.le
      _ = min cδ (1 / (12 * ((L ^ m : ℕ) : ℝ))) := Real.rpow_inv_rpow hd0.le h3ε.ne'
  refine ⟨hq3.trans (min_le_left _ _), ?_, ?_, ?_⟩
  · have h2 := hq3.trans (min_le_right _ _)
    rw [le_div_iff₀ hLm0] at h2
    have hLk0 : (0 : ℝ) ≤ ((L ^ (k₀ + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 12 * ((L ^ (k₀ + 1) * L ^ m : ℕ) : ℝ) * q (k₀ + 1) ^ (3 * orderedEpsilon)
        = ((L ^ (k₀ + 1) : ℕ) : ℝ) *
            (q (k₀ + 1) ^ (3 * orderedEpsilon) * (12 * ((L ^ m : ℕ) : ℝ))) := by
          push_cast
          ring
      _ ≤ ((L ^ (k₀ + 1) : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 hLk0
      _ = ((L ^ (k₀ + 1) : ℕ) : ℝ) := mul_one _
  · have hA : (8 : ℝ) ≤ (L : ℝ) ^ m := by exact_mod_cast hLm8
    have hv : vK ≤ depthLogCharge L vK (K - (k₀ + 1)) := le_depthLogCharge hL1.le _
    have hv2 : vK ^ 2 ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ 2 :=
      pow_le_pow_left₀ hvK0.le hv 2
    have hP : (L : ℝ) ^ m * (31 * L + 16) ≤
        (L : ℝ) ^ m * depthLogCharge L vK (K - (k₀ + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hv2, h31]) (by positivity)
    have hLA : (L : ℝ) * 8 ≤ (L : ℝ) * (L : ℝ) ^ m := mul_le_mul_of_nonneg_left hA hL0.le
    have h8 : (0 : ℝ) < 8 * L := by linarith only [hL0]
    rw [Nat.cast_pow, lt_sub_iff_add_lt, lt_div_iff₀ h8]
    linarith only [hNv, hP, hLA, hA, hL0]
  · rw [hN, ← pow_add, ← mul_assoc, hℓ, ← pow_add]
    congr 1
    omega

/-- **Joint witness at a leaf datum** for `exists_chargeCeiling_stopLegRows_ceilings_leafData`
(ruling 452): at `L = 13`, `c_δ = 1/4`, `m̄ = 1/2` and a block exponent `m ≥ 2` of the statement's
`eventually`, the leaf datum of `exists_leafData_probeBall_witness` below the statement's ceiling
(a charge `e > 0`, `v_K = -log(e√h)`, the reference side, the spacing, the cutoff `K ≥ 3` and the
stop `k₀ + 1 = k_*`) meets every premise together, and the four conclusions hold there at
`q_i = e^{-v̂_{K-i}}`. The regime-dependent premises (the charge below the ceiling, the stop
level) are the ones the probe witness realises; `L = 13` is the least side the statement admits,
not the leaf's side (the leaf's flow condition gives `L ≥ 4^8`). -/
theorem exists_chargeCeiling_stopLegRows_ceilings_leafData_witness :
    ∃ (m : ℕ) (e vK : ℝ) (Tr N K ℓ k₀ : ℕ), 0 < e ∧
      vK = -Real.log (e * √(13 ^ (Int.log 13 (1 / 2 : ℝ)⁻¹).toNat : ℕ)) ∧
      Tr + 1 = m + depthSizeExp 13 2 vK 0 ∧
      13 * ℓ = 13 ^ (Tr + (Int.log 13 (1 / 2 : ℝ)⁻¹).toNat) ∧
      K = N + (Int.log 13 (1 / 2 : ℝ)⁻¹).toNat ∧ 3 ≤ K ∧ k₀ + 1 = stopLevel 13 m 2 Tr K vK ∧
      Real.exp (-depthLogCharge 13 vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) ≤ 1 / 4 ∧
      12 * ((13 ^ (k₀ + 1) * 13 ^ m : ℕ) : ℝ) *
          Real.exp (-depthLogCharge 13 vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) ≤
        ((13 ^ (k₀ + 1) : ℕ) : ℝ) ∧
      2 * ((13 ^ m : ℕ) : ℝ) + 2 <
        ((13 * (13 ^ m * chamberFlowSide 13 m Tr K (k₀ + 1)) : ℕ) : ℝ) / (8 * ((13 : ℕ) : ℝ)) -
          1 ∧
      13 ^ (k₀ + 1) * (13 * (13 ^ m * chamberFlowSide 13 m Tr K (k₀ + 1))) =
        13 * (ℓ * 13 ^ N) := by
  obtain ⟨m, hm, hm2⟩ := ((exists_chargeCeiling_stopLegRows_ceilings_leafData (L := 13) ⟨6, rfl⟩
    le_rfl (1 / 4) (by norm_num)).and (eventually_ge_atTop 2)).exists
  obtain ⟨e₀, he₀, H⟩ := hm (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨_, _, -, -, -, -, -, -, e, vK, Tr, N, K, ℓ, k₀, _, he, hee, hvK, hTr, hℓ, hK, hK3, hk₀,
    -⟩ := exists_leafData_probeBall_witness (L := 13) le_rfl hm2 (mbar := 1 / 2) (by norm_num) he₀
  exact ⟨m, e, vK, Tr, N, K, ℓ, k₀, he, hvK, hTr, hℓ, hK, hK3, hk₀,
    H e he hee vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀
      (fun i ↦ Real.exp (-depthLogCharge 13 vK (K - i))) fun _ ↦ rfl⟩

/-- WEAKER THAN THE PRINT, said first: as
`exists_sum_norm_repr_stopLegMap_chamberPhotonField_le`,
`exists_referenceTail_hmaj_stopLegMap_chamberPhotonField` and
`exists_referenceTail_hmajM_stopLegMap_chamberPhotonField` (one pack of constants `𝒮`, `C_L`,
`C_D`, `γ₀`, `M₀`, `c_δ` existential after `ρ` and `α`, joined by monotonicity from the packs of
the three statements, not the calibrated `C^F`, `γ^F`; the kernel clause of the photon constants
a hypothesis; the fourth stop condition with `≤`; the charge ceilings `e_*^{1-ε} ≤ 2 c_δ`,
`e_*^{3ε} ≤ c_δ`, `12 s_c e_*^{3ε} ≤ L^k`; the Hölder window is the carrier's window; the leg
positions, the sets `P_c⁺` with their reach and disjointness, and `|ĉ_c| ≤ M_c` with
`ε_c, ε_{c'} ≥ L^k |q| M_c` are hypotheses).
**The leg rows of the stop in the frame's form** (QED3.tex 31a47c5 prop:interacting-local-insertions
l.17494-17503, barred and unbarred legs l.17506, proof l.17610-17660, the weighted row
l.17619-17629 with `h_L ≥ 6 C_L (24/γ)³`; the base of eq:terminal-common-gauge l.14871-14875; the
radius `t_x < t_x^+ = e_*^{3ε}/(√h C_β)`, l.17919-17935): on the torus `(ℤ/L^k N')³`, for a set
`Ω` of fields with `|curl A| ≤ P`, the substitution `Hf x t` at
`B = H_k^ph(A + c_θ(θ)) + 𝒞(t) + A_χ`, positions `pos` of the activity legs, polymer data `𝒳`,
`supp`, `e_X` with `e_X(j) ≤ d(pos_o, π'(j))` on the supports (`B_heX`) and sets `P_c⁺`: the rows
`B_hleg` and `B_hfix` of the frame and, for every pair `gF`, `GF` tied to the leg map by `B_hF`,
`B_hF'`, `B_hG'`, the majorants `B_hmaj`, `B_hmaj'` (at `ε_c`, `ε_{c'}`) and `B_hmajM` at the
rate `γ_r ≤ γ₀`, on the polymer supports. Proof: the three statements at the joined constants,
the smallness passed from the joined `𝒮` to each (`two_mul_mul_sq_mul_le_of_le`). -/
theorem exists_stopLegRows_chamberPhotonField_joinedPack {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ CL : ℝ, 0 ≤ CL ∧ ∃ CD : ℝ, 1 ≤ CD ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧
      ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧ cδ ≤ 1 / 4 ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T] (hT : T = L ^ k * N'),
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        [DecidableEq σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → es ^ (3 * ε) ≤ cδ →
      12 * (sc : ℝ) * es ^ (3 * ε) ≤ ((L ^ k : ℕ) : ℝ) → tx < es ^ (3 * ε) / (√h * Cβ) →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N' P) →
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ),
        Hf x t = ExteriorAlgebra.pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α
            (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α
            (-(chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))))) →
      ∀ posL : ActivityLeg T sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N',
      (∀ (a : ChamberSite T × (Fin 2 ⊕ Fin 2)) o,
        posL (Sum.inl a) o = torusBlockIndex (L ^ k) N' (siteCast hT a.1.1)) →
      (∀ r : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ o,
          posL (Sum.inr r) o = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1)) →
      (∀ r : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k →
          posL (Sum.inr r) 0 = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.1.1) ∧
            posL (Sum.inr r) 1 = torusBlockIndex (L ^ k) N' (siteCast hT r.1.1.2.1)) →
      ∀ (Pg : Type v) (𝒳 : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Finset Pg)
        (supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg →
          Finset (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (eX : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → Pg →
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℕ),
      (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ o j,
        (eX x X j : ℝ) ≤ ZMod.torusSupDist (posL (ofLex i).1 o) (ofLex j).1.1) →
      ∀ Mc : ℝ, (∀ c l, |ĉ c l| ≤ Mc) →
      ∀ (Pz : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ →
        Finset (Fin 3 → ZMod N')),
      (∀ x ∈ Ω, ∀ c l, ĉ c l ≠ 0 → ∀ z', L ^ k * ZMod.torusSupDist
        (torusBlockIndex (L ^ k) N' (siteCast hT l.site)) z' ≤ sc + L ^ k → z' ∈ Pz x c) →
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → Disjoint (Pz x c) (Pz x c')) →
      ∀ M CH εc εc' γr ϑ₀ hLc : ℝ, 1 ≤ M → (sc : ℝ) ≤ M * (L : ℝ) ^ k → 203 * M * CD ^ 2 ≤ CH →
      (L : ℝ) ^ k * |q| * Mc ≤ εc → (L : ℝ) ^ k * |q| * Mc ≤ εc' → 0 < γr → γr ≤ γ₀ →
      0 ≤ ϑ₀ → ϑ₀ ≤ γr / 2 → 6 * CL * (24 / γr) ^ 3 ≤ hLc →
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
        ∑ j, ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (Hf x t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ *
            Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
      (∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (Hf x t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ *
            Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γr / 4 * eX x X j)) * hLc) ∧
      ∀ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (GF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → σ → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
        ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update (Function.update t c' w) c z)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          (t c)) →
      (∀ x ∈ Ω, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update t c w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c)) →
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ i j,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (GF x c c' t
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          (t c')) →
      (∀ x ∈ Ω, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
        ∀ y' : Fin 3 → ZMod N', ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (gF x c t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        CH * εc * ∑ o, ∑ z ∈ Pz x c,
          Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
            Real.exp (-(γr * (ZMod.torusSupDist z y' : ℝ)))) ∧
      (∀ x ∈ Ω, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
        ∀ y' : Fin 3 → ZMod N', ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (gF x c t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        CH * εc' * ∑ o, ∑ z ∈ Pz x c,
          Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
            Real.exp (-(γr * (ZMod.torusSupDist z y' : ℝ)))) ∧
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) → ∀ X ∈ 𝒳 x,
        ∀ i ∈ supp x X, ∀ y' : Fin 3 → ZMod N', ∑ j ∈ univ.filter
          (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
        ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
          (GF x c c' t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
        CH ^ 2 * εc * εc' * ∑ o, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c',
          (Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z : ℝ))) *
              Real.exp (-(γr * (ZMod.torusSupDist z z' : ℝ))) *
              Real.exp (-(γr * (ZMod.torusSupDist z' y' : ℝ))) +
            Real.exp (-(γr * (ZMod.torusSupDist (posL (ofLex i).1 o) z' : ℝ))) *
              Real.exp (-(γr * (ZMod.torusSupDist z' z : ℝ))) *
              Real.exp (-(γr * (ZMod.torusSupDist z y' : ℝ))))) := by
  obtain ⟨𝒮₁, h𝒮₁, CL, hCL, γ₁, hγ₁, hγ₁1, M₁, c₁, hc₁, hc₁4, H1⟩ :=
    exists_sum_norm_repr_stopLegMap_chamberPhotonField_le.{u, v} hρ hρ1 hα0 hα1
  obtain ⟨𝒮₂, h𝒮₂, CD₂, hCD₂, γ₂, hγ₂, hγ₂1, M₂, c₂, hc₂, hc₂4, H2⟩ :=
    exists_referenceTail_hmaj_stopLegMap_chamberPhotonField.{u} hρ hρ1 hα0 hα1
  obtain ⟨𝒮₃, h𝒮₃, CD₃, hCD₃, γ₃, hγ₃, hγ₃1, M₃, c₃, hc₃, hc₃4, H3⟩ :=
    exists_referenceTail_hmajM_stopLegMap_chamberPhotonField.{u} hρ hρ1 hα0 hα1
  refine ⟨max 𝒮₁ (max 𝒮₂ 𝒮₃), le_max_of_le_left h𝒮₁, CL, hCL, max CD₂ CD₃,
    le_max_of_le_left hCD₂, min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃),
    (min_le_left _ _).trans hγ₁1, max M₁ (max M₂ M₃), min c₁ (min c₂ c₃),
    lt_min hc₁ (lt_min hc₂ hc₃), (min_le_left _ _).trans hc₁4, ?_⟩
  intro CP γP hCP hγP hP CF γF L _ hLo hL1 k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd
    hodd hN3 h4 hM q P αχ _ _ σ _ _ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0
    hs₄ hecδ hes3 h12 htx cθ Ω hΩ Hf hHf posL hpos₁ hposs hposl Pg 𝒳 supp eX heX Mc hMc Pz hPz
    hPzd M CH εc εc' γr ϑ₀ hLc hM1 hMsc hCH hεc hεc' hγr0 hγr hϑ0 hϑ hLc'
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hg : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_nonneg (inv_nonneg.2 (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1'.le)))
      (div_nonneg (by norm_num) hμm0.le)
  have hx : 0 ≤ es ^ (2 * ε) := Real.rpow_nonneg hes0.le _
  have hcond₁ := two_mul_mul_sq_mul_le_of_le hg hx h𝒮₁ (le_max_left _ _) hcond
  have hcond₂ := two_mul_mul_sq_mul_le_of_le hg hx h𝒮₂
    ((le_max_left _ _).trans (le_max_right _ _)) hcond
  have hcond₃ := two_mul_mul_sq_mul_le_of_le hg hx h𝒮₃
    ((le_max_right _ _).trans (le_max_right _ _)) hcond
  have hLk0 : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM₁ : M₁ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hLk0).trans hM
  have hM₂ : M₂ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hLk0).trans hM
  have hM₃ : M₃ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hLk0).trans hM
  have he₁ : es ^ (1 - ε) ≤ 2 * c₁ :=
    hecδ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have he₂ : es ^ (1 - ε) ≤ 2 * c₂ :=
    hecδ.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by norm_num))
  have he₃ : es ^ (1 - ε) ≤ 2 * c₃ :=
    hecδ.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (by norm_num))
  have h3₁ : es ^ (3 * ε) ≤ c₁ := hes3.trans (min_le_left _ _)
  have h3₂ : es ^ (3 * ε) ≤ c₂ := hes3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3₃ : es ^ (3 * ε) ≤ c₃ := hes3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h3sc : 3 * (sc : ℝ) * es ^ (3 * ε) ≤ ((L ^ k : ℕ) : ℝ) := by
    have h0 : 0 ≤ (sc : ℝ) * es ^ (3 * ε) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hes0.le _)
    linarith
  have hγ1r : γr ≤ γ₁ := hγr.trans (min_le_left _ _)
  have hγ2r : γr ≤ γ₂ := hγr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ3r : γr ≤ γ₃ := hγr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hM0 : (0 : ℝ) ≤ 203 * M := by linarith
  have hCH₂ : 203 * M * CD₂ ^ 2 ≤ CH :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_left CD₂ CD₃) 2)
      hM0).trans hCH
  have hCH₃ : 203 * M * CD₃ ^ 2 ≤ CH :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_right CD₂ CD₃) 2)
      hM0).trans hCH
  have H1' := (H1 hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd
    hN3 h4 hM₁ q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond₁ hP0 hs₄ he₁ h3₁
    h3sc htx cθ Ω hΩ Hf hHf posL hpos₁ hposs hposl).2 Pg 𝒳 supp eX heX γr ϑ₀ hLc hγr0 hγ1r hϑ0
    hϑ hLc'
  refine ⟨H1'.1, H1'.2, fun gF GF hF hF' hG' ↦ ⟨fun x hx c t ht X _ i _ y' ↦ ?_,
    fun x hx c t ht X _ i _ y' ↦ ?_, fun x hx c c' hcc t ht X _ i _ y' ↦ ?_⟩⟩
  · exact H2 hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4
      hM₂ q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond₂ hP0 hs₄ he₂ h3₂ h12
      htx cθ Ω hΩ Hf hHf gF hF' Mc hMc Pz hPz posL hpos₁ hposs hposl M CH εc γr hM1 hMsc hCH₂
      hεc hγr0.le hγ2r x hx c t ht i y'
  · exact H2 hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4
      hM₂ q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond₂ hP0 hs₄ he₂ h3₂ h12
      htx cθ Ω hΩ Hf hHf gF hF' Mc hMc Pz hPz posL hpos₁ hposs hposl M CH εc' γr hM1 hMsc hCH₂
      hεc' hγr0.le hγ2r x hx c t ht i y'
  · exact H3 hCP hγP hP CF γF L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd hN3 h4
      hM₃ q P αχ σ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond₃ hP0 hs₄ he₃ h3₃ h12
      htx cθ Ω hΩ Hf hHf gF hF GF hG' Mc hMc Pz hPz hPzd posL hpos₁ hposs hposl M CH εc εc' γr
      hM1 hMsc hCH₃ hεc hεc' hγr0.le hγ3r x hx c c' hcc t ht i y'

open Classical in
/-- WEAKER THAN THE PRINT, said first: the inputs carry the said-first items of
`exists_stopLegRows_chamberPhotonField_joinedPack` and of
`exists_chargeCeiling_stopLegMap_conditions_leafData`; the smoothness of the admitted probes is
a hypothesis `hβ` of the statement (the frame's data binders bound only the support and the
first and second derivatives of `β p`; the join takes the smoothness as its own binder).
**The leg rows of the stop at the leaf's data: the join's named premise N3, in the frame's `let`
form** (QED-TWIN r12/r13 premises.md N3; QED3.tex 31a47c5 prop:interacting-local-insertions
l.17494-17503, l.17506, proof l.17610-17660, at the stop of eq:rgfl-reference-stop
l.13484-13491 and the marks l.17919-17935), a THEOREM: eventually in `C^F₀ → ∞` and
`γ^F₀ → 0⁺`, for every odd `L` with the flow parameter condition and every block basis,
eventually in `m`, at every leaf datum below one charge ceiling and from the cutoff `N ≥ 3`, with
the frame's `let` objects (the leg map `Hf`, the probe sets `Q`, `P⁺`, `X⁺`, the positions `pos`,
`C_H = legDerivConst M C^F`, `h_L = 6 𝒮(C^F, γ^F)`, `ε_c = ε_{c'} = √h C_β`, `ϑ₀`): `B_hleg`,
`B_hfix` on the polydisc of radius `t_x/2`, and the three row majorants for every pair `gF`, `GF`
tied to the leg map by `B_hF`, `B_hF'`, `B_hG'`. The compact form of QED-TWIN r13 is
`(stopLegRows_iff_compact adm β).1` of this statement (ReferenceStopFieldJoinPremises, branch
qed-twin-r13; a join line owed where both branches meet). Proof:
`exists_stopLegRows_chamberPhotonField_joinedPack` at the stop (`α = 399/400`, `μ₋ = μ = L^k μ̂_K`,
the window `s_c = L^k L^m`, `e_* = q_k`, `ε = ε̄`, the radius `t_x/2`), the photon constants
(`exists_photonConstants`, at `L = 3`: its kernel clause is uniform in the side),
`C^F₀ ≥ max(C_L, C_D)` and `γ^F₀ < min(1, 2γ₀)` (so `C^F = 3 𝒮(C^F₀, γ^F₀) ≥ C^F₀`,
`h_L ≥ 6 C_L (24/γ^F)³`, `C_H ≥ 203 M C_D²`, `γ^F ≤ γ₀`; these constants depend on `ρ` and `α`
only, so `C^F₀` and `γ^F₀` are chosen before `L`, as the frame's head does), the closed
conditions `exists_chargeCeiling_stopLegMap_conditions_leafData` (QED-TWIN r11) and
`exists_chargeCeiling_stopLegRows_ceilings_leafData`, the mark bound
`M_c = C_β/(e L^k)` from the stop clause, the reach (`reach_of_admittedPlacement`), the
disjointness of the enlarged sets (`disjoint_neighbourhoods_of_admittedPlacement`) and the
positions over the polymers (`chamberLegPosition_mem_polymerUnitNeighbourhood`). -/
theorem stopLegRows_leafData {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν)) :
    ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
    ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
      ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
        (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
            (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
              (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
            (LatticeLink.equivCubicalCell l)) →
      ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      let k : ℕ := k₀ + 1
      let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
      let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
      let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
          (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
      let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ := fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦ θ l.dir /
          (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
          ℕ) : ℝ))
      let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
      let γF : ℝ := γF₀ / 2
      let M : ℝ := ((L ^ m : ℕ) : ℝ)
      let hLc : ℝ := 6 * responseScaleConst CFc γF
      let CH : ℝ := legDerivConst M CFc
      let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
      let εc : ℝ := √h * Cβ
      let εc' : ℝ := √h * Cβ
      let bM := Pi.basisFun ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
      let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
      let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) :=
          fun _ ↦ connectedPolymers (L * chamberFlowSide L m Tr K k)
      let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦ (ofLex j).1.1
      let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
          (ZMod.torusSupDist y y' : ℝ)
      let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
          ((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K
          k))))).filter fun y ↦ ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)))
      let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
      let Pz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun x c ↦
          (univ : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))).filter fun y ↦
          ∃ b ∈ Qz x c, ZMod.torusSupDist y b ≤ L ^ m + 1
      let Xp : (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) → Finset
          (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun X ↦
          (univ : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))).filter fun y ↦
          ∃ y', cubeIndex (L ^ m) (L * chamberFlowSide L m Tr K k) y' ∈ X ∧ ZMod.torusSupDist y y'
          ≤ 1
      let eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) →
          (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
          → ℕ := fun x X j ↦ ZMod.setTorusSupDist {π' x j} (Xp X)
      let pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
          (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Fin 2 → (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ i o ↦ (ofLex i).1.elim
          (fun a ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl a.1.1)) fun r ↦ if ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k then
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl r.1.1.1.1) else if o = 0 then torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl r.1.1.1.1) else torusBlockIndex
          (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl r.1.1.2.1)
      let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
          ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
          fun x t ↦ ExteriorAlgebra.pairMap (evalMatrix
          (meanFieldC (n := 2) (ZMod.torusCast (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k))
          (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * depthMass L mbar K) (linkPhaseC (q k)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (chamberPairQuotient L k (L ^ k * L ^ m) (q k) (399 / 400)
          (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c,
          t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
          (chamberSitePhase L k (q k) (chamberPhotonField L k
          (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k *
          (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k))))
          (chamberPairQuotient L k (L ^ k * L ^ m) (q k) (399 / 400)
          (-(chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + ∑
          c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))))
      let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
          (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → Finset
          (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) := fun _ X ↦ univ.filter fun g ↦ g ∈
          activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
          (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr
          (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
          (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
              ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp
              (-(γF / 4 * eX x X j)) * hLc) ∧
      ∀ (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
          (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ((ActivityLeg
          (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
          (GF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
              ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
              (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'),
              ∀ i j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update (Function.update t c' w) c
              z) (bM i)) j) (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
              (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j)
              (bN.repr (gF x c t (bM i)) j) (t c)) →
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
              (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
              (bN.repr (GF x c c' t (bM i)) j) (t c')) →
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀
              y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc
              * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
              (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀
              y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc'
              * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
              (-(γF * dY x z y'))) ∧
          (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈
              supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
              (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c',
              (Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp
              (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp
              (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) := by
  obtain ⟨𝒮, -, CL, -, CD, hCD, γ₀, hγ₀, -, M₀, cδ, hcδ, -, H⟩ :=
    exists_stopLegRows_chamberPhotonField_joinedPack.{0, 0} hρ hρ1 (α := 399 / 400)
      (by norm_num) (by norm_num)
  obtain ⟨CP, γP, hCP, hγP, -, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  filter_upwards [eventually_ge_atTop (max CL CD)] with CF₀ hCF₀
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (mul_pos two_pos hγ₀))] with γF₀ hγF₀
  intro L _ hLo hLfl _ _ _ _
  obtain ⟨hL8, -, hL2, -⟩ := leafData_flowParameters hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  filter_upwards [exists_chargeCeiling_stopLegMap_conditions_leafData hLo hL13 𝒮 M₀ cδ hcδ CP γP
    1 1, exists_chargeCeiling_stopLegRows_ceilings_leafData hLo hL13 cδ hcδ] with m hm hm'
  intro mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2
  obtain ⟨e₀, he₀, He⟩ := hm mbar hmbar hmbar1
  obtain ⟨e₁, he₁, He'⟩ := hm' mbar hmbar hmbar1
  refine ⟨min e₀ e₁, lt_min he₀ he₁, fun e he he₀' vK Tr ℓ _ hvK hTr hℓ ↦ ⟨3, fun N hN w hw K k₀
    hK hk₀ q hq αχ _ ĉ hĉ h Cβ hh hCβ ↦ ?_⟩⟩
  have hK3 : 3 ≤ K := by omega
  have hF : ∀ c ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)), ∀ μ, c μ < 2 * L :=
    fun c hc μ ↦ Finset.mem_range.1 (Fintype.mem_piFinset.1 hc μ)
  have R := He e he (he₀'.trans (min_le_left _ _)) vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀ q hq
    (β p) z r B hr hB (hβ p hp) hsupp hB1 hB2 w hw _ hF ĉ hĉ h Cβ hh hCβ
  have R' := He' e he (he₀'.trans (min_le_right _ _)) vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀ q hq
  have hW := R.1
  have hstop := R.2.1
  have hq0 := R.2.2.1
  have hqk1 := R.2.2.2.1
  have hh0 := R.2.2.2.2.1
  have hCβ0 := R.2.2.2.2.2.1
  have hqe := R.2.2.2.2.2.2.1
  have hqabs := R.2.2.2.2.2.2.2.1
  have hcond := R.2.2.2.2.2.2.2.2.1
  have hP0 := R.2.2.2.2.2.2.2.2.2.1
  have hs₄ := R.2.2.2.2.2.2.2.2.2.2.1
  have hecδ := R.2.2.2.2.2.2.2.2.2.2.2.1
  have htx := R.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hμ0 := R.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hμ1 := R.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hes3 := R'.1
  have h12 := R'.2.1
  have hE4 := R'.2.2.1
  have hE6 := R'.2.2.2
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hγ0 : 0 < γF₀ := hγF₀.1
  have hγ1 : γF₀ < 1 := hγF₀.2.trans_le (min_le_left _ _)
  have hγ2 : γF₀ < 2 * γ₀ := hγF₀.2.trans_le (min_le_right _ _)
  have hCD1 : CD ≤ CF₀ := (le_max_right _ _).trans hCF₀
  have hCL1 : CL ≤ CF₀ := (le_max_left _ _).trans hCF₀
  have hCF0 : 0 ≤ CF₀ := by linarith only [hCD, hCD1]
  have h24 : (1 : ℝ) ≤ (24 / γF₀) ^ 3 := one_le_pow₀ ((one_le_div hγ0).2 (by linarith only [hγ1]))
  have hCFc : CF₀ ≤ 3 * responseScaleConst CF₀ γF₀ := by
    have h1 := mul_le_mul_of_nonneg_left h24 hCF0
    rw [responseScaleConst]
    linarith only [h1, hCF0]
  have hCH : 203 * ((L ^ m : ℕ) : ℝ) * CD ^ 2 ≤
      legDerivConst ((L ^ m : ℕ) : ℝ) (3 * responseScaleConst CF₀ γF₀) := by
    rw [legDerivConst]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hCD]) (hCD1.trans hCFc) 2)
      (by positivity)
  have hLc' : 6 * CL * (24 / (γF₀ / 2)) ^ 3 ≤
      6 * responseScaleConst (3 * responseScaleConst CF₀ γF₀) (γF₀ / 2) := by
    have hX : 0 ≤ (24 / (γF₀ / 2)) ^ 3 :=
      pow_nonneg (div_nonneg (by norm_num) (half_pos hγ0).le) 3
    have h2 := mul_le_mul_of_nonneg_right (hCL1.trans hCFc) hX
    change 6 * CL * (24 / (γF₀ / 2)) ^ 3 ≤
      6 * (3 * responseScaleConst CF₀ γF₀ * (24 / (γF₀ / 2)) ^ 3)
    linarith only [h2]
  have hϑ0 : 0 ≤ min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2)
      (min (γF₀ / 2 / 8) (1 / ((L ^ m : ℕ) : ℝ))) :=
    le_min (by positivity) (le_min (div_nonneg (half_pos hγ0).le (by norm_num))
      (one_div_nonneg.2 (Nat.cast_nonneg _)))
  have hϑ : min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2)
      (min (γF₀ / 2 / 8) (1 / ((L ^ m : ℕ) : ℝ))) ≤ γF₀ / 2 / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [hγ0]))
  have hγr : γF₀ / 2 ≤ γ₀ := by linarith only [hγ2]
  have hM1 : (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))
  have hMsc : ((L ^ (k₀ + 1) * L ^ m : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) * (L : ℝ) ^ (k₀ + 1) :=
    le_of_eq (by push_cast; ring)
  have hLk : (0 : ℝ) < ((L ^ (k₀ + 1) : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos (by omega) _)
  have hεc : (L : ℝ) ^ (k₀ + 1) * |q (k₀ + 1)| * (Cβ / e / ((L ^ (k₀ + 1) : ℕ) : ℝ)) ≤
      √h * Cβ := by
    have hLk' : (L : ℝ) ^ (k₀ + 1) ≠ 0 := (pow_pos hL0 _).ne'
    rw [Nat.cast_pow, abs_of_pos hq0, div_div, mul_comm e, ← mul_div_assoc, mul_assoc,
      mul_div_mul_left _ _ hLk', div_le_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_right hqe hCβ0.le
    linarith only [h1]
  have hMc : ∀ (c : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)))
      (l : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) *
        (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3)),
      |ĉ c l| ≤ Cβ / e / ((L ^ (k₀ + 1) : ℕ) : ℝ) := by
    intro c l
    have h1 := hstop (Pi.single c 1) l
    have hs : (∑ c' : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)),
        (Pi.single c (1 : ℂ) : ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) → ℂ) c' •
          (fun l ↦ (ĉ c' l : ℂ))) l = ((ĉ c l : ℝ) : ℂ) := by
      rw [Finset.sum_apply]
      refine (Finset.sum_eq_single c (fun b _ hb ↦ ?_)
        (fun hc ↦ absurd (Finset.mem_univ c) hc)).trans ?_
      · simp [Pi.single_eq_of_ne hb]
      · simp
    rw [hs, Complex.norm_real, Real.norm_eq_abs] at h1
    have hn : ‖(Pi.single c (1 : ℂ) :
        ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) → ℂ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b ↦ by
        by_cases hb : b = c
        · subst hb
          simp
        · simp [Pi.single_eq_of_ne hb]
    rw [le_div_iff₀ hLk]
    have hCe : 0 ≤ Cβ / e := div_nonneg hCβ0.le he.le
    calc |ĉ c l| * ((L ^ (k₀ + 1) : ℕ) : ℝ) = ((L ^ (k₀ + 1) : ℕ) : ℝ) * |ĉ c l| := mul_comm _ _
      _ ≤ ‖(Pi.single c (1 : ℂ) :
          ↥(Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) → ℂ)‖ * (Cβ / e) := h1
      _ ≤ 1 * (Cβ / e) := mul_le_mul_of_nonneg_right hn hCe
      _ = Cβ / e := one_mul _
  have hsep : 2 * (((L ^ m : ℕ) : ℝ) + 1) <
      ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) / (8 * L) - 1 := by
    linarith only [hE4]
  intro k F tx pt Ωsf P CFc γF M hLc CH ϑ₀ εc εc' bM bN 𝒳 π' dY Q Qz Pz Xp eX pos Hf supp
  have hposs : ∀ r : HolderPair (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
      (L ^ (k₀ + 1) * L ^ m) × (Fin 2 ⊕ Fin 2),
      ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ (k₀ + 1) → ∀ o,
        chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (L ^ (k₀ + 1) * L ^ m)
          (Sum.inr r) o = torusBlockIndex (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (siteCast rfl r.1.1.1.1) :=
    fun r hr o ↦ by simp only [chamberLegPosition, Sum.elim_inr, ite_eq_left hr]
  have hposl : ∀ r : HolderPair (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
      (L ^ (k₀ + 1) * L ^ m) × (Fin 2 ⊕ Fin 2),
      ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ (k₀ + 1) →
        chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (L ^ (k₀ + 1) * L ^ m)
          (Sum.inr r) 0 = torusBlockIndex (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (siteCast rfl r.1.1.1.1) ∧
        chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (L ^ (k₀ + 1) * L ^ m)
          (Sum.inr r) 1 = torusBlockIndex (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (siteCast rfl r.1.1.2.1) :=
    fun r hr ↦ ⟨by simp only [chamberLegPosition, Sum.elim_inr, ite_eq_right hr, ↓reduceIte],
      by simp only [chamberLegPosition, Sum.elim_inr, ite_eq_right hr,
        ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]⟩
  have heX : ∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ (o : Fin 2) j,
      (eX x X j : ℝ) ≤ ZMod.torusSupDist (chamberLegPosition L (k₀ + 1)
        (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl (L ^ (k₀ + 1) * L ^ m) (ofLex i).1 o)
        (ofLex j).1.1 := by
    intro x _ X _ i hi o j
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hmem := chamberLegPosition_mem_polymerUnitNeighbourhood L (k₀ + 1)
      (N' := (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (M := L ^ m)
      (fun μ ↦ ZMod.torusCast_single _ μ) X i hi o
    exact Nat.cast_le.2 ((ZMod.setTorusSupDist_le (Finset.mem_singleton_self _) hmem).trans_eq
      (ZMod.torusSupDist_comm _ _))
  have hPz : ∀ x ∈ Ωsf, ∀ (c : ↥F) (l : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) *
      (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3)), ĉ c l ≠ 0 →
      ∀ z' : Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))),
      L ^ (k₀ + 1) * ZMod.torusSupDist (torusBlockIndex (L ^ (k₀ + 1))
        (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (siteCast rfl l.site)) z' ≤
        L ^ (k₀ + 1) * L ^ m + L ^ (k₀ + 1) → z' ∈ Pz x c := by
    intro x _ c l hl z' hz'
    rw [siteCast_rfl] at hz'
    exact reach_of_admittedPlacement (L ^ (k₀ + 1))
      (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ m) (L ^ (k₀ + 1) * L ^ m) le_rfl
      (ĉ c) (Qz x c) (Pz x c) rfl rfl l hl z' hz'
  have hPzd : ∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → Disjoint (Pz x c) (Pz x c') := by
    intro x _ c c' hcc
    exact disjoint_neighbourhoods_of_admittedPlacement (M := L ^ m) hE6 (by omega)
      (zpow_pos hL0 _) (zpow_le_one_of_nonpos₀ hL1r (by simp)) hr hsupp _ hw ĉ hĉ
      (hF c c.2) (hF c' c'.2) (fun h ↦ hcc (Subtype.ext h)) hsep (Qz x c) (Qz x c') (Pz x c)
      (Pz x c') rfl rfl rfl rfl
  exact H hCP0 hγP hP 1 1 L hLo hL1 (k₀ + 1) (by omega)
    (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
    ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) hμ0
    le_rfl hμ1 (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) hW.1 hW.2.1
    hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2 (q (k₀ + 1)) pt (αχ (k₀ + 1)) ↥F
    (fun c : ↥F ↦ ĉ c) e (q (k₀ + 1)) h Cβ orderedEpsilon (tx / 2) hq0 hqk1 hh0 hCβ0 hqe
    (by norm_num [orderedEpsilon]) hqabs hstop hcond hP0 hs₄ hecδ hes3 h12 htx
    (fun θ μ ↦ θ μ / (Real.exp (-depthLogCharge L vK (K - k)) *
      ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ)))
    Ωsf (fun x hx ↦ (Set.mem_prod.1 hx).2) Hf (fun _ _ ↦ rfl)
    (chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
      (L ^ (k₀ + 1) * L ^ m))
    (fun _ _ ↦ rfl) hposs
    hposl (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1)))) 𝒳 supp eX heX
    (Cβ / e / ((L ^ (k₀ + 1) : ℕ) : ℝ)) hMc Pz hPz hPzd M CH εc εc' γF ϑ₀ hLc hM1 hMsc hCH hεc
    hεc (half_pos hγ0) hγr hϑ0 hϑ hLc'

/-- **Witness** for the hypotheses of `stopLegRows_leafData` at non-constant data: `ρ = 1`
(`0 < ρ ≤ 1`) and the coordinate probe `β(y) = y₀` at every admitted index (smooth, not constant).
The remaining binders of the statement are the frame's own data binders. -/
theorem stopLegRows_leafData_hypotheses_witness :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      (∀ p : Unit, (fun _ ↦ True) p → ∀ μ ν : Fin 3,
        ContDiff ℝ ∞ ((fun (_ : Unit) (_ _ : Fin 3) (y : ProbeSpace) ↦ y 0) p μ ν)) ∧
      (fun (y : ProbeSpace) ↦ y 0) (Pi.single 0 1) ≠ (fun (y : ProbeSpace) ↦ y 0) 0 :=
  ⟨one_pos, le_rfl, fun _ _ _ _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) 0, by simp⟩

end AbelianGauge

/-- info:
'AbelianGauge.disjoint_neighbourhoods_of_admittedPlacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.disjoint_neighbourhoods_of_admittedPlacement

/-- info:
'AbelianGauge.disjoint_neighbourhoods_of_admittedPlacement_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.disjoint_neighbourhoods_of_admittedPlacement_witness

/-- info:
'AbelianGauge.exists_chargeCeiling_stopLegRows_ceilings_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_stopLegRows_ceilings_leafData

/-- info:
'AbelianGauge.exists_chargeCeiling_stopLegRows_ceilings_leafData_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_stopLegRows_ceilings_leafData_witness

/-- info:
'AbelianGauge.exists_stopLegRows_chamberPhotonField_joinedPack'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_stopLegRows_chamberPhotonField_joinedPack

/-- info:
'AbelianGauge.stopLegRows_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopLegRows_leafData

/-- info:
'AbelianGauge.stopLegRows_leafData_hypotheses_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopLegRows_leafData_hypotheses_witness
