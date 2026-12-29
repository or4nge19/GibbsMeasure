/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlled
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIdentification
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroPrintedRate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepFlowStopRate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ForwardTrajectory
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairPrintedScale

/-!
# Slope one for the flows of the model

QED3_supplement.tex 4c4750b, Proposition 6.3 (a) (l.4931–4937; proof Step 4, l.5045–5073) at the
flows of the carrier: the forward trajectory of the coupling recursion with the truncated step
maps `chamberFlowStep` (the one-connection, or zero-slot, flow) and the produced pair trajectory
`chamberFlowPairProduced` (the flow of `(m; t)` of l.4851–4852, a real pair with
`m_in = (t - m) η`; `L^k (m_in - m'_in) = a_k (t - t')`).

* `exists_chargeCeiling_forwardTrajectory_chamberFlowStep_slope_one_of_rate`: slope one for two
  one-connection flows whose masses stay in the windows below `k ≤ k_*`;
* `exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate`: the produced masses
  from ANY initial mass whose produced masses stay in the windows below the stop are the masses of
  the one-connection flow from that initial mass, up to the stop;
* `exists_chargeCeiling_chamberFlowPairProduced_slope_one_of_rate`: slope one for two produced
  flows whose masses stay in the windows below the stop.

The window lines of the step maps are those of `chamberFlowStep_window_of_printed`, with the
printed premises at the levels `k ≥ 1` from
`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate` and at level zero from
`exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate`; the extraction line is
`abs_chamberFlowMass_sub_le_window_of_lt`; the restriction identity along a mass sequence is
`exists_chargeCeiling_restrictZero_chamberFlowPairActivity_of_rate`.

## References

* QED3_supplement.tex 4c4750b: the flow of `(m; t)` l.4851–4852, Proposition 6.3 (a)
  l.4931–4937, proof Step 4 l.5045–5073.
* QED3.tex 31a47c5: eq:rgfl-coupling-recursion l.13520–13536, eq:rgfl-window-estimates
  l.13552–13573, prop:rgfl-continuation l.13602–13634.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- WEAKER than the print, said first: the frame of
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` (for each rate `κ_d` of the
window and each `ε`, an existential threshold on the exponent `m` of the cube side `L^m`, and for
each `p₀` a charge ceiling `ē` asked of `e_{k_*}`; the hypotheses of prop:rgfl-scales at `v_K`,
`m̄ > 0`, `c ≥ c_fl` and the charge condition `(c + 2) e_{k_*}^ε ≤ (1 - L^{-ε/2})/16` at the stop
are hypotheses) stands in place of the print's (FL) on `R` (l.4846–4848). The step maps are the
carrier's truncated ones, the extraction is the real part.

**Slope one for the one-connection flow** (QED3_supplement.tex 4c4750b, Proposition 6.3 (a),
l.4931–4937; proof Step 4, l.5045–5073): at every level `k ≤ k_*`, two forward trajectories of
the coupling recursion with the step maps `chamberFlowStep` and the extraction `chamberFlowMass`,
from the initial masses `a`, `a'`, whose masses satisfy `|m_j| ≤ w_j^m = e_j^{3/4-8ε}` for
`j < k`, have `m_k - m'_k = L^k (a - a')(1 + θ)` with `|θ| ≤ e_k^ε/15`
(`e_j = exp(-v̂_{K-j})`). With `a = (t - m) η`, `a' = (t' - m) η` this is the print's
`m_k(t; m) - m_k(t'; m) = a_k (t - t')(1 + θ)`. Proof: `forwardTrajectory_slope_one_rpow`, its
window lines by `chamberFlowStep_window_of_printed` on the printed premises of the levels
(`exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate`,
`exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate`), its extraction line by
`abs_chamberFlowMass_sub_le_window_of_lt`, the charge condition at `k` from the one at the stop
(`exp_neg_depthLogCharge_le_of_le_stopLevel`). -/
theorem exists_chargeCeiling_forwardTrajectory_chamberFlowStep_slope_one_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      61 * (sizeConst * count₀) ≤ c →
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      ∀ k ≤ stopLevel L m r T K vK, ∀ a a' : ℝ,
      (∀ j < k, |(forwardTrajectory (L : ℝ) (chamberFlowMass L m T K vK ε α κd)
        (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) a j).1| ≤
          Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε)) →
      (∀ j < k, |(forwardTrajectory (L : ℝ) (chamberFlowMass L m T K vK ε α κd)
        (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) a' j).1| ≤
          Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε)) →
      ∃ θ, (forwardTrajectory (L : ℝ) (chamberFlowMass L m T K vK ε α κd)
          (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) a k).1 -
        (forwardTrajectory (L : ℝ) (chamberFlowMass L m T K vK ε α κd)
          (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) a' k).1 =
          (L : ℝ) ^ k * (a - a') * (1 + θ) ∧
        |θ| ≤ Real.exp (-depthLogCharge L vK (K - k)) ^ ε / 15 := by
  have hLL := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hLL.1
  have hL58 : (L : ℝ) ^ (-5 / 8 : ℝ) ≤ 1 / 4 := rpow_neg_five_eighths_le_quarter_of_thirteen_le hL13
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  intro κd hκd1 hκd2 ε hε hεbar hα
  have hκd : decay₀ ≤ κd := by linarith [decay₀_nonneg, hκd1]
  refine ((exists_chargeCeiling_chamberFlowLevel_printed_of_lt_stopLevel_of_rate hρ hρ1 L hL
      hLL.1 hLL.2 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (exists_chargeCeiling_chamberFlowLevelZero_printed_of_rate hρ hρ1 L hL hLL.1 hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hεbar)).mono fun m hm p0 ↦ ?_
  refine (hm.1 p0).elim fun ē₀ h₀ ↦ (hm.2 p0).elim fun ē₁ h₁ ↦
    ⟨min ē₀ ē₁, lt_min h₀.1 h₁.1, fun r T K vK mbar c hvK hr hscale h31 hT hK hmbar hstop hc
      hcharge k hk a a' hwin hwin' ↦ ?_⟩
  have hvK0 : 0 < vK := by linarith
  have hprint := h₀.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
  have hprint₀ := h₁.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _))
  have hdata := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT hK
  have hW := chamberFlowStep_window_of_printed ρ L m T K vK ε α κd bE mbar p0 r hprint hprint₀
    hL13 hL hvK0 hscale h31 hT hK
  have hmE := abs_chamberFlowMass_sub_le_window_of_lt L m T K vK ε α κd hL
    (fun j _ hj ↦ (hdata.2.2.2 j hj.le).2) hκd hc
  have hc0 : 0 ≤ c := by linarith [one_le_sizeConst_mul_count₀]
  have hek : Real.exp (-depthLogCharge L vK (K - k)) ≤
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) :=
    exp_neg_depthLogCharge_le_of_le_stopLevel (by omega) hk
  have hchk : (c + 2) * Real.exp (-depthLogCharge L vK (K - k)) ^ ε ≤
      (1 - (L : ℝ) ^ (-ε / 2)) / 16 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_pos _).le hek hε.le)
      (by linarith)).trans hcharge
  have htK := hdata.2.1
  have hrun : ∀ j < k, Real.exp (-depthLogCharge L vK (K - (j + 1))) =
      Real.sqrt L * Real.exp (-depthLogCharge L vK (K - j)) := fun j hj ↦ by
    have hs : K - j = K - (j + 1) + 1 := by omega
    rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1)), mul_comm]
  exact forwardTrajectory_slope_one_rpow (e := fun j ↦ Real.exp (-depthLogCharge L vK (K - j)))
    (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) a a'
    hL1 hL58 hc0 hε (fun j _ ↦ Real.exp_pos _) hrun hchk
    (fun j hj ↦ hmE j (lt_of_lt_of_le hj hk)) (fun j hj ↦ hW.1 j (lt_of_lt_of_le hj hk))
    (fun j hj ↦ hW.2 j (lt_of_lt_of_le hj hk)) hwin hwin'

/-- WEAKER than the print, said first: the frame of
`exists_chargeCeiling_restrictZero_chamberFlowPairActivity_of_rate`; the window hypothesis is
asked of the produced masses at every level below the stop.

**The produced flow from any initial mass is the one-connection flow, while its masses stay in
the windows** (QED3.tex 31a47c5 prop:rgfl-continuation l.13602–13612 and
eq:rgfl-coupling-recursion l.13520–13536; the flow of `(m; t)` of QED3_supplement.tex 4c4750b
l.4851–4852): if the produced masses `m_i` from `m_in = a` satisfy `|m_i| ≤ w_i^m` for every
`i < k_*`, then at every level `j ≤ k_*` the forward trajectory of the coupling recursion with
the one-connection maps `chamberFlowStep` from `a` has the produced mass `m_j`. Proof: the
one-connection family along the produced masses (defined by the activity recursion) is the
restriction of the produced pair activity
(`exists_chargeCeiling_restrictZero_chamberFlowPairActivity_of_rate`,
`chamberFlowPairActivity_chamberFlowPairProduced`), so the extracted masses agree
(`re_chamberFlowPairMassExtraction_succ_eq_chamberFlowMass`) and the produced masses with that
family solve the one-connection recursion (`forwardTrajectory_eq_of_recursion`). -/
theorem exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ a : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j ≤ stopLevel L m r T K vK,
        (forwardTrajectory (L : ℝ) (chamberFlowMass L m T K vK ε α κd)
          (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) a j).1 =
          (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a j).1 := by
  have hLL := four_pow_le_and_le_rpow_of_flowParameter hLfl
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_restrictZero_chamberFlowPairActivity_of_rate hρ hρ1 L hL hLL.1
    hLL.2 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  refine (hm p0).elim fun ē hē ↦
    ⟨ē, hē.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop a hwin ↦ ?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ℝ,
      μ = fun i ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a i).1 := ⟨_, rfl⟩
  obtain ⟨E, hE0, hEs⟩ : ∃ E : ∀ j, chamberFlowSpace L m T K vK ε α κd j, E 0 = 0 ∧
      ∀ j, E (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (μ j) (E j) :=
    ⟨fun j ↦ Nat.rec (motive := fun j ↦ chamberFlowSpace L m T K vK ε α κd j) 0
      (fun j Ej ↦ chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (μ j) Ej) j, rfl,
      fun _ ↦ rfl⟩
  have hR := hē.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ
    (fun i hi ↦ by rw [hμ]; exact hwin i hi) E (fun j _ ↦ hEs j)
  have hpa : ∀ j, chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ j =
      (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a j).2 := fun j ↦ by
    rw [hμ]
    exact chamberFlowPairActivity_chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a j
  have hrec : ∀ j < stopLevel L m r T K vK, μ (j + 1) =
      (L : ℝ) * (μ j + chamberFlowMass L m T K vK ε α κd j (E j)) ∧
      E (j + 1) = chamberFlowStep ρ L m T K vK ε α κd bE mbar p0 j (μ j) (E j) := by
    intro j hj
    refine ⟨?_, hEs j⟩
    have hmass : (chamberFlowPairMassExtraction L m T K vK ε α κd j
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a j).2).re =
        chamberFlowMass L m T K vK ε α κd j (E j) := by
      cases j with
      | zero => exact Complex.zero_re
      | succ i =>
        rw [← hpa]
        exact (re_chamberFlowPairMassExtraction_succ_eq_chamberFlowMass L m T K vK ε α κd i
          (E (i + 1)) _ (hR.1 i hj.le)).1
    have h1 : μ (j + 1) = (L : ℝ) * (μ j + (chamberFlowPairMassExtraction L m T K vK ε α κd j
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a j).2).re) := by
      rw [hμ]
      rfl
    rw [h1, hmass]
  have hfw := forwardTrajectory_eq_of_recursion (L := (L : ℝ))
    (mE := chamberFlowMass L m T K vK ε α κd)
    (Φ := chamberFlowStep ρ L m T K vK ε α κd bE mbar p0) hE0 hrec
  have hμ0 : μ 0 = a := by
    rw [hμ]
    rfl
  intro j hj
  have h := hfw j hj
  rw [hμ0] at h
  exact (congrArg Prod.fst h).trans (congrFun hμ j)

/-- WEAKER than the print, said first: the frame of
`exists_chargeCeiling_forwardTrajectory_chamberFlowStep_slope_one_of_rate`, and the window
hypothesis is asked of the produced masses at every level below the stop (the print asks it below
`k`; at `k = k_*`, the level of Proposition 6.3 (c), the two agree).

**Slope one for the produced flows** (QED3_supplement.tex 4c4750b, Proposition 6.3 (a),
l.4931–4937, for the flows of `(m; t)` and `(m; t')` of l.4851–4852, real pairs with
`m_in = (t - m) η`): if the produced masses from `a` and from `a'` satisfy `|m_i| ≤ w_i^m` for
every `i < k_*`, then at every level `k ≤ k_*`, `m_k - m'_k = L^k (a - a')(1 + θ)` with
`|θ| ≤ e_k^ε/15`. Proof: the two produced flows are one-connection flows up to the stop
(`exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate`) and slope one holds
for those (`exists_chargeCeiling_forwardTrajectory_chamberFlowStep_slope_one_of_rate`). -/
theorem exists_chargeCeiling_chamberFlowPairProduced_slope_one_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      61 * (sizeConst * count₀) ≤ c →
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      ∀ a a' : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a' i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ k ≤ stopLevel L m r T K vK, ∃ θ,
        (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a k).1 -
          (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 a' k).1 =
          (L : ℝ) ^ k * (a - a') * (1 + θ) ∧
        |θ| ≤ Real.exp (-depthLogCharge L vK (K - k)) ^ ε / 15 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine ((exists_chargeCeiling_forwardTrajectory_chamberFlowStep_slope_one_of_rate hρ hρ1 L hL
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).and
    (exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate hρ hρ1 L hL hα0
      hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα)).mono fun m hm p0 ↦ ?_
  refine (hm.1 p0).elim fun ē₀ h₀ ↦ (hm.2 p0).elim fun ē₁ h₁ ↦
    ⟨min ē₀ ē₁, lt_min h₀.1 h₁.1, fun r T K vK mbar c hvK hr hscale h31 hT hK hmbar hstop hc
      hcharge a a' hwin hwin' k hk ↦ ?_⟩
  have hid := h₁.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _)) a hwin
  have hid' := h₁.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_right _ _)) a' hwin'
  refine (h₀.2 r T K vK mbar c hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _)) hc
    hcharge k hk a a' (fun j hj ↦ by rw [hid j (by omega)]; exact hwin j (by omega))
    (fun j hj ↦ by rw [hid' j (by omega)]; exact hwin' j (by omega))).elim fun θ hθ ↦
      ⟨θ, ?_, hθ.2⟩
  rw [← hid k hk, ← hid' k hk]
  exact hθ.1

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.exists_chargeCeiling_forwardTrajectory_chamberFlowStep_slope_one_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_forwardTrajectory_chamberFlowStep_slope_one_of_rate

/-- info: 'AbelianGauge.exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_forwardTrajectory_eq_chamberFlowPairProduced_of_rate

/-- info: 'AbelianGauge.exists_chargeCeiling_chamberFlowPairProduced_slope_one_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_chamberFlowPairProduced_slope_one_of_rate
