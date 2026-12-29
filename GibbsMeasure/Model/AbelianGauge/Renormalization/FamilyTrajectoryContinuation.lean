/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMemberOf

/-!
# prop:rgfl-continuation at a sequence of photon fluctuation families; the projected sequence

The reference trajectory of QED3.tex 31a47c5 is run on the smaller torus with the projection of the
top system, and "the full activity norm on the reference torus is bounded by its own continuation
estimate" (l.13790–13791; l.13782–13784). This file states that estimate for the trajectory whose
step at each level reads a photon fluctuation family:

* `exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily`: the flow's
  projected sequence is a weakened photon fluctuation family at every level, at the radii of the
  step, below one ceiling;
* `exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate`: eq:rgfl-activity-bound at a
  sequence of families of `IsWeakenedFluctuationFamily` (source
  `exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate`);
* `exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate`: its terminal form at
  the stop (source `exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate`);
* `exists_chargeCeiling_norm_chamberFlowPairActivityOf_projected_le_of_rate`: the estimate at the
  projected sequence, with no premise on the family;
* `exists_ne_forall_abs_le_massWindow`: a non-constant mass sequence in the window (witness).

NARROWER THAN THE PRINT: the photon fluctuation family only; the fermion families are the torus's
own. The mass window is a hypothesis on a given sequence `μ`: that the masses produced at the
projected sequence lie in it is the agreement of the reference trajectory with the top one, not
proved here. Nothing here is a claim about a mass gap.

## References

* QED3.tex 31a47c5: l.12941–13054, l.13547–13550, l.13602–13634, l.13773–13792, l.14899–14902.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

section Projected

/-- **The flow's projected photon family at every level `i` is a weakened photon fluctuation
family at the radii of the step, below one charge ceiling** (QED3.tex 31a47c5
prop:rgcov-projected-system l.12941–13054 on the photon side, at the data of thm:rgnl-current-step:
polydisc radius `r = M^{1/54}`, `M = L^m`, box radius `p_{0,i} = v̂_{K-i}^{p₀}`, charge
`e_i = exp(-v̂_{K-i})`): for odd `L ≥ 13`, `0 ≤ α < 1` and `ε > 0`, for every large `m` and every
`p₀` there is a ceiling `ē > 0` such that at every `T, K, v_K` and every level `i` (level zero
included) with `e_i ≤ ē` and `v̂_{K-i} ≥ 0`, `chamberFlowProjectedFamily` at the level `i`
satisfies every clause of `IsWeakenedFluctuationFamily` at those radii, the charge `e_i`, the
exponent `ε` and the Hölder exponent `α`. It generalises
`exists_chargeCeiling_isWeakenedFluctuationFamily_chamberFlowProjectedFamily_succ` (the levels
`j + 1 ≥ 1` under the non-degenerate level data) to every level, with the one premise
`v̂_{K-i} ≥ 0`. Proof: that of the level-`j + 1` statement, with `9 ≤ L^i L^m` from `m ≥ 1` and
`2 ≤ L K'_i` from `L ≥ 13`. -/
theorem exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily
    {L : ℕ} [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧ ∀ (T K : ℕ) (vK : ℝ) (i : ℕ),
      Real.exp (-depthLogCharge L vK (K - i)) ≤ ē → 0 ≤ depthLogCharge L vK (K - i) →
      IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
        (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
        (Real.exp (-depthLogCharge L vK (K - i))) ε α
        (chamberFlowProjectedFamily L hL m T K bE i) := by
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  obtain ⟨C, γ, -, hγ, HP⟩ :=
    exists_isWeakenedFluctuationFamily_chamberFlowProjectedFamily hL hα0 hα1 bE
  filter_upwards [Filter.eventually_map.1 (eventually_mul_log_rpow_le_map_pow
      (minimizerParamCount (Fin 3)) (half_pos hγ) hL1),
    Filter.eventually_map.1 (eventually_mul_log_rpow_le_map_pow (rootParamCount (Fin 3))
      (half_pos hγ) hL1),
    Filter.eventually_ge_atTop 1] with m hl₁ hl₂ hm1 p0
  have hM1 : (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact one_le_pow₀ hL1'
  have hr : 1 ≤ ((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le (2 * (C * (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) ^
      (minimizerParamCount (Fin 3) + rootParamCount (Fin 3)))) one_pos
      (by positivity : (0 : ℝ) < ε / 4))
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_rpow_le_exp_neg_rpow p0 hε
  refine ⟨min ē₂ ē₃, lt_min hē₂ hē₃, fun T K vK i hq h ↦ ?_⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - i)) := Real.exp_pos _
  have h9 : 9 ≤ L ^ i * L ^ m :=
    le_trans (by omega : 9 ≤ L) ((Nat.le_self_pow (by omega : m ≠ 0) L).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (by omega) i)))
  have hM2 : 2 ≤ L ^ m := le_trans (by omega : 2 ≤ L) (Nat.le_self_pow (by omega) L)
  have hK2 : 2 ≤ L * chamberFlowSide L m T K i :=
    le_trans (by omega : 2 ≤ L) (Nat.le_mul_of_pos_right L (NeZero.pos _))
  have hl₂' : (rootParamCount (Fin 3) : ℝ) * Real.log (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) ≤
      γ / 2 * (L * ((L ^ m : ℕ) : ℝ)) :=
    hl₂.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) hL1')
      (half_pos hγ).le)
  exact HP m T K i h9 hK2 hM2 _ hr hl₁ hl₂' he (Real.rpow_nonneg h p0)
    (H₃ _ (hq.trans (min_le_right _ _))) (H₂ _ he (hq.trans (min_le_left _ _)))

end Projected

section EveryRate

/-- **eq:rgfl-activity-bound along the pair trajectory at a sequence of photon fluctuation
families, at every decay rate** (the twin of
`exists_chargeCeiling_norm_chamberFlowPairActivity_le_of_rate`, ChamberFlowPairContinuation.lean,
at a sequence `Z`; QED3.tex 31a47c5 prop:rgfl-continuation l.13602–13610, proof l.13617–13625; the
reference torus's own continuation, l.13782–13784, l.13790–13791): for every rate `κ_d` of the
window, every `0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and every `p₀` there is a charge
ceiling `ē > 0` such that, for all `r, T, K, v_K, m̄` with the hypotheses of prop:rgfl-scales,
`m̄ > 0` and `e_{k_*} ≤ ē`, every sequence `Z` whose member at each level `i < k_*` is a weakened
photon fluctuation family at the radii of the step when the level data are non-degenerate, and
every mass sequence `μ` with `|μ_i| ≤ w_i^m` for `i < k_*`, the pair activities
`𝓔_j = chamberFlowPairActivityOf Z μ j` satisfy `‖𝓔_j‖ ≤ (32/15) e_j^ε w_j^E ≤ 4 e_j^{1/4-6ε} ≤
w_j^E` at every level `j ≤ k_*`. The ceiling depends neither on `Z` nor on `μ`. WEAKER than the
print, as the source: the first inequality `‖E_j‖_j ≤ ‖𝓔_j‖_j^x` is not stated; the existential
frame; the hypotheses on `L` (`4^8 ≤ L`, `2400 ≤ L^{1/8-3/400}`, `c_fl L^{-3/8+6/200} ≤ 1/16`) and
`1 - ε < α`. NARROWER: the photon family only. GENERALISATION: every mass sequence in the window
(the produced masses at `Z` are one). Proof: the source's, with the induction
`norm_chamberFlowPairActivityOf_le_of_window` and the window lines at a family
(`exists_chargeCeiling_chamberFlowPairStepZeroOf_window_of_rate`,
`exists_chargeCeiling_chamberFlowPairStepSuccOf_window_of_rate`). -/
theorem exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate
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
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j ≤ stopLevel L m r T K vK,
        ‖chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ j‖ ≤
            32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ∧
          32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ≤
            4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
          4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ≤
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_chamberFlowPairStepSuccOf_window_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_chamberFlowPairStepZeroOf_window_of_rate hρ hρ1 L hL hL8 hα0 bE hbE
      κd hκd1 hκd2 ε hε hεbar] with m H1 H0
  intro p0
  obtain ⟨ē₁, hē₁, H₁⟩ := H1 p0
  obtain ⟨ē₀, hē₀, H₀⟩ := H0 p0
  have hē₅ : 0 < (1 / 4 : ℝ) ^ (1 / ε) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (min ē₁ ē₀) ((1 / 4 : ℝ) ^ (1 / ε)), lt_min (lt_min hē₁ hē₀) hē₅,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ hμ ↦ ?_⟩
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have htK : stopLevel L m r T K vK ≤ K := by
    rw [(stopLevel_eq hL1 hvK0 hscale hT hK).1]
    omega
  have hle : ∀ i ≤ stopLevel L m r T K vK, Real.exp (-depthLogCharge L vK (K - i)) ≤
      min (min ē₁ ē₀) ((1 / 4 : ℝ) ^ (1 / ε)) := fun i hi ↦
    (exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi).trans hstop
  have hvol0 : ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
      ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) := by
    have hv := sq_depthLogCharge_le_unitSide hL13 hvK hr hscale h31 hT (s := K) hK.le
    rw [Real.log_exp, neg_neg]
    have hM : (0 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((L ^ m : ℕ) : ℝ) * depthLogCharge L vK K ^ 2
        ≤ ((L ^ m : ℕ) : ℝ) * ((L : ℝ) * (L : ℝ) ^ (T + K - m - 1)) :=
          mul_le_mul_of_nonneg_left hv hM
      _ = ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) := by
          unfold chamberFlowSide
          rw [Nat.sub_zero]
          push_cast
          ring
  refine norm_chamberFlowPairActivityOf_le_of_window ρ L m T K vK ε α κd mbar p0 Z μ htK hε.le
    ?_ hμ ?_
  · intro i hi ν 𝓔 hν h𝓔
    rcases i with _ | j
    · exact H₀ T K vK mbar hmbar
        ((hle 0 (Nat.zero_le _)).trans ((min_le_left _ _).trans (min_le_right _ _))) hvol0
        (Z 0) (hZ 0 hi) ν 𝓔 hν h𝓔
    · exact H₁ T K vK mbar j hmbar
        ((hle (j + 1) hi.le).trans ((min_le_left _ _).trans (min_le_left _ _)))
        (natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel hL13 hvK hr hscale h31 hT hK hi)
        (Z (j + 1)) (hZ (j + 1) hi) ν 𝓔 hν h𝓔
  · intro i hi
    have h1 : Real.exp (-depthLogCharge L vK (K - i)) ^ ε ≤ ((1 / 4 : ℝ) ^ (1 / ε)) ^ ε :=
      Real.rpow_le_rpow (Real.exp_pos _).le ((hle i hi).trans (min_le_right _ _)) hε.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    linarith

/-- **The activity and mass bounds at the stop, in the terminal form, at a sequence of photon
fluctuation families** (the twin of
`exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate`, ChamberFlowPairStop.lean;
QED3.tex 31a47c5 l.13547–13550 and l.14899–14902 by prop:rgfl-continuation, eq:rgfl-activity-bound
l.13606–13610): with the frame and the premise on `Z` of
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate`, for every mass sequence `μ` with
`|μ_i| ≤ w_i^m` for `i ≤ k_*` and every level `1 ≤ j + 1 ≤ k_*`, the activity norm of
`𝓔_{j+1} = chamberFlowPairActivityOf Z μ (j + 1)`, extended by zero off the connection domain, over
that domain at the leg weights of the level, is at most `e^{1/4-7ε}`, and `‖μ_{j+1}‖ ≤ e^{3/4-8ε}`
as a complex number. WEAKER than the print, as the source; NARROWER: the photon family only.
Proof: the source's, with the continuation at the sequence. -/
theorem exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate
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
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ μ : ℕ → ℝ, (∀ i ≤ stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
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
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1) ≤
          ENNReal.ofReal (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 7 * ε)) ∧
        ‖((μ (j + 1) : ℝ) : ℂ)‖ ≤
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 / 4 - 8 * ε) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H
  intro p0
  obtain ⟨ē, hē, H'⟩ := H p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ hμ j hj ↦ ?_⟩
  have hB := H' r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ (fun i hi ↦ hμ i hi.le)
    (j + 1) hj
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hn := chamberRealActivitySpace.activityNorm_le_ofReal_of_norm_le he
    (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1))
    ((chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j _).symm.trans_le
      (hB.1.trans (hB.2.1.trans hB.2.2)))
  refine ⟨?_, ?_⟩
  · rw [← activityNorm_restrictFamily, restrictFamily_extendFamily]
    exact hn
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact hμ (j + 1) hj

/-- **I2: eq:rgfl-activity-bound along the trajectory at the flow's projected sequence of photon
families, at every decay rate** (QED3.tex 31a47c5 prop:rgfl-continuation l.13602–13610 on the
reference torus run with the projection of the top system: "the reference torus's own
prop:rgfl-continuation", l.13782–13784, and "the full activity norm on the reference torus is
bounded by its own continuation estimate", l.13790–13791): the statement of
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate` at
`Z = chamberFlowProjectedFamily`, with no premise on the family: for every rate of the window,
every `0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and every `p₀` there is a charge ceiling
such that, for the data of prop:rgfl-scales with `e_{k_*}` below it and every mass sequence `μ` in
the mass window below the stop, the activities `𝓔_j` of the trajectory at the projected sequence
satisfy `‖𝓔_j‖ ≤ (32/15) e_j^ε w_j^E ≤ 4 e_j^{1/4-6ε} ≤ w_j^E` at every level `j ≤ k_*`. WEAKER
than the print and NARROWER, as the statement at a sequence (the existential frame, the hypotheses
on `L` and `1 - ε < α`, the first inequality not stated, the photon family only). The print's
hypothesis is on the recursively produced masses of the reference trajectory; the masses produced
at the projected sequence (`chamberFlowPairProducedOf`) are one `μ`, and that they lie in the window
is the agreement with the top trajectory, not proved here. Proof:
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate` with its premise from
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily` at every level
below the stop (`exp_neg_depthLogCharge_le_of_le_stopLevel`). -/
theorem exists_chargeCeiling_norm_chamberFlowPairActivityOf_projected_le_of_rate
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
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j ≤ stopLevel L m r T K vK,
        ‖chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ j‖ ≤
            32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ∧
          32 / 15 * Real.exp (-depthLogCharge L vK (K - j)) ^ ε *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) ≤
            4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ∧
          4 * Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε) ≤
            Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 7 * ε) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate hρ hρ1 L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily hL hL13 hα0
      hα1 bE hε] with m H HP
  intro p0
  obtain ⟨ē₁, hē₁, H₁⟩ := H p0
  obtain ⟨ē₂, hē₂, H₂⟩ := HP p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ ↦
    H₁ r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
      (chamberFlowProjectedFamily L hL m T K bE) (fun i hi h ↦ H₂ T K vK i
        ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
          (hstop.trans (min_le_right _ _))) h.2.1.le) μ hμ⟩

/-- **Witness of the mass window at non-constant data**: for all data, the sequence equal to `0` at
level `0` and to `w_i^m = e_i^{3/4-8ε}` at the levels `i ≥ 1` is not constant and satisfies
`|μ_i| ≤ w_i^m` at every level; so the hypothesis on `μ` of
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate` and of
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_projected_le_of_rate` is met by a non-constant
mass sequence. -/
theorem exists_ne_forall_abs_le_massWindow (L : ℕ) (vK ε : ℝ) (K : ℕ) :
    ∃ μ : ℕ → ℝ, μ 0 ≠ μ 1 ∧
      ∀ i, |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := by
  refine ⟨fun i ↦ if i = 0 then 0 else Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε),
    ?_, fun i ↦ ?_⟩
  · dsimp only
    rw [ite_eq_left rfl, ite_eq_right one_ne_zero]
    exact (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne
  · dsimp only
    split_ifs
    · rw [abs_zero]
      exact Real.rpow_nonneg (Real.exp_pos _).le _
    · exact (abs_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)).le

end EveryRate

end AbelianGauge
