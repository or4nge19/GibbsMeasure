/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionRate

/-!
# The one-connection correction with all its clauses, at every decay rate

[NL1, prop:rgnl-scaled-correction] (QED3.tex 31a47c5 l.12525–12545) states the membership, the
norm bound, the reality and the coupling-Lipschitz bound eq:rgnl-coupling-Lipschitz of the
correction `E_k^*` for ONE activity space `K_k`, at a rate `κ` of
eq:rg-contraction-polymer-parameters that the print leaves free in its window (l.10016–10019,
`7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`). The four clauses at one rate are
`exists_restrictFamily_chamberSingleScaledCorrection_mem_and_activityNorm_sub_le`
(ChamberScaledCorrectionLipschitz), at the ONE existential rate of the analytic theorem. This file
states the same theorem for EVERY rate of the window:

* `exists_restrictFamily_chamberSingleScaledCorrection_mem_and_activityNorm_sub_le_of_rate`: the
  four clauses at every rate `κ_d` of the window; the threshold of `M` and the charge ceiling are
  chosen after the rate. Proof: the proof of the one-rate theorem from the every-rate analytic
  theorem `…_chamberFluctuationLogarithm_le_analytic_of_rate` (ChamberScaledCorrectionRate); the
  seam and the domain premises carry no rate.

This is the fourth link of the every-rate chain of the window estimates at `k ≥ 1` (after the
ordered, the torus-block and the analytic theorems; next: the window estimates). No carrier
statement is edited.

## References

* NLM1 (*The nonlinear renormalization step*), now §RGNL of `QED3.tex` (31a47c5),
  prop:rgnl-scaled-correction (l.12525–12545), the one-connection reading (l.12542–12543);
  eq:rg-contraction-polymer-parameters (l.10016–10019).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

section EveryRate

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- WEAKER than the print, said first: the existential frame (for each rate an existential
threshold on the power `M` of `L` and an existential charge ceiling, both chosen after the rate;
that the print's conditions imply them is not shown); the clauses are read on the one-connection
space `K_k` (the restriction to `𝒞 = 0`, l.12542–12543), not in the `‖·‖^x` norms of `K_k^x`;
the coupling-Lipschitz clause is stated at the source frame and the source data of the membership
clause. The rate is NOT a weakening here: every rate of the window.

**[NL1, prop:rgnl-scaled-correction] on one connection with all four clauses at EVERY rate**
(QED3.tex 31a47c5 l.12525–12545 read on `K_k` through l.12542–12543): with the data and hypotheses
of `exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace`, for EVERY
decay rate `κ_d` with eq:rg-contraction-polymer-parameters (l.10016–10019,
`7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`), every large power `M` of `L` (threshold depending on
`κ_d`), every `0 < ε ≤ 1/200`, every charge below a ceiling (depending on `κ_d`, `M` and `ε`) and
every level `k ≥ 1`: (i) for `(m_k, E) ∈ Ball_k(4)` the restriction of `E_k^*(m_k, E)` to `R̃_{k+1}`
lies in
`K_{k+1}^ℂ`, has norm at most `e^{1/4-6ε}`, and is real for real data; (ii) for `(m₁, E₁)`,
`(m₂, E₂) ∈ Ball_k(1)`, eq:rgnl-coupling-Lipschitz. THE TEXT IS A COPY (python): the statement is
ChamberScaledCorrectionLipschitz L69–188 verbatim except the one line L75,
`∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧`, which reads here
`∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof is L189–348
with the obtain of the analytic theorem (L193–196) replaced by that of its every-rate twin and the
rate introduced in the refine (L202).

HYPOTHESIS ON `L`, named: `4 ^ 8 ≤ L`, beside the print's odd `L ≥ 13` (l.13358) with
`c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): that the print's conditions
imply it is not shown. -/
theorem exists_restrictFamily_chamberSingleScaledCorrection_mem_and_activityNorm_sub_le_of_rate
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K'] (m : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      Odd K' →
      1 ≤ k →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {CT : ℝ},
      (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ {αχ : Set.powersetCard (Fin 3) 1 → ℝ},
      (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      (∀ (mₖ : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3)
        (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
      ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ E) ∈
        chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κd
          ((L : ℝ) * M) ∧
      activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ E)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) ∧
      (IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
          (extendFamily _ E) →
        starRingEnd ℂ mₖ = mₖ →
        IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (extendFamily _ (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M
            ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ E))))) ∧
      ∀ (m₁ m₂ : ℂ) (E₁ E₂ : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3)
        (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E₁ ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      E₂ ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ E₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ E₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) → ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' m₁ E₁ -
          chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' m₂ E₂)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) +
          (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
            (ofLex g).1) κd (size (L * K')) Set.univ (E₁ - E₂)).toReal / e ^ (1 / 4 - 7 * ε))) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  have hb₀ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  obtain ⟨_ϑ, _hϑ, _C, _hC, _CV, _hCV, _CC, _hCC, _CP, _γP, _hCP, _hγP, _hγP1, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic_of_rate
      w ρ hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hch := eventually_isChargeConjugate_chamberSingleScaledCorrection_seam w ρ hw hρ hw0 hw3
    hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, 1 ≤ i ∧ M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦
      ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩)
  refine fun κd hκ hLκ ↦ (((hev κd hκ hLκ).and hch).and hpow).mono fun M hM ↦ ?_
  obtain ⟨⟨hM, hMc⟩, i, hi, rfl⟩ := hM
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē₁ hē₁ ↦ ?_
  refine (hMc ε hε hε').elim fun ē₂ hē₂ ↦ ?_
  refine (exists_chargeCeiling_domainPremises_chamberScaledCorrection hθ0 hθ1 L hL hL3 bE hε
    hε').elim fun ē₃ hē₃ ↦ ?_
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁.1 (lt_min hē₂.1 hē₃.1), fun e he heē ↦ ?_⟩
  have he₁ : e ≤ ē₁ := heē.trans (min_le_left _ _)
  have he₂ : e ≤ ē₂ := heē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ : e ≤ ē₃ := heē.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he1, hcharge, hr₁, hc, hK, hZ⟩ := hē₃.2 e he he₃
  intro k K' _ m _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hK'o hk 𝒴 h𝒴 hm0 hm1 CT h𝒳 hwW7 hwl hν'
    hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀ αχ hχ
  have hLk : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  have hθ₀ : e ^ (-3 / 4 + ε) / (L ^ k : ℕ) * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) :=
    div_mul_cancel₀ _ hLk
  have hθ₁ : (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) / (L ^ k : ℕ) *
      (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 :=
    div_mul_cancel₀ _ hLk
  have hX : ∀ X : Finset (Fin 3 → ZMod (L * K')), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected → X.Nonempty := fun X h ↦
    Finset.coe_nonempty.1 (Set.nonempty_coe_sort.1 h.nonempty)
  have hfc := coarseTransportMap_chamber_frame_conditions hL k (L ^ (i + 1)) K'
  have H := hē₁.2 e he he₁ (k := k) (K' := K') m e ν' 𝒳 p₀ wW wl hwW hK' hk
    (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K')))
    (((2 + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ) hfc.1 hfc.2.1 hfc.2.2.1 hfc.2.2.2 (𝒴 := 𝒴)
    (fun Y hY ↦ (h𝒴 Y).1 hY) hm0 hm1 (abs_of_pos he) hθ₀ hθ₁
    (fun X hX' ↦ ⟨hX X ((h𝒳 X).1 hX'), (h𝒳 X).1 hX'⟩) hwW7 hwl hν' hν'M hCT hΛp (𝒳' := 𝒳')
    (fun X hX' ↦ (h𝒳' X).1 hX') hp₀
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hdom : ∀ A ∈ gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
      ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3),
      (A, (0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (L ^ (i + 1) * K'))) (Fin 3) → ℂ)) ∈
        connectionDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
          ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) :=
    fun A hA ↦ ⟨hA, zero_mem_differenceDomain_chamber he'⟩
  refine ⟨fun mₖ E hE hn hm ↦ ?_, fun m₁ m₂ E₁ E₂ h₁ h₂ hn₁ hn₂ hm₁ hm₂ ↦ ?_⟩
  · have hcg := hē₂.2 e he he₂ (k := k) (K' := K') m e ν' 𝒳 p₀ wW wl hwW hK' hK'o hk h𝒴 hm0 hm1
      (abs_of_pos he) hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀ hχ mₖ E hE
    have hP := restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0 hE
    have hsingle := chamberSingleScaledCorrection_eq_restrictFamily_connectionDomain w ρ L α bE
      (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
      (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ he E
    have hnorm : activityNorm (fun g : ActivityLeg (L * L ^ k * (L ^ (i + 1) * K'))
          (L * L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
        (gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
          ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
      refine (H.2.2.1 αχ mₖ _ hP.1 hP.2.1 hP.2.2
        ((activityNorm_restrictFamily_extendFamily_fst_le E).trans hn) hm).elim fun m₀ hm₀ ↦ ?_
      have h0 := chamberMassExtraction_eq_of_massCounterterm_eq ν' _ hm₀.1
      subst h0
      rw [hsingle]
      exact (activityNorm_apply_zero_le hdom _).trans hm₀.2.2
    have hK3 : count₀ * e ^ ε ≤ ((L ^ (i + 1) : ℕ) : ℝ) ^ 3 :=
      hK.trans (one_le_pow₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))))
    have hs := isAnalyticOn_chamberScaledCorrection_of_chain_ball w ρ L α bE (L ^ (i + 1)) k K' m e
      αχ ν' 𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳' mₖ _ H.2.1 hP.1 hP.2.1 hP.2.2
      ((activityNorm_restrictFamily_extendFamily_fst_le E).trans hn) hm hL3 (hL.pow.mul hL.pow) hK'
      he (by linarith) hθ0 hc (by linarith only [hκ, decay₀_nonneg])
      (hCT ▸ (reconstructionRowConstant_pos L hb₀).le) hν' hν'M hK3
    have han : IsAnalyticOn (gaugeDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E) := by
      rw [hsingle]
      refine IsAnalyticOn.comp_prodMk_zero fun X S ↦ (hs X S).mono ?_
      rintro _ ⟨A, hA, rfl⟩
      exact hdom A hA
    have hM9 : 9 ≤ L ^ (i + 1) := (Nat.pow_le_pow_left hL3 2).trans (Nat.pow_le_pow_right
      (by omega) (by omega))
    refine ⟨restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace_of_clauses w
      ρ hL hL3 hi hK' hK'o α m he he1 hε.le (by linarith) hθ0 hχ ν' mₖ hE 𝒳 hbE p₀ wW wl 𝒴 Λp 𝒳' h𝒳
      h𝒴 hΛp h𝒳' hcharge hr₁ (hZ k (L ^ (i + 1)) K' hM9 p₀ (Fact.out : 0 < p₀).le hp₀) hc han
      (hnorm.trans_lt ENNReal.ofReal_lt_top) hcg, ?_, fun hr hmk ↦ ?_⟩
    · rw [activityNorm_restrictFamily]
      exact hnorm
    · have hK2 : 2 * (L + 2) ≤ L * K' :=
        (show 2 * (L + 2) ≤ L * 13 by omega).trans (Nat.mul_le_mul_left L hK')
      exact (isRealFamily_chamberSingleScaledCorrection_seam_of_mem_chamberRealSingleActivitySpace w
        ρ L α bE (L ^ (i + 1)) k K' m e hχ hL hL.pow hK'o hK2 ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' he
        (E := ⟨E, hE.1⟩) ⟨hr, hE⟩ hmk _).extendFamily_restrictFamily
        fun A hA ↦ neg_star_mem_gaugeDomain hA
  · obtain ⟨hAn₁, hEv₁, hZc₁⟩ :=
      restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0 h₁
    obtain ⟨hAn₂, hEv₂, hZc₂⟩ :=
      restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0 h₂
    refine (H.2.2.2 αχ m₁ m₂ _ _ hAn₁ hEv₁ hZc₁ hAn₂ hEv₂ hZc₂
      ((activityNorm_restrictFamily_extendFamily_fst_le E₁).trans hn₁)
      ((activityNorm_restrictFamily_extendFamily_fst_le E₂).trans hn₂) hm₁ hm₂).elim
      fun m₀₁ h ↦ h.elim fun m₀₂ h' ↦ ?_
    have h01 := chamberMassExtraction_eq_of_massCounterterm_eq ν' _ h'.1
    have h02 := chamberMassExtraction_eq_of_massCounterterm_eq ν' _ h'.2.1
    subst h01 h02
    have hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1) κd (size (L * K')) Set.univ (E₁ - E₂) < ⊤ := by
      rw [sub_eq_add_neg]
      refine (activityNorm_add_le (fun g ↦ activityLegWeight_nonneg (Real.rpow_nonneg he.le _)
        (Real.rpow_nonneg he.le _) _) _ _).trans_lt ?_
      rw [activityNorm_neg]
      exact ENNReal.add_lt_top.2 ⟨hn₁.trans_lt ENNReal.ofReal_lt_top,
        hn₂.trans_lt ENNReal.ofReal_lt_top⟩
    have hsub : ∀ D : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
          (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
          (Fin 3) → ℂ)),
        ((restrictFamily D fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) *
          K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
          (Fin 3) → ℂ)) ↦ extendFamily _ E₁ X ζ.1) -
          restrictFamily D fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) *
            K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
            (Fin 3) → ℂ)) ↦ extendFamily _ E₂ X ζ.1) =
        restrictFamily D fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) *
          K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))))
          (Fin 3) → ℂ)) ↦ extendFamily _ (E₁ - E₂) X ζ.1 :=
      fun D ↦ funext fun _ ↦ funext fun _ ↦ by simp only [restrictFamily, Pi.sub_apply, map_sub]
    rw [activityNorm_restrictFamily,
      chamberSingleScaledCorrection_eq_restrictFamily_connectionDomain w ρ L α bE (L ^ (i + 1)) k
        K' m e αχ ν' 𝒳 p₀ wW wl (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' m₁ he E₁,
      chamberSingleScaledCorrection_eq_restrictFamily_connectionDomain w ρ L α bE (L ^ (i + 1)) k
        K' m e αχ ν' 𝒳 p₀ wW wl (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' m₂ he E₂]
    refine (activityNorm_sub_apply_zero_le hdom _ _).trans (h'.2.2.trans ?_)
    rw [hsub]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne
        (activityNorm_restrictFamily_extendFamily_fst_le _)) (Real.rpow_nonneg he.le _)))
      (Real.rpow_nonneg he.le _))

end EveryRate

end AbelianGauge
