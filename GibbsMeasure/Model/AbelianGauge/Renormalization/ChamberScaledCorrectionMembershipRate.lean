/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionRate

/-!
# The pair correction `E_k^* ∈ K_{k+1}^{x,ℂ}` at every decay rate

[NL1, prop:rgnl-scaled-correction] (QED3.tex 31a47c5 l.12525–12532) on the pair spaces `K_k^x`:
`exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace`
(ChamberScaledCorrectionMembership) states the membership, the norm bound `e^{1/4-6ε}` and the
reality of the restriction of `E_k^*(m_k, 𝓔)` at ONE existential decay rate, the rate of the
analytic theorem of the chain. The print leaves the rate free in the window of
eq:rg-contraction-polymer-parameters (l.10016–10019, `7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`).

* `exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_rate`: the same three
  clauses at EVERY rate of the window; the threshold of `M` and the charge ceiling are chosen after
  the rate.

The proof is the proof of the one-rate theorem on the every-rate analytic theorem
`…_chamberFluctuationLogarithm_le_analytic_of_rate` (ChamberScaledCorrectionRate), with the two
thin layers between them written out in place: the chamber layer (the three per-activity premises
of the analytic theorem read off the membership `𝓔 ∈ K_k^{x,ℂ}`) and the transport layer (the
source frame `τ_k`, `τ(z', z)`, `Λ_c = 3 L^k ⌊L/2⌋` with
`coarseTransportMap_chamber_frame_conditions`). The charge clause and the domain premises carry
no rate. No carrier statement is edited.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5):
  prop:rgnl-scaled-correction (l.12525–12545); eq:rg-contraction-polymer-parameters
  (l.10016–10019); the antiperiodic character (l.948–949).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

section EveryRate

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- WEAKER than the print, said first: the existential frame of the one-rate theorem (for each
rate an existential threshold on the power `M` of `L` and an existential charge ceiling, both
chosen after the rate; that the print's conditions imply them is not shown); the level `k ≥ 1`
(the case `k = 0` is the level-zero correction). The rate is NOT a weakening here: every rate of
the window.

**[NL1, prop:rgnl-scaled-correction] on the pair spaces at EVERY decay rate** (QED3.tex 31a47c5
l.12525–12532: "For `(m, 𝓔) ∈ Ball_k^x(4)`, `E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}`,
`‖E_k^*(m, 𝓔)‖_{k+1}^x ≤ e^{1/4-6ε}`", and "for real data its value belongs to `K_{k+1}^x`"):
with the data and hypotheses of
`exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace`, for EVERY decay rate
`κ_d` with eq:rg-contraction-polymer-parameters (l.10016–10019,
`7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`), every large power `M` of `L` (threshold depending on
`κ_d`), every `0 < ε ≤ 1/200` and every charge below a ceiling (depending on `κ_d`, `M`, `ε`), at
every level `k ≥ 1`: the restriction of `E_k^*(m_k, 𝓔)` to the level-`(k+1)` connection domain lies
in `K_{k+1}^{x,ℂ}`, has norm at most `e^{1/4-6ε}`, and is real for real data. BINDER ORDER: the
fixed parameters (`w`, `ρ`, odd `L ≥ 4^8`, `α`, `θ`, the reflection eigenbasis); `∀ κ_d` with
exactly the window hypotheses; `∀ᶠ M`; `∀ ε`; `∃ ē`; `∀ e ≤ ē`; the level data; the three clauses.
THE TEXT IS A COPY (python): the statement is ChamberScaledCorrectionMembership L531–631 verbatim
except the one line L538, `∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧`,
which reads here `∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof
is L632–713 with the every-rate analytic theorem in place of the transport theorem, the transport
frame and the three per-activity facts written out (as in ChamberScaledCorrection L2516–2552 and
L2904–2920).

HYPOTHESIS ON `L`, named: `4 ^ 8 ≤ L`, beside the print's odd `L ≥ 13` (l.13358) with
`c_fl L^{-3/8+6/200} ≤ 1/16` and `L^{-5/8} ≤ 1/4` (l.13377–13378): that the print's conditions
imply it is not shown. -/
theorem exists_restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_rate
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
      ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3)
        (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
      ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
      restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) ∈
        chamberActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κd
          ((L : ℝ) * M) ∧
      activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
        (restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ 𝓔)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) ∧
      (IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
            (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
        starRingEnd ℂ mₖ = mₖ →
        IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (extendFamily _ (restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M
            ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ 𝓔)))) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hL3 : 3 ≤ L := le_trans (by norm_num) hL8
  have hb₀ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  intro κd hκ hLκ
  obtain ⟨_ϑ, _hϑ, _C, _hC, _CV, _hCV, _CC, _hCC, _CP, _γP, _hCP, _hγP, _hγP1, hev₀⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic_of_rate
      w ρ hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  have hev := hev₀ κd hκ hLκ
  have hch := eventually_isChargeConjugate_chamberScaledCorrection_seam w ρ hw hρ hw0 hw3 hρ1 L hL
    hL8 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, 1 ≤ i ∧ M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦
      ⟨j - 1, by omega, by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩)
  refine ((hev.and hch).and hpow).mono fun M hM ↦ ?_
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
    hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀ αχ hχ mₖ 𝓔 h𝓔 hn hm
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
  have hcg := hē₂.2 e he he₂ (k := k) (K' := K') m e ν' 𝒳 p₀ wW wl hwW hK' hK'o hk h𝒴 hm0 hm1
    (abs_of_pos he) hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀ hχ mₖ 𝓔 h𝓔
  have hnorm : activityNorm (fun g : ActivityLeg (L * L ^ k * (L ^ (i + 1) * K'))
        (L * L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
      (connectionDomain (ι := Fin 3) (L * L ^ k) (L ^ (i + 1) * K') (L ^ (i + 1))
        ((L : ℝ) * (L ^ (i + 1) : ℕ)) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
    refine (H.2.2.1 αχ mₖ 𝓔 (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h𝓔)
      (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔)
      (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) hn hm).elim fun m₀ hm₀ ↦ ?_
    have h0 := chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔 hm₀.1
    subst h0
    exact hm₀.2.2
  have hK3 : count₀ * e ^ ε ≤ ((L ^ (i + 1) : ℕ) : ℝ) ^ 3 :=
    hK.trans (one_le_pow₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))))
  have han := isAnalyticOn_chamberScaledCorrection_of_chain_ball w ρ L α bE (L ^ (i + 1)) k K' m e
    αχ ν' 𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳' mₖ 𝓔 H.2.1
    (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h𝓔)
    (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔)
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) hn hm hL3 (hL.pow.mul hL.pow) hK'
    he (by linarith) hθ0 hc (by linarith only [hκ, decay₀_nonneg])
    (hCT ▸ (reconstructionRowConstant_pos L hb₀).le) hν' hν'M hK3
  have hM9 : 9 ≤ L ^ (i + 1) := (Nat.pow_le_pow_left hL3 2).trans (Nat.pow_le_pow_right
    (by omega) (by omega))
  refine ⟨restrictFamily_chamberScaledCorrection_mem_chamberActivitySpace_of_clauses w ρ hL hL3 hi
    hK' hK'o α m he he1 hε.le (by linarith) hθ0 hχ ν' mₖ h𝓔 𝒳 hbE p₀ wW wl 𝒴 Λp 𝒳' h𝒳 h𝒴 hΛp
    h𝒳' hcharge hr₁ (hZ k (L ^ (i + 1)) K' hM9 p₀ (Fact.out : 0 < p₀).le hp₀) hc han
    (hnorm.trans_lt ENNReal.ofReal_lt_top) hcg, ?_, fun hr hmk ↦ ?_⟩
  · rw [activityNorm_restrictFamily]
    exact hnorm
  · have hK2 : 2 * (L + 2) ≤ L * K' :=
      (show 2 * (L + 2) ≤ L * 13 by omega).trans (Nat.mul_le_mul_left L hK')
    exact (isRealFamily_chamberScaledCorrection_seam_of_mem_chamberRealActivitySpace w ρ L α bE
      (L ^ (i + 1)) k K' m e hχ hL hL.pow hK'o hK2 ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' he
      (E := ⟨𝓔, h𝓔.1⟩) ⟨hr, h𝓔⟩ hmk _).extendFamily_restrictFamily
      fun ζ hζ ↦ neg_star_mem_connectionDomain hζ

end EveryRate

end AbelianGauge
