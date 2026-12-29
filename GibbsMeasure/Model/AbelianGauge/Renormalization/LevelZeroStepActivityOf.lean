/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionOf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLocalityOf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionSymmetryOf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLatticeOf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProjectedFluctuationFamilyClosure

/-!
# The outgoing activity of the level-zero step at a weakened photon fluctuation family

QED3.tex 31a47c5, thm:rgnl-current-step (l.12695–12742) at `k = 0`: "Moreover `𝓔⁺ ∈ K_{k+1}^x`"
with eq:rgnl-activity-step-bound (l.12717–12722) at `𝓔 = 0`, for the outgoing activity
`𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)` (l.12730–12733) read at a photon fluctuation family `Z` of
`IsWeakenedFluctuationFamily` (the composite field of eq:rgnl-weakened-photon, l.11271–11276, at
`k = 0`) in the place of the torus's own. ROUTE: the step generalised in the photon fluctuation
family only, NARROWER THAN THE PRINT (prop:rgcov-projected-system, l.12941–13054, is printed for
kernel systems of both kinds); the determinant term is the torus's own.

* `exists_chargeCeiling_restrictFamily_levelZeroScaledCorrectionOf_mem_chamberActivitySpace`,
  `exists_chargeCeiling_levelZeroScaledCorrectionOf_mem_chamberRealActivitySpace`: `E_0^* ∈ K_1^x`
  with `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` at every family of the predicate at the chain's radii
  (`r = M^{1/54}`, `p_{0,0} = (-log e)^p`), below one charge ceiling independent of the volume and
  of the family.
* `exists_chargeCeiling_levelZeroStepActivityOf_mem_chamberRealActivitySpace`: **`𝓔⁺ ∈ K_1^x` with
  the bound at such a family** (the twin of
  `exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`; it does not need
  `θ < 1`, which the source reads only through the photon constants of the torus's own family).
* `exists_chargeCeiling_projected_levelZeroStepActivityOf_mem_chamberRealActivitySpace`: the same at
  the projection `projectedFluctuationFamily hL h` of the torus's own family on a top torus with
  block count `K''`, `K' ∣ K''`, `K''` odd: the family of the predicate by
  `exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_weakenedBasisFluctuation` (same
  radii and charge, the photon constants of the TOP torus's own family, uniform in the block
  counts), under one ceiling independent of `K'` and `K''`.

As statements about the printed `𝓔⁺` these carry the labels of their source (the determinant
convention, the identity of the scaled correction with the printed `E_0^*`); nothing here is a
step of the print's proof until the agreement of the top flow with the flow at the projected
sequence exists.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

section LevelZeroMembershipOf

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **`E_0^* ∈ K_1^{x,ℂ}` at a weakened photon fluctuation family**
(`exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace` with a
family `Z` of `IsWeakenedFluctuationFamily` at level `0`, radius `M^{1/54}`, box radius
`(-log e)^p`, charge `e`, exponent `ε`, Hölder exponent `θ` and the reflection eigenbasis `bE`, in
the place of the torus's own; QED3.tex 31a47c5 l.12526–12528 at `k = 0`): with the same data and
ONE ceiling independent of `K'` and of the family, the restriction of `E_0^*` at `Z` to the
level-`1` connection domain belongs to `chamberActivitySpace`. The clauses read from `Z`:
`differentiable`, `isLocallyRegular`, `dependsOn` (holomorphy and norm), `map_smul` with the
continuity (charge), `linkMap_blockSymm` (lattice). -/
theorem exists_chargeCeiling_restrictFamily_levelZeroScaledCorrectionOf_mem_chamberActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i)
    (hw6 : w (Fin.last 3) = 6) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ}
    (hθ0 : 0 ≤ θ) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis bE) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K']
          (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
            ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
              LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
          IsWeakenedFluctuationFamily L 0 M K' bE ((M : ℝ) ^ (1 / 54 : ℝ)) ((-Real.log e) ^ p) e ε
            θ Z →
        ∀ (m : ℝ), 0 ≤ m → 13 ≤ K' → Odd K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (levelZeroScaledCorrectionOf chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 Z ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ∈
          chamberActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ
            ((L : ℝ) * M) := by
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  filter_upwards [exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrectionOf w ρ hρ hρ1 hw0 hw6
    hκ L hL hL5 hLκ hbL hθ0 bE, exists_chargeCeiling_levelZeroFiniteBoundsOf w ρ hρ hρ1 hw0 hw6
    hκ L hL hL5 hLκ hbL hθ0 bE, hpow] with M hH hF hj
  intro _ ε p hε hε'
  obtain ⟨ē₁, hē₁, H₁⟩ := hH ε p hε hε'
  obtain ⟨ē₂, hē₂, H₂⟩ := hF ε p hε hε'
  obtain ⟨j, hj2, hMj⟩ := hj
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun e he he' Γ hΓ hΓΓ hanti K' _ Z hZ m hm hK' hK'o α hα αχ hχ
    m' hm' _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳c h𝒴c hΛc h𝒳'c _ wl _ _ hwl ↦ ?_⟩
  have hw := levelZeroWindow_of_eq_pow hL hL5 hj2 hMj (by omega : 4 ≤ K')
  have hMo : Odd M := hMj ▸ hL.pow
  have h2L : 2 * L ≤ L ^ 0 * M := by have := hw.2.2.2; omega
  have h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ by
    have hc := (h𝒳c X).1 hX
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    exact ⟨⟨x, Finset.mem_coe.1 hx⟩, hc⟩
  have h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected := fun Y hY ↦ (h𝒴c Y).1 hY
  have h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ (h𝒳'c X).1 hX
  have han := H₁ e he (he'.trans (min_le_left _ _)) Γ hΓ hΓΓ hanti K' Z hZ m hm hK' α hα αχ m' hm' 𝒳
    h𝒳 wl hwl h𝒴 hΛc 𝒳' rfl
  obtain ⟨lblk, hlblk⟩ := exists_lblk (L := L) (N := M * K') (K := L * K') (M := M) (κb := κb)
  have hfin := (H₂ e he (he'.trans (min_le_right _ _))).2.2.2 Γ hΓ hΓΓ hanti K' Z hZ m hm hK' α hα
    αχ
    m' hm' 𝒳 h𝒳 wl hwl h𝒴 hΛc h𝒳' lblk hlblk rfl
  have he₁ : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
  exact restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn (hL.mul hL.pow) hMo he₁ hθ0 han
    (isLocal_levelZeroScaledCorrectionOf chamberGamma w ρ _ L m Γ bL _ e α αχ m' 𝒳 Z _ wl 𝒴 Λ 𝒳')
    (fun X ζ ζ' h ↦ isReadLocal_levelZeroScaledCorrectionOf chamberGamma w ρ m Γ bL e α αχ hL hw.1
      hw.2.1 hw.2.2.1 hw.2.2.2 m' 𝒳 Z _ wl 𝒴 Λ 𝒳' X ζ ζ' h.2.2)
    (lt_of_le_of_lt hfin ENNReal.ofReal_lt_top)
    (isGaugeCovariant_levelZeroScaledCorrectionOf chamberGamma w ρ m Γ bL e α αχ hL hw.1 hw.2.1
      hw.2.2.1 hw.2.2.2 m' 𝒳 Z _ wl 𝒴 Λ 𝒳' (L * L ^ 0) _)
    (isChargeConjugate_levelZeroScaledCorrectionOf_antiperiodic w ρ m Γ bL e α hχ hL hMo hK'o h2L
      m' h𝒳c h𝒴c hΛc Z hZ.map_smul hZ.continuous_apply _ wl 𝒳' _)
    (isLatticeCovariant_levelZeroScaledCorrectionOf_spinGroup w ρ m Γ bL e α hχ hL hMo hK'o hw.1
      hw.2.1 hw.2.2.1 m' h𝒳c h𝒴c hΛc h𝒳'c hb hZ _ wl _)
    (fun X ζ T hT ↦ repr_levelZeroScaledCorrectionOf_eq_zero_of_card_ne chamberGamma w ρ _ _ L m Γ
      bL _ e α αχ m' 𝒳 Z _ wl 𝒴 Λ 𝒳' X ζ T hT)

/-- **`E_0^* ∈ K_1^x` with `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` at a weakened photon fluctuation family**
(`exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace` with a family `Z`
of `IsWeakenedFluctuationFamily` at level `0` at the chain's radii, in the place of the torus's
own; QED3.tex 31a47c5 l.12526–12532 at `k = 0`): ONE ceiling independent of `K'` and of the
family; reality from the clauses `map_smul` and `star_apply`. -/
theorem exists_chargeCeiling_levelZeroScaledCorrectionOf_mem_chamberRealActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i)
    (hw6 : w (Fin.last 3) = 6) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ}
    (hθ0 : 0 ≤ θ) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis bE) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
        ∀ (K' : ℕ) [NeZero K']
          (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
            ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
              LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
          IsWeakenedFluctuationFamily L 0 M K' bE ((M : ℝ) ^ (1 / 54 : ℝ)) ((-Real.log e) ^ p) e ε
            θ Z →
        ∀ (m : ℝ), 0 ≤ m → 13 ≤ K' → Odd K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) → starRingEnd ℂ m' = m' →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ
            κ ((L : ℝ) * M),
          E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
              θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (levelZeroScaledCorrectionOf chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m
              chamberGammaFive bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              αχ m' 𝒳 Z ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ∧
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
            E.1 ≤ ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  have hanti : ∀ μ, chamberGammaFive * chamberGamma μ * chamberGammaFive = -chamberGamma μ :=
    fun μ ↦ by
      rw [chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
        chamberGammaFive_mul_self, Matrix.mul_one]
  filter_upwards [
    exists_chargeCeiling_restrictFamily_levelZeroScaledCorrectionOf_mem_chamberActivitySpace w ρ hρ
      hρ1 hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 hb,
    exists_chargeCeiling_levelZeroFiniteBoundsOf w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 bE,
    hpow] with M hK hF hj
  intro _ ε p hε hε'
  obtain ⟨ē₁, hē₁, H₁⟩ := hK ε p hε hε'
  obtain ⟨ē₂, hē₂, H₂⟩ := hF ε p hε hε'
  obtain ⟨j, -, hMj⟩ := hj
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun e he he' K' _ Z hZ m hm hK' hK'o α hα αχ hχ m' hm' hreal
    _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳c h𝒴c hΛc h𝒳'c _ wl _ _ hwl ↦ ?_⟩
  have hMo : Odd M := hMj ▸ hL.pow
  have h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ by
    have hc := (h𝒳c X).1 hX
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    exact ⟨⟨x, Finset.mem_coe.1 hx⟩, hc⟩
  have h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected := fun Y hY ↦ (h𝒴c Y).1 hY
  have h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ (h𝒳'c X).1 hX
  have hmem := H₁ e he (he'.trans (min_le_left _ _)) chamberGammaFive isHermitian_chamberGammaFive
    chamberGammaFive_mul_self hanti K' Z hZ m hm hK' hK'o α hα αχ hχ m' hm' h𝒳c h𝒴c hΛc h𝒳'c wl hwl
  obtain ⟨lblk, hlblk⟩ := exists_lblk (L := L) (N := M * K') (K := L * K') (M := M) (κb := κb)
  have hfin := (H₂ e he (he'.trans (min_le_right _ _))).2.2.2 chamberGammaFive
    isHermitian_chamberGammaFive chamberGammaFive_mul_self hanti K' Z hZ m hm hK' α hα αχ m' hm' 𝒳
      h𝒳
    wl hwl h𝒴 hΛc h𝒳' lblk hlblk rfl
  exact exists_mem_chamberRealActivitySpace_restrictFamily hmem
    (isRealFamily_extendFamily_restrictFamily_levelZeroScaledCorrectionOf_seam w ρ _ _ L m bL e α hχ
      hL hMo hK'o hreal 𝒳 Z hZ.map_smul hZ.star_apply _ wl 𝒴 Λ 𝒳' _ _ _ _ _ _ _) hfin

end LevelZeroMembershipOf

section StepActivityOf

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **S1: `𝓔⁺ ∈ K_1^x` with eq:rgnl-activity-step-bound at `k = 0`, at a weakened photon
fluctuation family** (the twin of
  `exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`:
every binder of that statement in its order, `θ < 1` dropped (unused), and after the volume
`K'` every family `Z` of `IsWeakenedFluctuationFamily` at level `0`, polydisc radius `M^{1/54}`,
box radius `(-log e)^p`, charge `e`, exponent `ε`, Hölder exponent `θ` and the reflection
eigenbasis `bE`; QED3.tex 31a47c5 l.12717–12722, l.12730–12733): the family
`𝓛δE_0^det + E_0^*(m', 0)` with `E_0^*` read at `Z` (`levelZeroScaledCorrectionOf`), restricted to
the level-`1` connection domain, is the family of an element of `K_1^x` of norm at most
`(L^{1/2} e)^{1/4-2ε} + e^{1/4-6ε}`. ONE ceiling `ē`, independent of `K'` and of the family. The
determinant term is the torus's own (the determinant fold at `k = 0`); the labels of the source
statement on the determinant convention and the printed `E_0^*` stand. -/
theorem exists_chargeCeiling_levelZeroStepActivityOf_mem_chamberRealActivitySpace
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis bE)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (p : ℝ),
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
        e ^ (2 * ε) ≤ 1 →
      ∀ (K' : ℕ) [NeZero K']
          (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
            ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
              LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
          IsWeakenedFluctuationFamily L 0 M K' bE ((M : ℝ) ^ (1 / 54 : ℝ)) ((-Real.log e) ^ p) e ε
            θ Z →
        ∀ (m : ℝ), 0 ≤ m → m ≤ 1 → 13 ≤ K' → Odd K' →
        (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) → starRingEnd ℂ m' = m' →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ
            κ ((L : ℝ) * M),
          E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
              θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (fun Y ζ ↦ reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K')) f
                (connectionScale L (L ^ 0) (M * K'))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L M K' 0 m e αχ) X ζ)) Y ζ +
              levelZeroScaledCorrectionOf chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m
                chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 Z ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y ζ) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
            E.1 ≤ ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) +
              e ^ (1 / 4 - 6 * ε)) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace
      hρ hρ1 L hL hL5 hε hε1 hαh0 hαh1
  refine ⟨γd, hγd, a', ha', hZ, ?_⟩
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hκ0 : decay₀ ≤ κ := by linarith
  have hκL : κ ≤ L * (κ - decay₀ - 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L) hd₀]
  obtain ⟨ē₀, hē₀, H₀⟩ := H κ hκ0 hκL
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  have hthr : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop,
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (M : ℝ) := by
    refine Filter.eventually_map.2 ?_
    have ht : Tendsto (fun j : ℕ ↦ (L : ℝ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1 < L by omega))
    filter_upwards [ht.eventually_ge_atTop
      (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2))] with j hj
    show fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ ((L ^ j : ℕ) : ℝ)
    exact_mod_cast hj
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  filter_upwards [exists_chargeCeiling_levelZeroScaledCorrectionOf_mem_chamberRealActivitySpace
    ![6, 6 * √2, 6 * √2, 6] ρ hρ hρ1 hw0 rfl hκ L hL hL5 hLκ (bL := (L : ℝ)⁻¹) (by positivity)
    hθ0 hb, hthr, hpow] with M hR hM hj
  intro _ p
  obtain ⟨ē₁, hē₁, H₁⟩ := hR ε p hε hε1
  obtain ⟨j, hj2, hMj⟩ := hj
  have hM' : M = L * L ^ (j - 1) := by
    rw [hMj, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have hLM : L ∣ M := ⟨_, hM'⟩
  have hoddM : Odd (M / L) := by
    rw [hM', Nat.mul_div_cancel_left _ (NeZero.pos L)]
    exact hL.pow
  have h4 : 4 * L < M := by
    have h := pow_le_pow_right₀ (show 1 ≤ L by omega) hj2
    rw [← hMj, pow_two] at h
    nlinarith [Nat.mul_le_mul_right L hL5]
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_levelZeroDeterminantGain hε (M : ℝ)
  refine ⟨min ē₀ (min ē₁ ē₃), lt_min hē₀ (lt_min hē₁ hē₃), fun e he heē CF CPph γw hγw hCF hc K'
    _ Z hZ m hm hm1 hK' hK'o hℓ α hα αχ hχ m' hm' hreal _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳 h𝒴 hΛ h𝒳' _ wl _ _ hwl G
      f ↦
    ?_⟩
  obtain ⟨hv, heε, hgain⟩ := H₃ e he (heē.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hm1' : m ≤ 1 / ((L ^ 0 : ℕ) : ℝ) := by
    rw [pow_zero, Nat.cast_one, div_one]
    exact hm1
  obtain ⟨hmemD, hnormD, hrealD⟩ := H₀ CF CPph γw hγw hCF M K' hLM hoddM h4 hM hK'o hK' 0 m hm
    hm1' e he (heē.trans (min_le_left _ _)) hv heε hgain hℓ θ hθ0 αχ
    (exp_sq_eq_one_of_antiperiodic hχ) f 𝒳' h𝒳'
  obtain ⟨E₁, hE₁, hE₁eq, hE₁n⟩ := H₁ e he
    (heē.trans ((min_le_right _ _).trans (min_le_left _ _))) K' Z hZ m hm hK' hK'o α hα αχ hχ m' hm'
    hreal h𝒳 h𝒴 hΛ h𝒳' wl hwl
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hw : 0 ≤ fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    activityLegWeight_nonneg (Real.rpow_pos_of_pos he' _).le (Real.rpow_pos_of_pos he' _).le _
  have hdet : 8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
      determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤
      ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) := by
    have hsplit : e ^ (1 / 4 : ℝ) = e ^ (2 * ε) * e ^ (1 / 4 - 2 * ε) := by
      rw [← Real.rpow_add he]
      congr 1
      ring
    have hpos : 0 ≤ e ^ (1 / 4 - 2 * ε) := (Real.rpow_pos_of_pos he _).le
    have hLe : e ≤ (L : ℝ) ^ (1 / 2 : ℝ) * e :=
      le_mul_of_one_le_left he.le (Real.one_le_rpow hL1 (by norm_num))
    calc 8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ)
        = (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (2 * ε)) *
            e ^ (1 / 4 - 2 * ε) := by
          rw [hsplit]
          ring
      _ ≤ 1 * e ^ (1 / 4 - 2 * ε) := mul_le_mul_of_nonneg_right hc hpos
      _ = e ^ (1 / 4 - 2 * ε) := one_mul _
      _ ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) :=
          Real.rpow_le_rpow he.le hLe (by linarith)
  obtain ⟨E₂, hE₂, hE₂eq, hE₂n⟩ := exists_mem_chamberRealActivitySpace_restrictFamily hmemD
    hrealD ((activityNorm_restrictFamily _).symm.trans_le hnormD)
  refine ⟨E₂ + E₁, add_mem hE₂ hE₁, ?_, ?_⟩
  · rw [Submodule.coe_add, hE₂eq, hE₁eq]
    rfl
  · rw [Submodule.coe_add, ENNReal.ofReal_add (Real.rpow_pos_of_pos he' _).le
      (Real.rpow_pos_of_pos he _).le]
    exact (activityNorm_add_le hw _ _).trans
      (add_le_add (hE₂n.trans (ENNReal.ofReal_le_ofReal hdet)) hE₁n)

/-- **A constant times the logarithm of the parameter radius `r = M^{1/54}` is eventually below
any positive multiple of the block side** (the photon-weakening-scale conditions
`n log r ≤ γ M` of QED3.tex 31a47c5 l.6071 at `r = M^{α₀}`, `α₀ = 1/54`, l.20914): for every real
`c`, every `γ > 0` and `L > 1`, `c log M^{1/54} ≤ γ M` for every sufficiently large power `M` of
`L` (`log x = o(x)`). -/
theorem eventually_mul_log_rpow_le_map_pow (c : ℝ) {γ : ℝ} (hγ : 0 < γ) {L : ℕ} (hL : 1 < L) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, c * Real.log ((M : ℝ) ^ (1 / 54 : ℝ)) ≤ γ * M := by
  have hLt : Tendsto (fun j : ℕ ↦ ((L ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hL)
  have hq : |c| * (γ / (|c| + 1)) ≤ γ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  have hb : ∀ᶠ x : ℝ in atTop, |c| * |Real.log x| ≤ γ * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < γ / (|c| + 1) by positivity),
      eventually_ge_atTop 0] with x hx hx0
    simp only [Real.norm_eq_abs, id, abs_of_nonneg hx0] at hx
    calc |c| * |Real.log x| ≤ |c| * (γ / (|c| + 1) * x) :=
          mul_le_mul_of_nonneg_left hx (abs_nonneg c)
      _ = |c| * (γ / (|c| + 1)) * x := by ring
      _ ≤ γ * x := mul_le_mul_of_nonneg_right hq hx0
  refine Filter.eventually_map.2 ?_
  filter_upwards [hLt.eventually hb, hLt.eventually_ge_atTop 1] with j hj hj1
  have hlog0 : 0 ≤ Real.log ((L ^ j : ℕ) : ℝ) := Real.log_nonneg hj1
  calc c * Real.log (((L ^ j : ℕ) : ℝ) ^ (1 / 54 : ℝ))
      = c * (1 / 54 * Real.log ((L ^ j : ℕ) : ℝ)) := by
        rw [Real.log_rpow (by linarith)]
    _ ≤ |c| * (1 / 54 * Real.log ((L ^ j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ ≤ |c| * |Real.log ((L ^ j : ℕ) : ℝ)| := by
        rw [abs_of_nonneg hlog0]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
    _ ≤ γ * ((L ^ j : ℕ) : ℝ) := hj

/-- **S1 at the projected family: `𝓔⁺ ∈ K_1^x` with the bound, with `E_0^*` read at the
projection of the top torus's own photon family** (QED3.tex 31a47c5 l.12717–12733 at `k = 0` on
the smaller torus of block count `K'`, the photon family projected from the torus of block count
`K''` as l.12953–12972 and l.13494–13500 instruct; NARROWER THAN THE PRINT: the photon family
  only): with the binders of
`exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace` and, after the volume
`K'`, every odd `K''` with `K' ∣ K''`, the family `𝓛δE_0^det + E_0^*(m', 0)` with `E_0^*` at
`projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ 0) L M (L K'') M K'' 0 bE)`
restricted to the level-`1` connection domain is the family of an element of `K_1^x` of norm at
most `(L^{1/2} e)^{1/4-2ε} + e^{1/4-6ε}`, below ONE ceiling `ē` independent of `K'` and `K''`.
Proof: `exists_chargeCeiling_levelZeroStepActivityOf_mem_chamberRealActivitySpace` at the
projection, which is a family of the predicate at `r = M^{1/54}`, `p_{0,0} = (-log e)^p` by
`exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_weakenedBasisFluctuation` (its
photon constants `C`, `γ` are those of the top torus's own family, uniform in the block counts;
its conditions `n log r ≤ γ M / 2` hold for large `M`, `eventually_mul_log_rpow_le_map_pow`, and
`(-log e)^p ≤ e^{-ε/4}`, `2 C r^n e^{ε/4} ≤ 1` below a second ceiling depending on `M` and `p`
only). -/
theorem exists_chargeCeiling_projected_levelZeroStepActivityOf_mem_chamberRealActivitySpace
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis bE)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (p : ℝ),
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
        e ^ (2 * ε) ≤ 1 →
      ∀ (K' : ℕ) [NeZero K'] (K'' : ℕ) [NeZero K''] (h : K' ∣ K''), Odd K'' →
        ∀ (m : ℝ), 0 ≤ m → m ≤ 1 → 13 ≤ K' → Odd K' →
        (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) → starRingEnd ℂ m' = m' →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ
            κ ((L : ℝ) * M),
          E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
              θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (fun Y ζ ↦ reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K')) f
                (connectionScale L (L ^ 0) (M * K'))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L M K' 0 m e αχ) X ζ)) Y ζ +
              levelZeroScaledCorrectionOf chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m
                chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 (projectedFluctuationFamily hL h
                  (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE))
                ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y ζ) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
            E.1 ≤ ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) +
              e ^ (1 / 4 - 6 * ε)) := by
  obtain ⟨γd, hγd, a', ha', hZr, H⟩ :=
    exists_chargeCeiling_levelZeroStepActivityOf_mem_chamberRealActivitySpace ρ hρ hρ1 hκ L hL hL5
      hLκ hθ0 hb hε hε1 hαh0 hαh1
  obtain ⟨C, γ, -, hγ, HP⟩ :=
    exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_weakenedBasisFluctuation hL hθ0
      hθ1 bE
  refine ⟨γd, hγd, a', ha', hZr, ?_⟩
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  filter_upwards [H, hpow, eventually_mul_log_rpow_le_map_pow (minimizerParamCount (Fin 3))
    (half_pos hγ) hL1, eventually_mul_log_rpow_le_map_pow (rootParamCount (Fin 3))
    (half_pos hγ) hL1] with M hM hj hl₁ hl₂
  intro _ p
  obtain ⟨ē₁, hē₁, H₁⟩ := hM p
  obtain ⟨j, hj2, hMj⟩ := hj
  have hM1 : (1 : ℝ) ≤ M := by
    rw [hMj, Nat.cast_pow]
    exact one_le_pow₀ hL1'
  have hr : 1 ≤ (M : ℝ) ^ (1 / 54 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    ((eventually_neg_log_rpow_le (p := p) hε).and (eventually_mul_rpow_le
      (2 * (C * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ (minimizerParamCount (Fin 3) +
        rootParamCount (Fin 3)))) one_pos (by positivity : (0 : ℝ) < ε / 4)))
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun e he heē CF CPph γw hγw hCF hc K' _ K'' _ h hK'' m hm
    hm1 hK' hK'o hℓ α hα αχ hχ m' hm' hreal _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳 h𝒴 hΛ h𝒳' _ wl _ _ hwl G f ↦ ?_⟩
  obtain ⟨⟨hp0, hp⟩, hch⟩ := H₂ e he (heē.trans (min_le_right _ _))
  have hMo : Odd M := hMj ▸ hL.pow
  have h9 : 9 ≤ L ^ 0 * M := by
    rw [pow_zero, one_mul, hMj]
    exact le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left hL5 2))
      (Nat.pow_le_pow_right (by omega) hj2)
  have hM2 : 2 ≤ M := by
    have h9' := h9
    rw [pow_zero, one_mul] at h9'
    omega
  have hK2 : 2 ≤ L * K' := le_trans (by norm_num : 2 ≤ 1 * 13) (Nat.mul_le_mul (by omega) hK')
  have hl₂' : (rootParamCount (Fin 3) : ℝ) * Real.log ((M : ℝ) ^ (1 / 54 : ℝ)) ≤
      γ / 2 * (L * M) :=
    hl₂.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg M) hL1')
      (half_pos hγ).le)
  have hZ := HP M K' K'' 0 h hMo hK'' h9 hK2 hM2 _ hr hl₁ hl₂' he hp0.le hp hch
  exact H₁ e he (heē.trans (min_le_left _ _)) CF CPph γw hγw hCF hc K' _ hZ m hm hm1 hK' hK'o hℓ
    α hα αχ hχ m' hm' hreal h𝒳 h𝒴 hΛ h𝒳' wl hwl f

end StepActivityOf

end AbelianGauge
