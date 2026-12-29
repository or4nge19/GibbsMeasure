/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteBoundsOf

/-!
# The level-zero finite bounds and the holomorphy of `E_0^*` below one charge ceiling, at a
weakened photon fluctuation family

`exists_chargeCeiling_levelZeroFiniteBounds` and
`exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrection` (QED3.tex 31a47c5: prop:rgnl-finite-
bounds l.11822–11824, the holomorphy of `E_0^#` l.12579, prop:rgnl-scaled-correction
l.12526–12530, at `k = 0`) at a family `Z` of `IsWeakenedFluctuationFamily` at level `0`, at the
chain's polydisc radius `r = M^{1/54}`, box radius `p_{0,0} = (-log e)^p`, charge `e`, exponent `ε`
and Hölder exponent `θ`, in the place of the torus's own photon family. The family enters only
through its clauses `differentiable`, `isLocallyRegular`, `dependsOn` and its continuity in the box
coordinates (`IsWeakenedFluctuationFamily.continuous_apply`). The charge ceiling is that of the
source with the photon constants left out: the photon bound is the clause `isLocallyRegular`, so
no photon constant enters (the fermion constants and the conditions of
`exists_chargeCeiling_levelZeroFiniteBounds_conditions` are those of the source).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

section LevelZeroChargeCeilingFormOf

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **eq:rgnl-F-bound, the holomorphy of `E_0^#` and the norm of `E_0^*` at `k = 0` below
one charge ceiling, at a weakened photon fluctuation family**
(`exists_chargeCeiling_levelZeroFiniteBounds` with a family `Z` of `IsWeakenedFluctuationFamily`
at level `0`, radius `M^{1/54}`, box radius `(-log e)^p`, charge `e`, exponent `ε` and Hölder
exponent `θ`, in the place of the torus's own family; QED3.tex 31a47c5 l.11822–11824, l.12579,
l.12526–12530): with the same fixed data and quantifiers, every large power `M` of `L`, every
`ε, p` and ONE charge ceiling `ē > 0` (independent of `K'` and of the family), for every
`0 < e ≤ ē` the box radius `(-log e)^p` is positive and for every `K'` and every such family the
three clauses hold at `Z`: (a) `‖F(z, Y)‖_{(h_0/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε}
e^{-(κ-2κ₀-2) d_M(Y)}`; (b) `E_0^#` at `Z` holomorphic on `R̃_0^- × 𝔛_0`; (c)
`‖E_0^*‖_1^x ≤ e^{1/4-6ε}` at `Z` on the level-`1` connection domain. The photon bound is the
clause `isLocallyRegular`; no photon constant is chosen. -/
theorem exists_chargeCeiling_levelZeroFiniteBoundsOf (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i) (hw6 : w (Fin.last 3) = 6) {κ : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ} (hθ0 : 0 ≤ θ)
    {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē → 0 < (-Real.log e) ^ p ∧
      (∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K']
          (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
            ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
              LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
          IsWeakenedFluctuationFamily L 0 M K' bE ((M : ℝ) ^ (1 / 54 : ℝ)) ((-Real.log e) ^ p) e ε
            θ Z →
        ∀ (m : ℝ), 0 ≤ m → ∀ α : ℝ, 0 ≤ α →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
        ∀ Y : Finset (Fin 3 → ZMod (L * K')), ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected →
        ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          Set.Icc (-(-Real.log e) ^ p) ((-Real.log e) ^ p)),
          weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M *
                K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
            (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48)
              (fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
              (ofLex g))
            (levelZeroFiniteActivity chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              L m' (Z fun c ↦ (z c : ℝ))
              𝒳 ζ Y) ≤
            36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
              Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y)) ∧
      (∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K']
          (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
            ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
              LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
          IsWeakenedFluctuationFamily L 0 M K' bE ((M : ℝ) ^ (1 / 54 : ℝ)) ((-Real.log e) ^ p) e ε
            θ Z →
        ∀ (m : ℝ), 0 ≤ m → ∀ α : ℝ, 0 ≤ α →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        IsAnalyticOn (splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
          levelZeroFluctuationLogarithmOf chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α m'
            𝒳 Z ((-Real.log e) ^ p) wl 𝒴 Λ X ζ) ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K']
          (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
            ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
              LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
          IsWeakenedFluctuationFamily L 0 M K' bE ((M : ℝ) ^ (1 / 54 : ℝ)) ((-Real.log e) ^ p) e ε
            θ Z →
        ∀ (m : ℝ), 0 ≤ m → 13 ≤ K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ), ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Fin 3 → ZMod (L * K')),
        (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ) →
        ∀ {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))},
        dom' = connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) →
        activityNorm (fun j : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size K') dom'
          (levelZeroScaledCorrectionOf chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 Z ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  have hκa : decay₀ ≤ κ - decay₀ - 1 := by linarith
  obtain ⟨κ₉, -, -, Hcond⟩ := exists_chargeCeiling_levelZeroFiniteBounds_conditions
  obtain ⟨Ga, hGa, CVa, hCVa, CCa, hCCa, Ha⟩ :=
    exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain_of_differentiable w ρ hρ
      hw0 L hL hbL
  obtain ⟨Gb, hGb, CVb, hCVb, CCb, hCCb, Hb⟩ :=
    exists_isAnalyticOn_levelZeroFluctuationLogarithmOf_splitGaugeDomain_of_photon w ρ hρ hw0 L hL
      hbL
  obtain ⟨Gc, hGc, CVc, hCVc, CCc, hCCc, Hc⟩ :=
    exists_activityNorm_levelZeroScaledCorrectionOf_le_of_photon w ρ hρ hw0 L hL hbL
  have hGa' : Ga ≤ max Ga (max Gb Gc) := le_max_left _ _
  have hGb' : Gb ≤ max Ga (max Gb Gc) := (le_max_left _ _).trans (le_max_right _ _)
  have hGc' : Gc ≤ max Ga (max Gb Gc) := (le_max_right _ _).trans (le_max_right _ _)
  have hVa' : CVa ≤ max CVa (max CVb CVc) := le_max_left _ _
  have hVb' : CVb ≤ max CVa (max CVb CVc) := (le_max_left _ _).trans (le_max_right _ _)
  have hVc' : CVc ≤ max CVa (max CVb CVc) := (le_max_right _ _).trans (le_max_right _ _)
  have hCa' : CCa ≤ max CCa (max CCb CCc) := le_max_left _ _
  have hCb' : CCb ≤ max CCa (max CCb CCc) := (le_max_left _ _).trans (le_max_right _ _)
  have hCc' : CCc ≤ max CCa (max CCb CCc) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨cγ, hcγ1, -, -, hev⟩ := (Hcond L hL hL5).2 κb (max Ga (max Gb Gc))
    (max CVa (max CVb CVc)) (max CCa (max CCb CCc)) 0 2 (hGa.trans hGa') (hCVa.trans hVa')
    (hCCa.trans hCa') two_pos 1 one_pos (by norm_num)
  filter_upwards [hev, eventually_le_rpow_sub_one_map_pow
    (Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst))) (by omega : 1 < L)]
    with M hM hMκ
  intro _ ε p hε hε'
  obtain ⟨hdvd, hodd, h4L, hL2, h3ML, hRM, hr1, hrsc, -, -, hCw⟩ := hM
  obtain ⟨-, hr8, hCwcγ, -, hall⟩ := hCw 0 _ rfl
  obtain ⟨ē₁, hē₁, he₁⟩ := hall ε p hε hε'
  obtain ⟨ē₂, hē₂, he₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_levelZeroScaled_smallCharge κ L hε hε')
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun e he he' ↦ ?_⟩
  obtain ⟨he1, hcL, hqθ, hsmall, h96, h88, h112, -, -, hp0, -, -⟩ :=
    he₁ e he (he'.trans (min_le_left _ _))
  obtain ⟨hcS, hcSL⟩ := he₂ e he (he'.trans (min_le_right _ _))
  have hM' : L ^ 0 * M = M := by rw [pow_zero, one_mul]
  have hdvd0 : L ∣ L ^ 0 * M := by rw [hM']; exact hdvd
  have hodd0 : Odd (L ^ 0 * M / L) := by rw [hM']; exact hodd
  have h4L0 : 4 * L < L ^ 0 * M := by rw [hM']; exact h4L
  have hL20 : L ^ 2 ≤ L ^ 0 * M := by rw [hM']; exact hL2
  have hN3 : ∀ K' : ℕ, 0 < K' → 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')) := fun K' hK' ↦ by
    rw [hM', pow_zero, one_mul]
    exact h3ML.trans (Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right M hK'))
  have hrsc0 : (2 : ℝ) ^ 5 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * max CCa (max CCb CCc) *
      max Ga (max Gb Gc) ≤ ((L ^ 0 * M : ℕ) : ℝ) := by
    rw [hM']; exact hrsc
  have hR0 : 3 * ((L ^ 0 * M : ℕ) : ℝ) / 2 + 3 * L + 2 ≤ L * M := by rw [hM']; exact hRM
  have hqθ0 : e * (3 * ((L ^ 0 * M : ℕ) : ℝ) * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) +
      e ^ (-3 / 4 + 4 * ε) / 4)) ≤ 1 := by rw [hM']; exact hqθ
  have h960 : 96 * ((L ^ 0 * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 := by rw [hM']; exact h96
  have h880 : 88 * ((L ^ 0 * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 := by
    rw [hM']; exact h88
  refine ⟨hp0, ?_, ?_, ?_⟩
  · intro Γ hΓ hΓΓ hanti K' _ Z hZ m hm α hα m' hm' _ _ 𝒳 h𝒳 ζ hζ Y hY z
    have hc := levelZero_constantConditions_of_le hGa hCVa hCCa hGa' hVa' hCa' hr1
      (levelZero_chargeDistance_nonneg (Nat.cast_nonneg L) he le_rfl le_rfl) hrsc0 hsmall hCwcγ
    have hr₁ := one_lt_contourRadius₁_of_small he he1.le hε.le hε'
      (Nat.one_le_cast.2 ((Nat.zero_le _).trans_lt h4L0)) h880
    exact Ha Γ hΓ hΓΓ hanti M K' m hm (L ^ 0 * M) (L * K') (by ring) rfl hdvd0 hodd0
      (hN3 K' (NeZero.pos K')) h4L0 hL5 hL20 hw6 hρ1 _ hr1 hc.1 e ε θ ((L : ℝ) * M)
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) κ _ cγ
      he he1.le hε.le hε' hr₁ hR0 le_rfl le_rfl hqθ0 hc.2.1 h960 h880 hcγ1 hr8 hc.2.2 h112 hκa
      hMκ α hα m' hm' 𝒳 h𝒳 Z hZ.differentiable ((-Real.log e) ^ p) θ hZ.isLocallyRegular ζ hζ Y
      hY z
  · intro Γ hΓ hΓΓ hanti K' _ Z hZ m hm α hα m' hm' _ _ 𝒳 h𝒳 _ wl _ _ hwl 𝒴 h𝒴 Λ hΛ
    have hc := levelZero_constantConditions_of_le hGb hCVb hCCb hGb' hVb' hCb' hr1
      (levelZero_chargeDistance_nonneg (Nat.cast_nonneg L) he le_rfl le_rfl) hrsc0 hsmall hCwcγ
    have hr₁ := one_lt_contourRadius₁_of_small he he1.le hε.le hε'
      (Nat.one_le_cast.2 ((Nat.zero_le _).trans_lt h4L0)) h880
    exact Hb Γ hΓ hΓΓ hanti M K' m hm (L ^ 0 * M) (L * K') (by ring) rfl hdvd0 hodd0
      (hN3 K' (NeZero.pos K')) h4L0 hL5 hL20 hw6 hρ1 _ hr1 hc.1 e ε θ ((L : ℝ) * M)
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) κ _ cγ
      he he1.le hε.le hε' hr₁ hθ0 hR0 le_rfl le_rfl hqθ0 hc.2.1 h960 h880 hcγ1 hr8 hc.2.2 h112 hκ
      hcS hMκ α hα m' hm' 𝒳 h𝒳 Z hZ.differentiable hZ.continuous_apply ((-Real.log e) ^ p) wl hwl
      θ hZ.isLocallyRegular h𝒴 hΛ
  · intro Γ hΓ hΓΓ hanti K' _ Z hZ m hm hK' α hα αχ m' hm' _ _ _ 𝒳 h𝒳 _ wl _ _ hwl 𝒴 h𝒴 Λ hΛ 𝒳'
      h𝒳' lblk hlblk dom' hdom'
    have hc := levelZero_constantConditions_of_le hGc hCVc hCCc hGc' hVc' hCc' hr1
      (levelZero_chargeDistance_nonneg (Nat.cast_nonneg L) he le_rfl le_rfl) hrsc0 hsmall hCwcγ
    have hr₁ := one_lt_contourRadius₁_of_small he he1.le hε.le hε'
      (Nat.one_le_cast.2 ((Nat.zero_le _).trans_lt h4L0)) h880
    exact Hc Γ hΓ hΓΓ hanti M K' m hm hdvd0 hodd0 (hN3 K' (NeZero.pos K')) h4L0 hL5 hL20 hK' hw6
      hρ1 _ hr1 hc.1 e ε θ (e ^ (-3 / 4 + ε))
      (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) κ _ cγ he he1.le hε.le hε'
      hr₁ hθ0 hcL le_rfl le_rfl hqθ0 hc.2.1 h960 h880 hcγ1 hr8 hc.2.2 h112 hκ hMκ hcS hLκ hcSL α
      hα αχ m' hm' 𝒳 h𝒳 Z hZ.differentiable hZ.dependsOn ((-Real.log e) ^ p) wl hwl θ
      hZ.isLocallyRegular h𝒴 hΛ h𝒳' lblk hlblk hdom'

end LevelZeroChargeCeilingFormOf

section LevelZeroChargeCeilingHolomorphyOf

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **The holomorphy clause of `E_0^* ∈ K_1^{x,ℂ}` below one charge ceiling, at a weakened
photon fluctuation family** (`exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrection` with a
family `Z` of `IsWeakenedFluctuationFamily` at level `0`, radius `M^{1/54}`, box radius
`(-log e)^p`; QED3.tex 31a47c5 l.12526–12528, l.12579 at `k = 0`): with the same data and one
ceiling independent of `K'` and of the family, `E_0^*` at `Z` is holomorphic on the level-`1`
connection domain. -/
theorem exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrectionOf (w : Fin 4 → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i) (hw6 : w (Fin.last 3) = 6) {κ : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ} (hθ0 : 0 ≤ θ)
    {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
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
        ∀ (m : ℝ), 0 ≤ m → 13 ≤ K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ), ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
          {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))},
        dom' = connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) →
        IsAnalyticOn dom'
          (levelZeroScaledCorrectionOf chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 Z ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') := by
  filter_upwards [exists_chargeCeiling_levelZeroFiniteBoundsOf w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ
    hbL hθ0 bE] with M hB
  intro _ ε p hε hε'
  obtain ⟨ē, hē, H⟩ := hB ε p hε hε'
  have hLc : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < L))
      (by linarith))
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le 1 hLc hε)
  refine ⟨min ē ē₂, lt_min hē hē₂, fun e he he' ↦ ?_⟩
  obtain ⟨-, -, Hb, -⟩ := H e he (he'.trans (min_le_left _ _))
  have hcL := H₂ e he (he'.trans (min_le_right _ _))
  rw [one_mul] at hcL
  intro Γ hΓ hΓΓ hanti K' _ Z hZ m hm hK' α hα αχ m' hm' _ _ _ 𝒳 h𝒳 _ wl _ _ hwl 𝒴 h𝒴 Λ hΛ 𝒳' dom'
    hdom'
  have hE := Hb Γ hΓ hΓΓ hanti K' Z hZ m hm α hα m' hm' 𝒳 h𝒳 wl hwl h𝒴 hΛ
  exact isAnalyticOn_levelZeroScaledCorrectionOf_of_isAnalyticOn chamberGamma w ρ
    (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ m' 𝒳 Z
    ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' hE fun ζ hζ ↦
      connectionScale_add_seam_mem_splitGaugeDomain_prod (k := 0) (by omega) hK' he
        (by linarith) hθ0 hcL αχ (hdom' ▸ hζ)

end LevelZeroChargeCeilingHolomorphyOf

end AbelianGauge
