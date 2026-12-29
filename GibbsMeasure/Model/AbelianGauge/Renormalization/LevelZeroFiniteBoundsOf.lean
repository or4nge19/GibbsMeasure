/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithmOf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionNonconstant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFluctuationFamilyBox

/-!
# The level-zero finite bounds at a photon fluctuation family

The three clauses of `LevelZeroFiniteBounds` that read the torus's own photon family (QED3.tex
31a47c5: eq:rgnl-F-bound, prop:rgnl-finite-bounds l.11822–11824 at the data of
prop:rgnl-finite-locality l.11580–11590; the holomorphy of `E_0^#`, l.12579; the norm of `E_0^*`,
prop:rgnl-scaled-correction l.12526–12530, at `k = 0`), restated at a family `Z` of box coordinates
and photon parameters. Their source statements are already reductions to the photon box bound
`hZbox` (the bound of prop:rgnl-contour-domains, l.11293–11297); the source proofs read the torus's
own family besides only through its holomorphy in the parameters, its continuity in the box
coordinates and its locality, which here are the premises `hZd`, `hZc`, `hZdep`. For a family of
`IsWeakenedFluctuationFamily` at `k = 0` these four premises are its clauses `isLocallyRegular`,
`differentiable`, `dependsOn` and the consequence `IsWeakenedFluctuationFamily.continuous_apply`.

## Main results

* `exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain_of_differentiable`:
  eq:rgnl-F-bound at `k = 0` at `Z`;
* `exists_isAnalyticOn_levelZeroFluctuationLogarithmOf_splitGaugeDomain_of_photon`: `E_0^#` at `Z`
  is holomorphic on `R̃_0^- × 𝔛_0`;
* `exists_activityNorm_levelZeroScaledCorrectionOf_le_of_photon`: `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` at
  `Z`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

section LevelZeroActivityBoundOf

open SimpleGraph EuclideanSpace Metric Localization LatticeGauge.Abelian Parametrix

/-- **eq:rgnl-F-bound at `k = 0` on `R̃_0^- × 𝔛_0` at a family**
(`exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain` with the family `Z` in the
place of the torus's own; QED3.tex 31a47c5 l.11822–11824, proof l.11889–11909): with the same
constants `G₀`, `C_V`, `C_C` and under the same conditions, for a family `Z` holomorphic in the
photon parameters (`hZd`) with the photon box bound `hZbox`, the level-zero local term at the
field `Z(s'; z)` has `‖F(z, Y)‖_{(h_0/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}`. -/
theorem exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain_of_differentiable (w :
  Fin 4 → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ}
    (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * (M * K')) → L * K' = K → L ∣ sc →
      Odd (sc / L) → 3 * sc + L ≤ L ^ 0 * (L * (M * K')) → 4 * L < sc → 5 ≤ L → L ^ 2 ≤ sc →
      w (Fin.last 3) = 6 → ρ ≤ 1 →
      ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ sc →
      ∀ (e ε θ R θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
      1 < contourRadius₁ e ε → 3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      e * (3 * sc * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      96 * (sc : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 → 88 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
      112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → decay₀ ≤ κ - decay₀ - 1 →
      Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
      ∀ α : ℝ, 0 ≤ α → ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
      ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        (𝒳 : Finset (Finset (Fin 3 → ZMod K))),
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected) →
      ∀ {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      (∀ z l, Differentiable ℂ fun σ' ↦ Z z σ' l) →
      ∀
        (p₀ θP : ℝ),
      (∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
        (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ,
          (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ 0) Set.univ θP (e ^ (-ε / 2) / 2)
            (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
              (Z z σ')) →
      ∀ ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M R θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      ∀ Y : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected →
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
        weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
              sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48)
            (fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
            (ofLex g))
          (levelZeroFiniteActivity chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L m'
            (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_sum_norm_levelZeroFluctuationField_le_splitGaugeDomain chamberGamma w ρ
      isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul hρ hw0 L hL hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti M K' _ _ m hm sc K _ hNK hLK hdvd hodd
    hN3 hsc hL5 hLsc hw6 hρ1 r hr hrsc e ε θ R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hR hθ₀n hθ₁n hqθ
    hsmall h96 h88 hcγ hCw hCwcγ h112 hκ hR' α hα m' hm' _ _ 𝒳 h𝒳 κb _ Z hZd p₀ θP hZbox ζ hζ Y hY
    z ↦ ?_⟩
  have hW := H Γ hΓ hΓΓ hanti (M * K') m hm sc K hNK hdvd hodd hN3 hsc hL5 hLsc r hr hrsc e e ε
    θ R θ₀ θ₁ M he hr₁ (NeZero.pos M) hR hθ₀n hθ₁n (by rwa [abs_of_pos he])
    (by rwa [abs_of_pos he]) α hα ζ hζ
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hCw0 : 0 ≤ Cw := (pow_nonneg hr0 8).trans hCw
  have hone : 1 ≤ Cw * cγ := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hr).trans hCw) hcγ
  have hCW0 : 0 ≤ 28 * Cw ^ 2 * cγ := mul_nonneg (by positivity) (zero_le_one.trans hcγ)
  have hCW1 : 28 * r ^ 8 * (2 ^ 5 * r ^ 27 * G₀) ≤ 28 * Cw ^ 2 * cγ :=
    calc 28 * r ^ 8 * (2 ^ 5 * r ^ 27 * G₀) ≤ 28 * Cw * (Cw * cγ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCw (by norm_num)) hCwcγ
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr0 27)) hG₀)
            (mul_nonneg (by norm_num) hCw0)
      _ = 28 * Cw ^ 2 * cγ := by ring
  have hCW2 : 28 * r ^ 8 ≤ 28 * Cw ^ 2 * cγ :=
    calc 28 * r ^ 8 ≤ 28 * Cw * 1 := by linarith
      _ ≤ 28 * Cw * (Cw * cγ) := mul_le_mul_of_nonneg_left hone (by linarith)
      _ = 28 * Cw ^ 2 * cγ := by ring
  have hZ : ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ' i‖ < r) →
      ∀ l, ‖Z (fun c ↦ (z c : ℝ)) σ' l‖ ≤
        e ^ (-ε / 2) / 2 := fun σ' hσ' l ↦ by
    have h := (hZbox _ (fun c ↦ abs_le.2 (z c).2) σ' fun i ↦ (hσ' i).le).1 l.site
      (Set.mem_univ _) l.dir (Set.mem_univ _)
    have h1 : ((L ^ 0 : ℕ) : ℝ) = 1 := by rw [pow_zero, Nat.cast_one]
    rw [h1, one_mul] at h
    exact h
  exact weightedCoeffNorm_levelZeroFiniteActivity_le_of_fluctuationField w ρ _ _ L m Γ bL _ α
    (NeZero.pos L) hLK hNK hw6 hρ.le hρ1 he he1 hε0 hε' h96 h88 hCW0 h112 _
    (fun l ↦ hZd _ l) hZ 𝒳 h𝒳 hκ hR' hm' ζ
    (fun s'' hs i ↦ ((hW s'' (fun a ↦ (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hs a)).le)
      i).1.trans hCW1))
    (fun s'' hs i ↦ ((hW s'' (fun a ↦ (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hs a)).le)
      i).2.trans hCW2)) Y hY

/-- **`E_0^#` at a family is holomorphic on `R̃_0^- × 𝔛_0`**
(`exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain_of_photon` with the family `Z`;
QED3.tex 31a47c5 l.12579 at `k = 0`): with the same constants and under the same conditions, for a
family `Z` holomorphic in the photon parameters (`hZd`), continuous in the box coordinates (`hZc`)
and with the photon box bound `hZbox`, every coefficient of `E_0^#(X; ζ)` at `Z` is holomorphic on
`R̃_0^- × 𝔛_0`. -/
theorem exists_isAnalyticOn_levelZeroFluctuationLogarithmOf_splitGaugeDomain_of_photon
    (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L)
    {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * (M * K')) → L * K' = K → L ∣ sc →
      Odd (sc / L) → 3 * sc + L ≤ L ^ 0 * (L * (M * K')) → 4 * L < sc → 5 ≤ L → L ^ 2 ≤ sc →
      w (Fin.last 3) = 6 → ρ ≤ 1 →
      ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ sc →
      ∀ (e ε θ R θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
      1 < contourRadius₁ e ε → 0 ≤ θ → 3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      e * (3 * sc * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      96 * (sc : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 → 88 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
      112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → 7 * decay₀ + 7 ≤ κ →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
      Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
      ∀ α : ℝ, 0 ≤ α → ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
      ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        (𝒳 : Finset (Finset (Fin 3 → ZMod K))),
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected) →
      ∀ {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      (∀ z l, Differentiable ℂ fun σ' ↦ Z z σ' l) →
      (∀ σ' l, Continuous fun z : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K') → ℝ ↦ Z z σ' l) →
      ∀
        (p₀ : ℝ) [Fact (0 < p₀)]
        (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
        [Fact (∀ j, 0 < wl j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
          (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
      ∀ θP : ℝ,
      (∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
        (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ,
          (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ 0) Set.univ θP (e ^ (-ε / 2) / 2)
            (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
              (Z z σ')) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod K))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) →
      ∀ {Λ : Finset (Finset (Fin 3 → ZMod K))}, (∀ Y, Y ∈ Λ ↔
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) →
      IsAnalyticOn (splitGaugeDomain (L ^ 0) (L * (M * K')) M R θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
        levelZeroFluctuationLogarithmOf chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α m'
          𝒳 Z p₀ wl 𝒴 Λ X ζ := by
  obtain ⟨G₁, hG₁, CV₁, hCV₁, CC₁, hCC₁, H₁⟩ :=
    exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain chamberGamma w ρ
      isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul hρ hw0 L hL hbL
  obtain ⟨G₂, hG₂, CV₂, hCV₂, CC₂, hCC₂, H₂⟩ :=
    exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain_of_differentiable w ρ hρ
      hw0 L hL hbL
  refine ⟨max G₁ G₂, le_max_of_le_left hG₁, max CV₁ CV₂, le_max_of_le_left hCV₁, max CC₁ CC₂,
    le_max_of_le_left hCC₁, fun Γ hΓ hΓΓ hanti M K' _ _ m hm sc K _ hNK hLK hdvd hodd hN3 hsc hL5
    hLsc hw6 hρ1 r hr hrsc e ε θ R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hθ hR hθ₀n hθ₁n hqθ hsmall
    h96 h88 hcγ hCw hCwcγ h112 hκ hcS hR' α hα m' hm' _ _ 𝒳 h𝒳 κb _ Z hZd hZc p₀ _ wl _ _ hwl θP
      hZbox
    𝒴 h𝒴 Λ hΛ ↦ ?_⟩
  have h2r : (0 : ℝ) ≤ 2 ^ 5 * r ^ 27 :=
    mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hr) 27)
  have h2r1 : (2 : ℝ) ^ 5 ≤ 2 ^ 5 * r ^ 27 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr)
  have hθ₀0 : 0 ≤ θ₀ := (Real.rpow_pos_of_pos he _).le.trans hθ₀n
  have hθ₁0 : 0 ≤ θ₁ := by
    have := Real.rpow_pos_of_pos he (-3 / 4 + ε)
    have := Real.rpow_pos_of_pos he (-1 + 2 * ε)
    have := Real.rpow_pos_of_pos he (-3 / 4 + 4 * ε)
    linarith
  have hx : 0 ≤ e * (3 * L * (θ₀ + 2 * θ₁)) :=
    mul_nonneg he.le (mul_nonneg (by positivity) (by linarith))
  have hsmall₁ : CV₁ * (|e| * (3 * L * (θ₀ + 2 * θ₁))) * G₁ ≤ 1 / 2 := by
    rw [abs_of_pos he]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hx) (le_max_left _ _) hG₁
      (mul_nonneg (le_max_of_le_left hCV₁) hx)).trans hsmall
  have hsmall₂ : CV₂ * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₂ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hx) (le_max_right _ _) hG₂
      (mul_nonneg (le_max_of_le_left hCV₁) hx)).trans hsmall
  have hrsc₂ : (2 : ℝ) ^ 5 * r ^ 27 * CC₂ * G₂ ≤ sc :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) h2r) (le_max_right _ _) hG₂
      (mul_nonneg h2r (le_max_of_le_left hCC₁))).trans hrsc
  have hMc₁ : (2 : ℝ) ^ 5 * CC₁ * G₁ ≤ sc :=
    (mul_le_mul (mul_le_mul h2r1 (le_max_left _ _) hCC₁ h2r) (le_max_left _ _) hG₁
      (mul_nonneg h2r (le_max_of_le_left hCC₁))).trans hrsc
  have hCwcγ₂ : 2 ^ 5 * r ^ 27 * G₂ ≤ Cw * cγ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h2r).trans hCwcγ
  have hL2 : (2 : ℝ) * L ≤ sc := by exact_mod_cast (by omega : 2 * L ≤ sc)
  have hqθ₁ : 2 * |e| * (3 * L * θ₁) ≤ 1 := by
    rw [abs_of_pos he]
    have : e * θ₁ * (2 * L) ≤ e * θ₁ * sc :=
      mul_le_mul_of_nonneg_left hL2 (mul_nonneg he.le hθ₁0)
    linarith
  have hκ' : decay₀ ≤ κ - decay₀ - 1 := by have := decay₀_nonneg; linarith
  have hwl' : wl = fun j ↦
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1 := funext hwl
  have hFb : ∀ ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M R θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)), ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L m'
          (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := fun ζ hζ Y hY z ↦ by
    rw [hwl']
    exact H₂ Γ hΓ hΓΓ hanti M K' m hm sc K hNK hLK hdvd hodd hN3 hsc hL5 hLsc hw6 hρ1 r hr hrsc₂ e
      ε θ R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hR hθ₀n hθ₁n hqθ hsmall₂ h96 h88 hcγ hCw hCwcγ₂ h112
      hκ' hR' α hα m' hm' 𝒳 h𝒳 Z hZd p₀ θP hZbox ζ hζ Y (h𝒴 Y hY) z
  exact isAnalyticOn_levelZeroFluctuationLogarithmOf_of_differentiableOn chamberGamma w ρ _ _ L m Γ
    bL _ e α m' 𝒳 Z p₀ wl h𝒴
    ((Extraction.isOpen_splitGaugeDomain hθ).prod Extraction.isOpen_differenceDomain) hκ he hcS hFb
    (fun ζ _ Y _ z ↦ val_liftContinuous_levelZeroFiniteActivity_of_continuous chamberGamma w ρ _ _
      L m Γ bL _ e α L wl (Zf := fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦ Z fun c ↦ (z c : ℝ))
      (fun σ' l ↦ (hZc σ' l).comp
        (continuous_pi fun c ↦ continuous_subtype_val.comp (continuous_apply c))) m' 𝒳 ζ Y z)
    (fun Y _ z S ↦ H₁ Γ hΓ hΓΓ hanti (M * K') m hm sc K hNK hdvd hodd hN3 hsc hMc₁ e e ε θ R θ₀ θ₁
      M he hr₁ hθ (NeZero.pos M) hR hθ₀n hθ₁n hqθ₁ hsmall₁ α _ m' _ 𝒳 Y S) hΛ

/-- **`‖E_0^*‖_1^x ≤ e^{1/4-6ε}` at a family** (`exists_activityNorm_levelZeroScaledCorrection_
le_of_photon` with the family `Z`; QED3.tex 31a47c5 prop:rgnl-scaled-correction l.12526–12530 at
`k = 0`): with the same constants and under the same conditions, for a family `Z` holomorphic in
the photon parameters (`hZd`), reading the box coordinates only over the active cubes (`hZdep`)
and with the photon box bound `hZbox`, the level-zero scaled correction at `Z` has norm at most
`e^{1/4-6ε}` on the level-`1` connection domain. -/
theorem exists_activityNorm_levelZeroScaledCorrectionOf_le_of_photon (w : Fin 4 → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m → L ∣ L ^ 0 * M →
      Odd (L ^ 0 * M / L) → 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')) → 4 * L < L ^ 0 * M →
      5 ≤ L → L ^ 2 ≤ L ^ 0 * M → 13 ≤ K' → w (Fin.last 3) = 6 → ρ ≤ 1 →
      ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ ((L ^ 0 * M : ℕ) : ℝ) →
      ∀ (e ε θ θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
      1 < contourRadius₁ e ε → 0 ≤ θ → e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) →
      e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      e * (3 * ((L ^ 0 * M : ℕ) : ℝ) * θ₁) ≤ 1 →
      CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      96 * ((L ^ 0 * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 →
      88 * ((L ^ 0 * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
      112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → 7 * decay₀ + 7 ≤ κ →
      Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
      κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1 →
      ∀ α : ℝ, 0 ≤ α → ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ),
      ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
      ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
      (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      (∀ z l, Differentiable ℂ fun σ' ↦ Z z σ' l) →
      (∀ {σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ}
      {Y : Finset (Fin 3 → ZMod (L * K'))},
      (∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) →
      DependsOn (fun z ↦ Z z σ')
        {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M (L * K') x ∈ Y}) →
      ∀
        (p₀ : ℝ) [Fact (0 < p₀)]
        (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
        [Fact (∀ j, 0 < wl j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
          (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
      ∀ θP : ℝ,
      (∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
        (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ,
          (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ 0) Set.univ θP (e ^ (-ε / 2) / 2)
            (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
              (Z z σ')) →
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
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ m'
          𝒳 Z p₀ wl 𝒴 Λ 𝒳') ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain_of_differentiable w ρ hρ
      hw0 L hL hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti M K' _ _ m hm hdvd hodd hN3 hsc hL5 hLsc
    hK' hw6 hρ1 r hr hrsc e ε θ θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hθ hc hθ₀n hθ₁n hqθ hsmall h96
    h88 hcγ hCw hCwcγ h112 hκ hR' hcS hLκ hcSL α hα αχ m' hm' _ _ _ 𝒳 h𝒳 κb _ Z hZd hZdep p₀ _ wl _
      _ hwl
    θP hZbox 𝒴 h𝒴 Λ hΛ 𝒳' h𝒳' lblk hlblk dom' hdom' ↦ ?_⟩
  have hR : 3 * ((L ^ 0 * M : ℕ) : ℝ) / 2 + 3 * L + 2 ≤ (L : ℝ) * M := by
    have hLM : (L : ℝ) ^ 2 ≤ M := by
      have : L ^ 2 ≤ M := by simpa using hLsc
      exact_mod_cast this
    have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    simp only [pow_zero, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hLM (by linarith : (0 : ℝ) ≤ L - 3 / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ L - 5) (sq_nonneg (L : ℝ))]
  have hκ' : decay₀ ≤ κ - decay₀ - 1 := by have := decay₀_nonneg; linarith
  have hwl' : wl = fun j ↦
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1 := funext hwl
  have hFb : ∀ ζ ∈ dom', ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L m'
          (Z fun c ↦ (z c : ℝ)) 𝒳
          ((connectionScale L (L ^ 0) (M * K') ζ).1 +
            (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2)
          Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y) := fun ζ hζ Y hY z ↦ by
    rw [hwl']
    exact H Γ hΓ hΓΓ hanti M K' m hm (L ^ 0 * M) (L * K') (by ring) rfl hdvd hodd hN3 hsc hL5 hLsc
      hw6 hρ1 r hr hrsc e ε θ ((L : ℝ) * M) θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hR hθ₀n hθ₁n hqθ
      hsmall h96 h88 hcγ hCw hCwcγ h112 hκ' hR' α hα m' hm' 𝒳 h𝒳 Z hZd p₀ θP hZbox _
      (connectionScale_add_seam_mem_splitGaugeDomain_prod (k := 0) (by omega) hK' he
        (by linarith) hθ hc αχ (hdom' ▸ hζ)) Y (h𝒴 Y hY) z
  exact activityNorm_levelZeroScaledCorrectionOf_le chamberGamma w ρ _ _ L m Γ bL _ e α αχ m' 𝒳 Z
    hZdep p₀ wl h𝒴 hΛ h𝒳' (by omega) lblk hlblk hκ he hα (by linarith) hwl hcS hLκ hcSL hFb

end LevelZeroActivityBoundOf

end AbelianGauge
