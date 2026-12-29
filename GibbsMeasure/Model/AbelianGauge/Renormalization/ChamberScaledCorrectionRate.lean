/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CouplingLipschitzTorusRate

/-!
# The scaled correction for every analytic family, at every decay rate

[NL1, prop:rgnl-scaled-correction] at the chamber data for every family with the chain's
per-activity premises
(`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic`,
ChamberScaledCorrection) fixes ONE polymer decay rate: it takes the rate from the torus-block
theorem, which takes it from the ordered theorem (`κ_d = 9 κ₀ + 7`). The print allows every rate of
eq:rg-contraction-polymer-parameters (QED3.tex 31a47c5 l.10016–10019, the window
`7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`). This file states the same theorem for EVERY rate of the
window, with the constants `(ϑ, C, C_V, C_C, C_P, γ_P)` chosen BEFORE the rate (uniform in it) and
only the threshold of `M` and the charge ceiling after it:

* `…_chamberFluctuationLogarithm_le_analytic_of_rate` (the full name is that of the analytic
  theorem with `_of_rate`): the twin of the analytic theorem with `∃ κ_d` replaced by `∀ κ_d` in
  the window; proof: the proof of the analytic theorem from the every-rate torus-block theorem
  `exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_torusBlocks_rate`
  (CouplingLipschitzTorusRate).

This is the third link of the every-rate chain of the window estimates at `k ≥ 1` (after the
ordered and the torus-block theorems; next: the membership and the Lipschitz bound of the scaled
correction, the one-rate correction, the window estimates, the levels of the tuned flow). No carrier
statement is edited.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5): prop:rgnl-scaled-
  correction (l.12525–12538), the one-connection reading (l.12619–12625), the antiperiodic
  character (l.948–949).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

section ScaledCorrectionRate

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **[NL1, prop:rgnl-scaled-correction] at the chamber data, for every family with the chain's
per-activity premises, at EVERY decay rate** (reduction, NOT the source statement; the every-rate
twin of `exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic`,
with the same premises, the same clauses and the same reading: analyticity on the level-`k`
connection domain, evenness, the norm and `IsChamberZeroCovariant` of the incoming family are
premises; the gauge clause of `K_k^{x,ℂ}` is not used; the norm and Lipschitz clauses hold at every
fermion boundary character `α_χ`, in particular the antiperiodic `α_χ = π / e`, QED3.tex 31a47c5
l.948–949, and the chain runs on one connection, l.12619–12625). After `L` (odd, `L ≥ 4^8`) and the
chamber data there are the constants `(ϑ, C, C_V, C_C, C_P, γ_P)` such that for EVERY polymer decay
rate `κ_d` with eq:rg-contraction-polymer-parameters (l.10016–10019,
`7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`), every sufficiently large power `M` of `L` (threshold
depending on `κ_d`) and `0 < ε ≤ 1/200` there is a charge ceiling `ē > 0` (depending on `κ_d`) below
which the clauses hold at the rate `κ_d`. The constants do not depend on `κ_d`. THE TEXT IS A COPY
(python): the statement is ChamberScaledCorrection L1540–1900 verbatim except the one line L1548,
`∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧`, which reads here
`∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →`; the proof is L1901–2099 with
the obtain of the torus-block theorem (L1906–1909) replaced by that of its every-rate twin and the
rate introduced in the refine (L1913–1914). -/
theorem
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic_of_rate
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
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
      1 ≤ k →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift A v =
        τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * (L ^ k : ℕ)) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L *
        K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * K')))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
            (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
                (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
                τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
                (blockPenaltyCoeff L k) α (L ^ k)
                (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
                (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳
                (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k)
            (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
            ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤
          ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
      (∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
          ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
          (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
        (∀ X ζ, extendFamily _ 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) →
        IsChamberZeroCovariant (L ^ k) (L * (M * K')) M (L * K') (fun X ↦ extendFamily _ 𝓔 X 0) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∃ m₀ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
          ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔
          X 0)) c = m₀ • 1) ∧
          (∀ X ζ,
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L
            ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ ∈ supportAlg ℂ (Set.range (Sum.inr :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K')))))) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L
            ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M
            * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤ ENNReal.ofReal (e ^ (1 /
            4 - 6 * ε))) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔₁) →
      (∀ X ζ, extendFamily _ 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) →
      IsChamberZeroCovariant (L ^ k) (L * (M * K')) M (L * K') (fun X ↦ extendFamily _ 𝓔₁ X 0) →
      Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔₂) →
      (∀ X ζ, extendFamily _ 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) →
      IsChamberZeroCovariant (L ^ k) (L * (M * K')) M (L * K') (fun X ↦ extendFamily _ 𝓔₂ X 0) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ∃ m₀₁ m₀₂ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex
        (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕
        Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^
        k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M
        * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X
        0)) c = m₀₁ • 1) ∧
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M)
          (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 →
          ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k *
          M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂
          X 0)) c = m₀₂ • 1) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₁ + m₀₁) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr
          : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L
          * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _
          𝓔₁ X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) (localInteraction (fun x : ChamberSite
          (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun
          l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) -
          reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₂ + m₀₂)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L
          * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg
          (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K')))
          (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂ X ζ)) X
          (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) + (activityNorm
            (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd (size
            (L * K')) Set.univ (𝓔₁ - 𝓔₂)).toReal / e ^ (1 / 4 - 7 * ε))) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL8 : 4 ≤ L)
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hκ0 : 0 < (1 - (L : ℝ)⁻¹) / L :=
    div_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')) (by linarith)
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_torusBlocks_rate
      chamberGamma w ρ isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul hw hρ hw0
      hw3 hρ1 L hL hL1 zero_le_one le_rfl hκ0 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 1).mono fun j hj ↦
      ⟨j - 1, by rw [Nat.sub_add_cancel hj]⟩)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, fun κd hκ hLκ ↦
    ((hev κd hκ hLκ).and hpow).mono fun M hM ↦ ?_⟩
  obtain ⟨hM, i, rfl⟩ := hM
  intro _ ε hε hε'
  have hb₀ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  refine (hM (1 - (L : ℝ)⁻¹) ε hε hε').elim fun ē hēē ↦ ?_
  have hē := hēē.1
  have hē' := hēē.2
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  refine (exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)).elim
    fun ē₂ hē₂₂ ↦ ?_
  have hē₂ := hē₂₂.1
  have hē₂' := hē₂₂.2
  refine ⟨min ē ē₂, lt_min hē hē₂, fun e he heē₀ ↦ ?_⟩
  have hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (e ^ ε)).symm.le.trans (hē₂' e he (heē₀.trans (min_le_right _ _)))
  have heē := heē₀.trans (min_le_left _ _)
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀
  have hpen := blockPenaltyCoeffs_mesh_conditions hL1' hk (ℓ := ((L ^ k : ℕ) : ℝ)) (by positivity)
  have hb'1 := hpen.1
  have hb'2 := hpen.2.1
  have hc' := hpen.2.2.1
  have hdy := hpen.2.2.2.1
  have hfy := hpen.2.2.2.2.1
  have hcy := hpen.2.2.2.2.2.1
  have hdi := hpen.2.2.2.2.2.2.1
  have hfi := hpen.2.2.2.2.2.2.2.1
  have hci := hpen.2.2.2.2.2.2.2.2
  have hside := chamberSide_conditions hL k i hK'
  have hsc := chamberScale_conditions (L := L) (M := L ^ (i + 1)) (by obtain ⟨r, rfl⟩ := hL; omega)
    (Nat.one_le_pow _ _ (by omega)) hK'
  have hscale := fun ζ hζ ↦ connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k)
    (N' := L ^ (i + 1) * K') (M := L ^ (i + 1)) hL1 he (by linarith) hθ0 (pow_pos (by omega) _)
    (by positivity) hsc.1 hsc.2 hc (ζ := ζ) hζ
  -- the seam scale `ζ ↦ (ζ_L.1 + A_χ, ζ_L.2)`: the enlarged cubes do not wrap
  have hnw := chamber_seam_noWrap (L := L) (M := L ^ (i + 1)) (K' := K')
    (by obtain ⟨r, rfl⟩ := hL; omega) (Nat.one_le_pow _ _ (by omega)) hK'
  have hscale' := fun (αχ : Set.powersetCard (Fin 3) 1 → ℝ) ζ hζ ↦
    (⟨Extraction.add_seam_mem_splitGaugeDomain (hscale ζ hζ).1 hnw αχ, (hscale ζ hζ).2⟩ : _ ∧ _)
  refine (exists_blk_chamber L k i K').elim fun blk hblk ↦ ?_
  refine (exists_lblk (L := L) (N := L ^ (i + 1) * K') (K := L * K') (M := L ^ (i + 1))
    (κb := κb)).elim fun lblk hlblk ↦ ?_
  have hnest := nestedPhaseMap_chamber_conditions hL k (L ^ (i + 1)) K'
  have hΛ := hnest.1
  have hctr := hnest.2.1
  have hτd := hnest.2.2.1
  have hτr := hnest.2.2.2.1
  have hτb := hnest.2.2.2.2
  have hcubes := chamberCube_conditions L k (L ^ (i + 1)) K'
  have hcubeβ := hcubes.1
  have hcube := hcubes.2
  have hLk : (0 : ℝ) < (L ^ k : ℕ) := Nat.cast_pos.2 (pow_pos (by omega) _)
  have hμ0 : 0 ≤ ((L ^ k : ℕ) : ℝ) * m := mul_nonneg hLk.le hm0
  have hμ1 : ((L ^ k : ℕ) : ℝ) * m ≤ 1 :=
    (mul_le_mul_of_nonneg_left hm1 hLk.le).trans_eq (mul_one_div_cancel hLk.ne')
  have hh1 : |(1 / (L ^ k : ℕ) : ℝ) ^ α| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (div_nonneg zero_le_one hLk.le) _)]
    exact Real.rpow_le_one (div_nonneg zero_le_one hLk.le) (div_le_one_of_le₀ (Nat.one_le_cast.2
      (Nat.one_le_pow _ _ (by omega))) hLk.le) hα0
  have hCT0 : 0 ≤ CT * e ^ (-1 / 4 : ℝ) :=
    mul_nonneg (hCT ▸ (reconstructionRowConstant_pos L hb₀).le) (Real.rpow_nonneg he.le _)
  have hLe : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) he.le
  have hw' : 0 ≤ fun g : ActivityLeg (L * L ^ k * (L ^ (i + 1) * K')) (L * L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1 :=
    fun g ↦ activityLegWeight_nonneg (Real.rpow_nonneg hLe _) (Real.rpow_nonneg hLe _) _
  have hf := fun g ↦ (weightedCoeffNorm_ι_chamberLegScaling_funLeft_le (s := Fin 2 ⊕ Fin 2)
    (K := L * (L ^ (i + 1) * K'))
    (show L ^ k * (L * (L ^ (i + 1) * K')) = L * L ^ k * (L ^ (i + 1) * K') by ring)
    (show L ^ k * L ^ (i + 1) ≤ L * L ^ k * L ^ (i + 1) by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L))
    hL4 he hα0 (by linarith) (div_nonneg hCT0 (by norm_num)) g).trans_eq (congrFun hwl g).symm
  have key := fun αχ : Set.powersetCard (Fin 3) 1 → ℝ ↦
    hē' e he heē (k := k) (Kc := K') (K' := K') (sc := L ^ k * L ^ (i + 1))
    (cube := cubeIndex (L ^ (i + 1)) (L * K')) (ZMod.torusCast _) m chamberGammaFive
    (nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift) q (1 / (L ^ k : ℕ)) (L ^ k)
    (blockPenaltyCoeff L k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
    (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
    ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
    𝒳 p₀ wW wl hwW blk lblk h𝒴 (fun ζ ↦ ((connectionScale L (L ^ k) (L ^ (i + 1) * K') ζ).1 +
      fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ k) (L ^ (i + 1) * K')
          ζ).2)) (by ring) hblk
    (by ring) hlblk
    (fun μ ↦ ZMod.torusCast_single _ μ) isHermitian_chamberGammaFive chamberGammaFive_mul_self
    hb'1 hb'2 hc' hdy hfy hcy hdi hfi hci hm0 hm1 hside.1 hside.2.1 hside.2.2.1 rfl hΛ hctr hτd
    hτr hτb τf τc Λc hfr hτcr hτcb hΛcL hcubeβ hq le_rfl
    hθ₀ hθ₁ hcube (by simp) chamberCharge_conditions.2.1
    chamberCharge_conditions.2.2 subset_rfl h𝒳 hwW7 hwl.le hν' hν'M hb₀
    hb'1 hμ0 hμ1 hh1 hCT hΛp h𝒳' _ hw' hf (hscale' αχ) (mul_comm _ _) hp₀
    (𝒮 := smallPolymers (L * K') L)
    (fun X hX ↦ (mem_smallPolymers.1 hX).1) (polymerLiftSign (L ^ k * L ^ (i + 1)) (L * K'))
    (norm_polymerLiftSign _ _)
  have hh₁ : 0 ≤ e ^ (-1 / 4 : ℝ) := Real.rpow_nonneg he.le _
  have hh₂ : 0 ≤ e ^ (-1 / 4 + ε) := Real.rpow_nonneg he.le _
  have hnM : Odd (L ^ k * L ^ (i + 1)) := hL.pow.mul hL.pow
  have hMK : L ^ (i + 1) * (L * K') = L * (L ^ (i + 1) * K') := by ring
  have hcu : ∀ b : Fin 3 → ZMod (L * (L ^ (i + 1) * K')), cubeIndex (L ^ (i + 1)) (L * K') b =
      cubeIndex (L ^ i) (L * K') (torusBlockIndex L (L ^ (i + 1) * K') b) := fun b ↦ by
    rw [cubeIndex_torusBlockIndex, ← pow_succ]
  have hblk' : ∀ (v : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))
      (d : Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))),
      torusBlockIndex L (L ^ (i + 1) * K') (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K')) d) =
        torusBlockIndex L (L ^ (i + 1) * K') v.1 →
      ∃ d', cubeIndex (L ^ k * L ^ (i + 1)) (L * K') d' = cubeIndex (L ^ (i + 1)) (L * K') v.1 ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * (L ^ k * L ^ (i + 1)) := fun v d h ↦
    ⟨d, (hcubeβ d).symm.trans ((hcu _).trans ((congrArg _ h).trans (hcu _).symm)),
      fun μ ↦ by simp [circleDist]⟩
  have hnK : L ^ k * L ^ (i + 1) * (L * K') = L ^ k * (L * (L ^ (i + 1) * K')) := by ring
  refine ⟨(key 0).1, (key 0).2.1, fun αχ mₖ 𝓔 hAn hEv hZc hn hm ↦ ?_,
    fun αχ m₁ m₂ 𝓔₁ 𝓔₂ hAn₁ hEv₁ hZc₁ hAn₂ hEv₂ hZc₂ hn₁ hn₂ hm₁ hm₂ ↦ ?_⟩
  · refine (exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hnM hMK
      hside.2.2.2 hZc ν').elim fun m₀ hm₀ ↦ ?_
    have hE : ∀ X ζ, remainderFamily (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
        cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * L ^ (i + 1)) (L * K')) 0 (fun X ζ ↦
          map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L *
            (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
            (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))))) (extendFamily _ 𝓔 X ζ)) X ζ ∈
          supportAlg ℂ (Set.range Sum.inr) := fun X ζ ↦
      remainder_mem_supportAlg _ (fun a ↦ by exact ⟨Sum.inl a, rfl⟩)
        (fun a ↦ by exact ⟨Sum.inl a, rfl⟩) _ _ _ _ X (map_extendByZero_lexMap_mem_supportAlg _ _)
    have hy : ∀ X, localInteraction (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
        cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) ν' (mₖ + m₀) 0 X ∈
          supportAlg ℂ (Set.range Sum.inr) := fun X ↦
      localInteraction_mem_supportAlg _ (fun a ↦ by exact ⟨Sum.inl a, rfl⟩)
        (fun a ↦ by exact ⟨Sum.inl a, rfl⟩) ν' _ (fun _ ↦ zero_mem _) X
    refine ⟨m₀, hm₀, fun X ζ ↦ chamberFluctuationLogarithm_mem_supportAlg (M := L ^ (i + 1))
      (K := L * K') (K' := K') chamberGamma w ρ (ZMod.torusCast _) _ m _ _ _ _ q _ _ α _ hnK hnM.pos
      _ hcubeβ (fun _ ↦ rfl) hblk' _ _ _ _ _ _ ν' (mₖ + m₀) (fun X ζ ↦ hE X _) hy 𝒳 bE p₀ wW wl 𝒴
      Λp X ζ, ?_⟩
    have h := (key αχ).2.2.2.2.1 _
      (fun ζ hζ ↦ Set.mk_mem_prod (Extraction.sub_seam_mem_splitGaugeDomain (Set.mem_prod.1 hζ).1
        hnw αχ) (Set.mem_prod.1 hζ).2) mₖ _ (hAn.map _)
      ((activityNorm_legWeight_map_extendFamily_le hCT0 hh₁ hh₂ κd _ _ 𝓔).trans hn)
      (fun X ζ ↦ map_mem_even _ (hEv X ζ)) hm₀
      hm
    -- the seam scale read as the seam on `E_k^#` (`reblockFamily_comp_scale`, by definition)
    rw [Extraction.reblockFamily_comp_scale (scale := connectionScale L (L ^ k) (L ^ (i + 1) * K'))
      (r := fun ζ ↦ (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) *
        K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))] at h
    exact h
  · refine (exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hnM hMK
      hside.2.2.2 hZc₁ ν').elim fun m₀₁ hm₀₁ ↦ ?_
    refine (exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hnM hMK
      hside.2.2.2 hZc₂ ν').elim fun m₀₂ hm₀₂ ↦ ?_
    have h := (key αχ).2.2.2.2.2 _
      (fun ζ hζ ↦ Set.mk_mem_prod (Extraction.sub_seam_mem_splitGaugeDomain (Set.mem_prod.1 hζ).1
        hnw αχ) (Set.mem_prod.1 hζ).2) m₁ m₂ _ _
      (hAn₁.map _) (hAn₂.map _)
      ((activityNorm_legWeight_map_extendFamily_le hCT0 hh₁ hh₂ κd _ _ 𝓔₁).trans hn₁)
      ((activityNorm_legWeight_map_extendFamily_le hCT0 hh₁ hh₂ κd _ _ 𝓔₂).trans hn₂)
      (fun X ζ ↦ map_mem_even _ (hEv₁ X ζ)) (fun X ζ ↦ map_mem_even _ (hEv₂ X ζ))
      hm₀₁ hm₀₂ hm₁ hm₂
    rw [Extraction.reblockFamily_comp_scale (scale := connectionScale L (L ^ k) (L ^ (i + 1) * K'))
      (r := fun ζ ↦ (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) *
        K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)),
      Extraction.reblockFamily_comp_scale (scale := connectionScale L (L ^ k) (L ^ (i + 1) * K'))
      (r := fun ζ ↦ (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) *
        K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))] at h
    refine ⟨m₀₁, m₀₂, hm₀₁, hm₀₂, h.trans ?_⟩
    have hsub := activityNorm_legWeight_map_extendFamily_le (B₁ := Fin 3 → ZMod (L * (L ^ (i + 1)
      * K'))) hCT0 hh₁ hh₂ κd (size (L * K')) _ (𝓔₁ - 𝓔₂)
    simp only [map_sub, Pi.sub_apply] at hsub
    have hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1) κd (size (L * K')) Set.univ (𝓔₁ - 𝓔₂) < ⊤ := by
      rw [sub_eq_add_neg]
      refine (activityNorm_add_le (fun g ↦ activityLegWeight_nonneg hh₁ hh₂ _) _ _).trans_lt ?_
      rw [activityNorm_neg]
      exact ENNReal.add_lt_top.2 ⟨hn₁.trans_lt ENNReal.ofReal_lt_top,
        hn₂.trans_lt ENNReal.ofReal_lt_top⟩
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne ?_) (Real.rpow_nonneg he.le _)))
      (Real.rpow_nonneg he.le _))
    exact hsub

end ScaledCorrectionRate

end AbelianGauge
