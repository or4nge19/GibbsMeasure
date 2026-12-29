/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection

/-!
# The bound on the local terms of the fluctuation step at the chamber data, at every rate

[NL1, eq:rgnl-F-bound] (QED3.tex 31a47c5 l.11823–11824) at the chamber data of the step, for
every decay rate `κ_d` of the window `7κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6κ₀ - 4) - 1`: the chain of
`ChamberFluctuationBound` (the torus blocks) read at the chamber generators, the chamber cubes,
FBM1's penalty data at mesh `L^{-k}` and the seam scale, as in
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic` and
`…_le_chamber` (ChamberScaledCorrection), whose statements fix one rate.

* `AbelianGauge.exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_analytic`: for
  every incoming family with the four properties of the chain.
* `AbelianGauge.exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_chamber`: for
  every incoming family `𝓔 ∈ K_k^{x,ℂ}(κ_d)`.

They supply the premises `hcS`, `hV` and `hFb` of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm` at the data of
`chamberActivityLogarithm`, at every rate of the window.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

open Extraction LatticeGauge Polymer

section ChamberRate

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The bound on the local terms at the chamber data, at every decay rate** (reduction, NOT
the source statement, of [NL1, eq:rgnl-F-bound], QED3.tex 31a47c5 l.11823–11824 with
`a₂ = κ - 2κ₀ - 2` and `H_cl = 36 c_X² K_pol² e^{1/4-5ε}` at l.11780–11782; the twin of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic`, whose
statement it repeats verbatim with its rate `κ_d` quantified universally over the window
`7κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6κ₀ - 4) - 1`). At the chamber generators, `k ≥ 1`, odd `L ≥ 4^8`,
every sufficiently large power `M` of `L` and every charge below the ceiling:
(0) the charge condition `c_S e^{1/4-5ε} ≤ 1` at `κ_d`, and the box-coordinate continuity of the
local terms (the first clause of the merged theorem, the premise `hV` of the logarithm identity);
(1) for every incoming datum `(m', E, y)` with the premises of the holomorphy clause, at every
`ζ ∈ R̃_k^- × 𝔛_k`, every wall-connected `Y` and every box point `z ∈ [-p₀, p₀]`,
`‖F(z, Y; ζ)‖_{(w_l; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ_d - 2κ₀ - 2) d_M(Y)}`;
(2) at every fermion boundary character `α_χ` and every incoming family `𝓔` with the four
properties of the chain (analyticity, evenness, `IsChamberZeroCovariant`,
`‖𝓔‖_{κ_d} ≤ 4 e^{1/4-7ε}`) and `|m_k| ≤ 4 e^{3/4-8ε}`: RN1's counterterm is scalar,
`M(𝓔) = m₀ 1`; `E_k^#` has no unit legs (`chamberFluctuationLogarithm_mem_supportAlg`, as in
the merged theorem); and the same bound holds at NLM1's data
`(m_k + m₀, R𝓔(· - A_χ), -m'⟨ψ̄, ψ⟩_□)` (the data of `chamberActivityLogarithm`) at every
`ζ ∈ R̃_k^- × 𝔛_k`. These are the premises `hcS`, `hV` and `hFb` of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_chamberFluctuationLogarithm` at `κ := κ_d`. -/
theorem exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_analytic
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
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1 ∧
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
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * K')),
        ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k)
            (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            m' E y
            𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * K') Y)) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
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
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * K')),
        ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k)
            (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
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
            𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * K') Y) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL8 : 4 ≤ L)
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hκ0 : 0 < (1 - (L : ℝ)⁻¹) / L :=
    div_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')) (by linarith)
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, hev⟩ :=
    exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_torusBlocks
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
  refine ⟨(key 0).1, (key 0).2.1, (key 0).2.2.1, fun αχ mₖ 𝓔 hAn hEv hZc hn hm ↦ ?_⟩
  refine (exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hnM hMK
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
  exact (key αχ).2.2.2 _
    (fun ζ hζ ↦ Set.mk_mem_prod (Extraction.sub_seam_mem_splitGaugeDomain (Set.mem_prod.1 hζ).1
      hnw αχ) (Set.mem_prod.1 hζ).2) mₖ _ (hAn.map _)
    ((activityNorm_legWeight_map_extendFamily_le hCT0 hh₁ hh₂ κd _ _ 𝓔).trans hn)
    (fun X ζ ↦ map_mem_even _ (hEv X ζ)) hm₀ hm

/-- **The bound on the local terms at the chamber activities, at every decay rate** (reduction,
NOT the source statement, of [NL1, eq:rgnl-F-bound], QED3.tex 31a47c5 l.11823–11824; the twin of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`, whose
statement it repeats verbatim with its rate `κ_d` quantified universally over the window): the
clauses of `exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_analytic` with the
incoming family `𝓔 ∈ K_k^{x,ℂ}(κ_d)` (`chamberActivitySpace` at the rate `κ_d`), whose
membership gives the analyticity, evenness and lattice requirement of the chain: at NLM1's data,
RN1's counterterm is `m₀ 1`, `E_k^#` has no unit legs and
`‖F(z, Y; ζ)‖_{(w_l; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ_d - 2κ₀ - 2) d_M(Y)}` at every
`ζ ∈ R̃_k^- × 𝔛_k`, every wall-connected `Y` and every box point, for every fermion boundary
character `α_χ` (the source's antiperiodic `α_χ = π / e` included). -/
theorem exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_chamber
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
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1 ∧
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
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * K')),
        ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k)
            (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            m' E y
            𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * K') Y)) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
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
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ Y : Finset (Fin 3 → ZMod (L * K')),
        ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected →
        ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Set.Icc (-p₀) p₀,
        weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k)
            (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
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
            𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κd - 2 * decay₀ - 2) * Polymer.size (L * K') Y) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, hev⟩ :=
    exists_chargeCeiling_weightedCoeffNorm_chamberFiniteActivity_le_analytic w ρ
      hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, fun κd hκ hLκ ↦
    (hev κd hκ hLκ).mono fun M hM ↦ ?_⟩
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē hē ↦ ⟨ē, hē.1, fun e he heē ↦ ?_⟩
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀
  have H := hē.2 e he heē m q ν' 𝒳 p₀ wW wl hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL h𝒴 hm0 hm1
    hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀
  exact ⟨H.1, H.2.1, H.2.2.1, fun αχ mₖ 𝓔 h𝓔 ↦ H.2.2.2 αχ mₖ 𝓔
    (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h𝓔)
    (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔)
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔)⟩

end ChamberRate

end AbelianGauge
