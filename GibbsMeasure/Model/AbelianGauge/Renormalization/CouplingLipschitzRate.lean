/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationBound

/-!
# The scaled correction at the ordered constants, at every decay rate

[NL1, prop:rgnl-scaled-correction] at the ordered constants
(`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le`,
CouplingLipschitz) fixes ONE polymer decay rate `κ_d = 9 κ₀ + 7`: it takes the rate from
`exists_pow_chargeCeiling_activityNorm_conditions` (PhotonDomainPreservation). The print allows
every rate of eq:rg-contraction-polymer-parameters (QED3.tex 31a47c5 l.10016–10019, the window
`7 κ₀ + 7 ≤ κ ≤ L (κ - 6 κ₀ - 4) - 1`). This file states the same theorem for EVERY rate of the
window, with the constants `(ϑ, C, C_V, C_C, C_P, γ_P)` chosen BEFORE the rate (uniform in it) and
only the threshold of `M` and the charge ceiling after it:

* `exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_rate`: the
  twin of the ordered theorem with `∃ κ_d` replaced by `∀ κ_d` in the window; proof: the proof of
  the ordered theorem with the every-rate conditions
  `exists_pow_chargeCeiling_activityNorm_conditions_of_rate` (ChamberFluctuationBound).

This is the first link of the every-rate chain of the window estimates at `k ≥ 1` (the torus
blocks, `…_le_analytic`, the membership and the Lipschitz bound of the scaled correction, the window
estimates, the levels of the tuned flow). No carrier statement is edited.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5): prop:rgnl-scaled-
  correction (l.12525–12538), prop:ordered-constants (l.20899–20923, l.21138–21149).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  AffineSignedPerm

namespace AbelianGauge

open ZMod

section Rate

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter

/-- **[NL1, prop:rgnl-scaled-correction] at the ordered constants, at EVERY decay rate** (the
every-rate twin of `exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le`;
the same reduction of the norm clause on `Ball_k^x(4)` and of eq:rgnl-coupling-Lipschitz on
`Ball_k^x(1)`, QED3.tex:12525–12538 at 31a47c5, to the structural data and the scalar mass
extraction, with the same premises and the same owed clauses: the structural premises at the
concrete QED objects, the remaining clauses of `E_k^* ∈ K_{k+1}^{x,ℂ}`, real data, `k = 0`,
`𝒞 = 0`). In the order of prop:ordered-constants (QED3.tex:20899–20923, 21138–21149), after `L`
(odd, `L > 1`) and the chamber data there are the fermion constants `(ϑ, C, C_V, C_C)` and the
photon constants `(C_P, γ_P)` such that for EVERY polymer decay rate `κ_d` with
eq:rg-contraction-polymer-parameters (l.10016–10019,
`7 κ₀ + 7 ≤ κ_d ≤ L (κ_d - 6 κ₀ - 4) - 1`), every
sufficiently large power `M` of `L` (threshold depending on `κ_d`), all `D_c, R_π, b₀` and
`0 < ε ≤ 1/200` there is a charge ceiling `ē > 0` (depending on `κ_d`) below which both clauses
hold at the rate `κ_d`, at every scale `k`, every charge `0 < e ≤ ē` and every fine penalty
`b' ∈ [1 - L⁻¹, 1]`. The constants do not depend on `κ_d`. Proof: that of the ordered theorem, with
the smallness conditions discharged by `exists_pow_chargeCeiling_activityNorm_conditions_of_rate`
at `κ_d` (the ordered theorem uses `exists_pow_chargeCeiling_activityNorm_conditions`, which fixes
`κ_d = 9 κ₀ + 7`). -/
theorem exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_rate
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {b κ : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hκpos : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (Dc Rπ b₀ ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      0 ≤ Dc → 0 ≤ Rπ → Dc + 2 * Rπ ≤ 6 * L →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k Kc K' sc : ℕ} [NeZero Kc] [NeZero K'] {B Bc : Type*} [DecidableEq B] [DecidableEq Bc]
          (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
          (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
          (Γ : Matrix s s ℂ)
          (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
            ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
          (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (b' c' : ℝ) (V V' : Matrix s s ℂ)
          (bT μT hT ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      ∀ (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
          (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Fin 3 → ZMod (L * Kc)) {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
          (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) {dom' : Set D'},
      sc * (L * Kc) = L ^ k * (L * (M * K')) →
      (∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) →
      M * (L * Kc) = L * (M * K') →
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ) →
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      IsTorusBlocks (L * ℓ₁) β →
      IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      Γ.IsHermitian →
      Γ * Γ = 1 →
      1 - (L : ℝ)⁻¹ ≤ b' →
      b' ≤ 1 →
      0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
        b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') →
      0 ≤ a * b' →
      κ / ℓ₁ ≤ a * b' →
      0 ≤ m →
      m ≤ 1 / ℓ₁ →
      L * ℓ₁ ∣ sc →
      Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K')) →
      ℓ₁ = L ^ k →
      (∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
        blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
        SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
            K')))} {Λ : ℝ},
      1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
        ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * ℓ₁) →
      ∀ {θ₀ θ₁ : ℝ},
      (∀ x x', (ℓ₁ : ℝ) * torusDist (β₁ x) (β₁ x') ≤ torusDist x x' + Dc * ℓ₁) →
      (∀ z z', π z = π z' → torusDist z z' ≤ Rπ) →
      ∀ {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)},
      (∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) →
      ∀ {CT : ℝ},
      |q| = e →
      Λ ≤ 3 * (L * ℓ₁) →
      θ₀ * ℓ₁ = e ^ (-3 / 4 + ε) →
      θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) →
      Fintype.card s ≤ 4 →
      (∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) →
      (∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1) →
      ∀ {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))},
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      wW ≤ 7 →
      wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * sc ^ 3) = M ^ 3 →
      0 < b₀ →
      b₀ ≤ bT →
      0 ≤ μT →
      μT ≤ 1 →
      |hT| ≤ 1 →
      reconstructionRowConstant L b₀ = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
        (X : Set (Fin 3 → ZMod (L * Kc)))).Connected) →
      ∀ {J : Type*} [Fintype J] [LinearOrder J]
          (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)
            →ₗ[ℂ]
            (J → ℂ)) {w' : J → ℝ},
      0 ≤ w' →
      (∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
          →
      (∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
        (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      sc = M * ℓ₁ →
      p₀ ≤ e ^ (-ε / 4) →
      ∀ [Nonempty s] {𝒮 : Finset (Finset (Fin 3 → ZMod (L * Kc)))},
      (∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected) →
      ∀ σ : Finset (Fin 3 → ZMod (L * Kc)) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ,
      (∀ X v, ‖σ X v‖ = 1) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * Kc)))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous
            (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
            (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
              Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT
              hT ν'
                m' E y
                𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν'
          m' E
            y 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c'
            V V' bT μT hT ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * Kc)) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
            ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K')))
            sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn U E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      (∀ (δ : ℝ) (m₁ m₂ : ℂ) (E₁ E₂ : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L
        ^ k * (L * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'))))
        (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L *
        (M * K'))) ×ₗ Fin 2 → ℂ)) (y₁ y₂ : Finset (Fin 3 → ZMod (L * Kc)) → ExteriorAlgebra ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        0 ≤ δ → δ < 3 → IsAnalyticOn U E₁ → IsAnalyticOn U E₂ →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E₁ ≤ ENNReal.ofReal (3 * e ^ (1 / 4 - 7 * ε)) →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (E₂ - E₁) ≤ ENNReal.ofReal (δ * (3 * e ^ (1 / 4 - 7 *
          ε))) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod
          (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1
          / 4 + ε))) (y₁ X) ≤ 8 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod
          (L * (M * K'))) ×ₗ Fin 2)) (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1
          / 4 + ε))) (y₂ X - y₁ X) ≤ δ * (8 * M ^ 3 * e ^ (1 / 4 - 8 * ε))) →
        (∀ X, y₁ X ≠ 0 → ∃ c, X = {c}) → (∀ X, y₂ X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M *
          K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X ζ, E₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M *
          K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y₁ X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc
          s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) → (∀ X, y₂ X ∈ CliffordAlgebra.even (0 :
          QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))) →
        ‖m₁‖ ≤ 2 * e ^ (3 / 4 - 8 * ε) → ‖m₂ - m₁‖ ≤ δ * (2 * e ^ (3 / 4 - 8 * ε)) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c' V V' bT μT hT ν' m₂ E₂ y₂ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ) - reblockFamily 𝒳' (fun X ↦
          X.image (torusCoarse L Kc)) f scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ
          τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m₁ E₁ y₁ 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (2 * δ / 3))) ∧
      (∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold
          e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1
          + 3 * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M)
          θ (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) →
        ∀ (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M
        * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)) {m₀ : ℂ},
        IsAnalyticOn U 𝓔 →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
          sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X
          ↦ 𝓔 X 0) c = m₀ • 1) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
          scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
          ℓ₁ c'
            V V' bT μT
          hT ν' (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex
          sc (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
          0) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔
          X (ζ.1 - c, ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀)
          0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      ∀ (c : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      (∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ (connectionThreshold e
        ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3
        * ε)), (ζ.1 - c, ζ.2) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) →
      ∀ (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L
        * (M * K')))) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) →
        ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K')))
        ×ₗ Fin 2 → ℂ)) {m₀₁ m₀₂ : ℂ},
      IsAnalyticOn U 𝓔₁ →
      IsAnalyticOn U 𝓔₂ →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
        (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
        (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1
        + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
        sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K')))
        sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
      (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
        x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦
        𝓔₁ X 0) c = m₀₁ • 1) →
      (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
        x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ (fun X ↦
        𝓔₂ X 0) c = m₀₂ • 1) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
        scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α
        ℓ₁ c' V
          V' bT μT hT
        ν' (m₁ + m₀₁) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex sc
        (L * Kc) x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₁ X
        (ζ.1 - c, ζ.2))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc) x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L
        ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴
        Λp X ζ) -
        reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f scale (fun X ζ ↦
          chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT
          hT ν'
            (m₂ + m₀₂)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L
          * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) 𝒮 ν' σ 0 𝓔₂ X
          (ζ.1 - c, ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc (L * Kc)
          x.1) (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂)
          0) 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) +
        (activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^
          (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (𝓔₁ - 𝓔₂)).toReal /
        e ^ (1 / 4 - 7 * ε))) := by
  obtain ⟨ϑ, hϑ, hϑL, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, hinst⟩ :=
    exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le γ w ρ hγ hγγ hw hρ
      hw0 hw3 hρ1 L hL hL1 hb hκpos hα0 hα1 hθ0 hθ1 bE
  have hγw : 0 < topRate ϑ γP := lt_min hϑ (half_pos hγP)
  obtain ⟨cγ, hcγ1, hrows⟩ := exists_summabilityConstant L κb hγw hϑ
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, fun κd hκ hLκ ↦ ?_⟩
  refine (exists_pow_chargeCeiling_activityNorm_conditions_of_rate L hL hL1 b ϑ C CV CC CP hγP
    κd).mono fun M hM ↦ ?_
  intro _ Dc Rπ b₀ ε hε hε' hDc hRπ hDR
  obtain ⟨hLM, hM4L, hMF, -, hMlog, hR', hCw⟩ := hM
  -- the printed `C^F` of eq:constants-fermion-calibration at `a' = 2 C`, `κ' = κ_w + κ₀`
  have hrate := fermionRate_conditions_of_mul_le hϑ.le hϑL hDc hRπ hDR
    (by linarith [decay₀_nonneg] : (0 : ℝ) ≤ κd)
  have hr : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 54 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.2 NeZero.one_le) (by norm_num)
  obtain ⟨CΓ, hCΓ⟩ : ∃ CΓ : ℝ, CΓ = 2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
      128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C) := ⟨_, rfl⟩
  obtain ⟨CF, hCF⟩ : ∃ CF : ℝ, CF = 2 * max (max (304 * Real.exp 1 * max 1 b * (2 * C) *
      ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) (max (CΓ * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27)
        (32 * Real.exp 1 * max 1 (b ^ 2) * (2 * C) * Real.exp (27 * (κd + decay₀ + 3 + decay₀)))))
      (max ((1 + 2 * Real.exp 1) * Real.sqrt 2 * max 1 (1 - (L : ℝ)⁻¹)⁻¹)
        (max (304 * Real.exp 1 * max 1 b * (2 * C))
          (max CΓ (Real.exp 1 * b ^ 2 * (32 * (2 * C)) ^ 2)))) :=
    ⟨_, rfl⟩
  obtain ⟨hCFJ, hCFGΓ⟩ := fermionRows_le_printedFermionConstant (L := L) (by omega) hb hb1 hC
    (le_mul_of_one_le_left hC one_le_two) hr hrate.1 hrate.2.1 hrate.2.2 CΓ CF hCΓ hCF
  obtain ⟨Cw, hCwdef⟩ : ∃ Cw : ℝ,
      Cw = topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) (topRate ϑ γP) M := ⟨_, rfl⟩
  obtain ⟨hCw1, hCwJ, hCwGΓ, hCwP, hch⟩ := hCw Dc Rπ _ CF hγw.le hCFJ hCFGΓ Cw hCwdef
  obtain ⟨ē, hē, hē'⟩ := hch cγ (reconstructionRowConstant L b₀) ε hε hε'
  refine ⟨ē, hē, fun e he heē ↦ ?_⟩
  obtain ⟨he1, hsmall, h160, hcharge, hcS, hcSL, hFV, hFH, hsJ, hG₁, hCW, hph⟩ := hē' e he heē
  intro k Kc K' sc _ _ B Bc _ _ p β β₁ m Γ τ π q a ℓ₁ _ _ _ b' c' V V' bT μT hT ν' 𝒳 p₀ _ wW wl
    _ _ hwW blk lblk 𝒴 h𝒴 D' _ _ scale dom' hsK hblk hMK hlblk hp hβt hβ₁t hL₁ hΓ hΓΓ hb'1 hb'2 hc'
    hdy
    hfy hcy hdi hfi hci hm0 hm1 hdvd hodd hN3 hℓ₁ hQPQ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr
    hτcb hΛcL θ₀ θ₁ hd hπ
    cube
    hcubeβ CT hq hΛL hθ₀ℓ hθ₁ℓ hcard hs4 hV hV' U hdomU h𝒳 hwW7 hwl hν' hvol hb₀ hbT hμ0 hμ1 hhT
    hCTdef Λp hΛp 𝒳' h𝒳' J _ _ f w' hw' hf hdom hscℓ hp₀
  obtain ⟨hrow, hbas, hcγ⟩ := hrows (M * K')
  obtain ⟨hCwG, hCwΓ⟩ := hCwGΓ b' hb'1 hb'2
  have hb' : 0 < b' := (sub_pos.2 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hL1))).trans_le hb'1
  subst hCTdef
  intro _
  exact hinst (M := M) (κd := κd) (dY := torusDist) (Dc := Dc) (Rπ := Rπ) (cγ := cγ) (e := e) (ε :=
    ε) (b₀ := b₀) (Cw := Cw) (γw := topRate ϑ γP) p β β₁ m Γ τ π q a b' ℓ₁ c' V V' bT μT hT ν' 𝒳 p₀
    wW wl hwW blk lblk h𝒴 scale hsK hblk hMK hlblk hp hβt hβ₁t hL₁ hΓ hΓΓ hb' hc' hdy hfy hcy hdi
    hfi hci hm0 hm1 hdvd hodd hN3 hℓ₁ hQPQ hΛ hctr hτd hτr hτb τf τc Λc hfr hτcr hτcb hΛcL hd
    torusDist_triangle hπ hcγ hcubeβ
    he he1 hε.le hε' hsmall hq hΛL h160 hθ₀ℓ hθ₁ℓ hcard hs4 hcharge hV hV' hdomU h𝒳 hR' hwW7 hwl hν'
    hvol hLM hb₀ hbT hμ0 hμ1 hhT rfl hκ hcS hΛp h𝒳' f hw' hf hLκ hcSL
    hdom hscℓ hM4L hCw1 hcγ1 hCwJ hCwG hCwΓ hCwP hγw (topRate_le_right ϑ γP) hrow hbas hMF hMlog
    hFV hFH hsJ hG₁ hCW hph hp₀

end Rate

end AbelianGauge
