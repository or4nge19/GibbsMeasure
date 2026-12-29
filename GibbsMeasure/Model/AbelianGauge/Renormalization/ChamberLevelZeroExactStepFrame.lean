/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepDataInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroOutgoingSum

/-!
# The exact step at level zero in the frame of the determinant quotient

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`: eq:rgnl-exact-step (l.12702–12706) with the
data l.12730–12738 and eq:rgnl-external-scalar-map (l.12659–12663), at the carrier's determinant
family `chamberDeterminantTerm ρ L M K' 0 μ q α_χ`, whose determinant quotient (l.12819–12825) is
the carrier's level-zero identity in the frame of one charge ceiling and one cube threshold.

* `exists_chargeCeiling_stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero`
  (in `AbelianGauge`): the composition of the exact step at level zero with the determinant
  quotient as ONE statement, a REDUCTION on `hΓ₀`, `hFb`, the constants and the background in
  `G̃_0`.

## References

* QED3.tex 31a47c5: l.8742–8745, l.12659–12663, l.12702–12706, l.12730–12738, l.12819–12825.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroExactStepFrame

/-- Label RV138-f. REDUCTION ON hFb IN A FRAME THAT IS NOT THE PRINT'S ORDER OF CONSTANTS. The frame
binds one charge ceiling ē₀ and one cube floor M₀ after (ρ, L, ε), before the charge q and the cube
side M. QED3.tex 31a47c5 chooses M, a large power of L (l.20912–20921), before the charge ceiling
(l.20847–20849, l.21145–21148), and its charge conditions contain M (3Me^ε ≤ 1, 96M³e^{1/4} ≤ 1,
88M³e^{1/4−6ε} ≤ 1, l.11252–11258; 'All are imposed by the fixed choice of the charge ceiling',
l.11268). The premise hFb is supplied on the carrier only below a ceiling that depends on M:
exists_pow_chargeCeiling_levelZeroFiniteActivity_bound gives it for a basis bE, 0 ≤ θ < 1 and p
fixed first, every sufficiently large power M of L and 0 < q ≤ ē(M), at κ = 9κ₀ + 7, e_F = q, ε_F =
ε, the printed weight h_0/4, the printed radius p₀ = (−log q)^p, ‖m‖ ≤ 8q^{3/4−8ε}, μ ≥ 0, α ≥ 0.
With no premise on F this statement is therefore known at those data and at q ≤ min(ē₀, ē(M)) only
[ChamberLevelZeroExactStepFrame:63: no statement at 3b488247 applies it with the premise supplied].
For ē(M) < q ≤ ē₀, for M not a power of L, for θ ≥ 1, another weight, radius or mass slot, no
statement supplies hFb and it is not shown that hFb holds: the uniformity of ē₀ in M is a property
of the reduction, not of the exact step.
**The exact step at level zero at the carrier's determinant terms, in the frame of the
determinant quotient, as ONE statement, a REDUCTION** (QED3.tex 31a47c5 eq:rgnl-exact-step
l.12702–12706 at `k = 0`, with l.12730–12738, eq:rgnl-external-scalar-map l.12659–12663 and the
determinant quotient l.12819–12825). PREMISES, named first (anonymous binders, named as in the
exact step at level zero): `hΓ₀` (`Γ_0(1) = F⁻¹`, l.7732; at the step data on `R̃_0^- × 𝔛_0` by
`exists_levelZeroCovariance_one_eq_inv_and_isUnit_det_levelZero_stepData`, in its own frame),
`hFb` (eq:rgnl-F-bound l.11822–11824 at `k = 0`), the constants `κ ≥ 7κ₀ + 7`, `0 ≤ e_F`,
`c_S e_F^{1/4-5ε_F} ≤ 1`, and the background `B ∈ G̃_0` (bound `q^{-1+ε}`, enlargement `5 M`; the
print has `R̃ + 𝔛 ⊂ G̃`, l.8742–8745). WEAKER THAN THE PRINT, said first: the frame of
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale`: one
charge ceiling `ē₀` and one cube threshold `M₀` fixed by `(ρ, L, ε)` before the data of the step
(that the print's ceiling and cube side meet them is not shown); `L ∣ M`, which follows from the
print's standing `M = L^m` (l.6072, l.7210, l.10243); `M/L` odd, `4L < M`, `M ≥ M₀`, `K' ≥ 13`;
a unit-mesh mass `μ ∈ (0, 1]`; a real character `α_χ`; the output density is the carrier's
`chamberInputDensity`; `ε^{v,+}` is the exact value `L³(ε^v + δε_0^0)`. The determinant family
is `E^d_0 = chamberDeterminantTerm ρ L M K' 0 μ q α_χ`: its quotient premise `hD` is DISCHARGED
in that frame, and the invertibility premise `hF` follows from it. STATEMENT: `T_0^x` of the
level-zero densities at the photon block fields is the input density of level one with
`ε^{v,+} = L³(ε^v + δε_0^0)`, `m⁺ = L m`, `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)` and
`𝔓_1(Y, 𝒞') = ∑_{X ∈ 𝒫_0, X̄^L = Y} (𝔓(X, 𝒞'_L) + E_0^det(X, 𝒞'_L))`, at `(A', 𝒞')`. BINDER
ORDER: `κb`, `Bt`, `G`, `ρ`, `L`, `ε`; `∃ ē₀`; `∃ M₀`; `q`; `M`, `K'`; `μ`; `α_χ`; the data. -/
theorem exists_chargeCeiling_stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero
    {κb : Type*} [Fintype κb] {Bt : Type*} [DecidableEq Bt] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀
    (α : ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (_ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (_ : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (_ : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (_ : IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) B)
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
    [NeZero ℓ] (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (_ : ζ₀ = ((connectionScale L (L ^ 0) (M * K')
        (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1 +
      fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
      (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2))
    (Fm : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
        * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
    (_ : Fm =
      ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))
    (_ : levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ
      (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (1 / (L : ℝ)) (L ^ 0 * M)
      (expLinkC q fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod (L * K')) → ℂ) = Fm⁻¹)
    {κ eF εF : ℝ}
    (_ : ∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α L m
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳 ζ₀ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * eF ^ (1 / 4 - 5 * εF) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y))
    (_ : 7 * decay₀ + 7 ≤ κ) (_ : 0 ≤ eF)
    (_ : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * εF) ≤ 1)
    (_ : 2 * ℓ ≤ L ^ 0 * M) (_ : IsTorusBlocks ℓ β)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (_ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ))
    (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
      ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ₀.1 + ζ₀.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ₀.1 + ζ₀.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α m 𝒳 bE p₀ wl 𝒳 𝒳 X
            ζ₀))
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')),
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
            chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 (M * K') q A')
          (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
            chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓
            (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
      chamberInputDensity ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
        ((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ))) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ↦
          ∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            (𝔓 X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1 +
              externalDeterminant (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
                (connectionScale L (L ^ 0) (M * K') (C'', 0)).1))
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X : Finset (Fin 3 → ZMod (L * K')) ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                (determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
              wl 𝒳 𝒳 𝒳 Y ζ')
        (levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀ wl
          𝒳 𝒳 𝒳 f (chamberDeterminantTerm ρ L M K' 0 μ q αχ))
        A' C' := by
  obtain ⟨ē₀, hē₀, M₀, H4⟩ :=
    exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale hρ hρ1
      L hLo hL hε
  refine ⟨ē₀, hē₀, M₀, ?_⟩
  intro q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ α εv m 𝔓 _ _ _ _ bE p₀ _ A' C' h₀ h₁
    h₂ h hT' e B hB hdom β ℓ _ Γ τ 𝒳 h𝒳 wl _ _ ζ₀ hζ₀ Fm hFm hΓ₀ κ eF εF hFb hκ he hcS h2ℓ hβ lblk
    hlblk φ hφ u hu Ψ hΨ f cube
  exact stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det_quotient hL
    hLo hLM hρ hμ q α αχ εv m 𝔓 bE p₀ A' C' h₀ h₁ h₂ h hT' e B hB
    (chamberDeterminantTerm ρ L M K' 0 μ q αχ) _ rfl
    (H4 q hq hqē M K' hLM hodd h4 hM₀ hK' μ hμ.le hμ1 αχ hχ hT' h h₀ A' C' B hB hdom) β ℓ Γ τ h𝒳 wl
    ζ₀ hζ₀ Fm hFm hΓ₀ hFb hκ he hcS h2ℓ hβ lblk hlblk φ hφ u hu Ψ hΨ f cube

end LevelZeroExactStepFrame

end AbelianGauge
