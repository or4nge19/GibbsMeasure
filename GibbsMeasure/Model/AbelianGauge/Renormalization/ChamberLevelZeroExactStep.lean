/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepFrame
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPremises

/-!
# The exact step at level zero

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`: eq:rgnl-exact-step (l.12702–12706),
`T_0^x 𝓕_0^x[ε^v, m, 0] = 𝓕_1^x[ε^{v,+}, m⁺, 𝓔⁺]`, with the level-zero data
`𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`, `m⁺ = L m`, `ε^{v,+} = L³(ε^v + δε_0^0)` (l.12730–12738) and the
external scalar family `𝔓_1(Y, 𝒞') = ∑_{X̄^L = LY} (𝔓_0(X, 𝒞'_L) + E_0^det(X, 𝒞'_L))`
(eq:rgnl-external-scalar-map l.12659–12663). The right side is the carrier's input density of
level one, `chamberInputDensity` at `k = 0 + 1` on `(ℤ/L L^0 (M K'))³` (charge `L^{1/2} q`,
character `L^{-1/2} α_χ`, reference mass `L μ`, leg cutoff `L L^0 M`, the polymers
`𝒫_1 = connectedPolymers K'`); the prefactor of the frame theorem
(`stepTransform_chamberLevelZeroDensity_eq_smul_exp_add_levelZero_of_det`) is its normalisation
term by term: the reference determinant `det D_1(A'_χ)`, the vacuum `n_1 = (M K')³`
(`card (Fin 3 → ZMod (M K')) = (M K')³`), the external sum (one outgoing class per fine polymer,
`image_connectedPolymers_subset`), and the determinant shift inside the exponent.

* `AbelianGauge.levelZeroStepActivity_mem_even`: the outgoing activity `𝓔⁺(Y; ζ)` is even at
  every pair (the input density of level one takes this proof).
* `AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det`
  (`(EX₀)`, a REDUCTION in the determinant family: the premises `hD`, `hF`, `hΓ₀`, `hFb` and the
  constants of the frame theorem, named first).

Not stated here: `(EX₀)` with `hD` discharged in the frame of
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale` as one
statement; `(IN₀)`; the clause l.12739–12741 (`levelZeroStepScalars`); the premises `hF`, `hΓ₀`,
`hFb` at the step data.

## References

* QED3.tex 31a47c5: l.8154, l.9594–9599, l.12659–12663, l.12702–12706, l.12730–12741,
  l.12819–12841.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroExactStep

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The outgoing activity of the level-zero step is even** (QED3.tex 31a47c5 l.12730–12733,
`𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`; the evenness that the input density of level one requires,
eq:rg-step-input-density l.10650–10658): for every determinant family `E^d`, every outgoing
polymer `Y` and every pair `ζ`, `𝓛δE^det(Y; ζ) + E_0^*(Y; ζ)` lies in the even part (a scalar
reblocks to a scalar; `E_0^*` reblocks the connected-logarithm activity, which is even). -/
theorem levelZeroStepActivity_mem_even
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) :
    reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K')) f (connectionScale L (L ^ 0) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ +
      levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' Y ζ ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ
        (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) := by
  refine Subalgebra.add_mem _ (Extraction.reblockFamily_mem_even _ _ _ _
    (fun _ _ ↦ Subalgebra.algebraMap_mem _ _) Y ζ) ?_
  unfold levelZeroScaledCorrection
  exact Extraction.reblockFamily_mem_even _ _ _ _ (fun X ζ' ↦ by
    unfold levelZeroFluctuationLogarithm
    apply fluctuationActivity_mem_even) Y ζ

/-- **`(EX₀)`: the exact step at level zero, a REDUCTION in the determinant family** (QED3.tex
31a47c5 eq:rgnl-exact-step l.12702–12706 at `k = 0`, with l.12730–12738 and
eq:rgnl-external-scalar-map l.12659–12663; proof l.12819–12841). PREMISES, named first: `hD`
(the determinant quotient `det F_0(B) / det F_0(A_χ) = exp(∑_X δE^det(X; ζ_L) + ∑_X E^det(X,
ζ_L.2))` for the family `E^d`, l.12819–12825; at `E^d_0 = chamberDeterminantTerm ρ L M K' 0 μ q
α_χ` it is the conclusion of
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale` in that
frame); `hF` (`F_0(B)` invertible; the print asserts `det F_0 ≠ 0` in eq:level-zero-covariance
l.7730–7732 and states the step identities whenever `Γ_0(B)` exists, l.10341–10343); `hΓ₀`
(`Γ_0(1) = F⁻¹` at the block integration's `F`; the print's `Γ_0 = F_0⁻¹`, l.7732); `hFb`
(eq:rgnl-F-bound l.11822–11824 at `k = 0`); the constants `κ ≥ 7κ₀ + 7`, `0 ≤ e_F`,
`c_S e_F^{1/4-5ε_F} ≤ 1`. WEAKER THAN THE PRINT,
said first: those premises; `L ∣ M`, which follows from the print's standing `M = L^m` (l.6072,
l.7210, l.10243); the output density is the carrier's `chamberInputDensity` (normalised at the
boundary character, `48`-weighted level zero on the left); `ε^{v,+}` is the exact value
`L³(ε^v + δε_0^0)` with `δε_0^0 = sliceBoxEnergy` (the window l.12739–12741 is
`levelZeroStepScalars`, not restated). STATEMENT: `T_0^x` of the level-zero densities at the
photon block fields is the input density of level one with the data `ε^{v,+} = L³(ε^v + δε_0^0)`,
`m⁺ = L m`, the activity `𝓔⁺ = 𝓛δE^det + E_0^*(m, 0)` on `𝒫_1` and the external family
`𝔓_1(Y, 𝒞') = ∑_{X ∈ 𝒫_0, X̄^L = Y} (𝔓(X, 𝒞'_L) + E^det(X, 𝒞'_L))`, at `(A', 𝒞')`. -/
theorem stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det
    (hL : 1 < L) (hLo : Odd L) (hLM : L ∣ M) {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (h₂ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (e : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps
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
      (1 / (L : ℝ))).det)
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (hζ : ζ = (chamberPhotonField L (0 + 1) (M * K') hT' A', C'))
    (hD : (ChamberDirac.terminalFineMaps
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
      (1 / (L : ℝ))).det /
      (ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i
              +
            (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
            (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
            (siteCast h₀ v.1))
        (1 / (L : ℝ))).det =
      Complex.exp (∑ X ∈ connectedPolymers (L * K'),
          determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ) +
        ∑ X ∈ connectedPolymers (L * K'),
          externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') ζ).2))
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
    [NeZero ℓ] (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (hζ₀ : ζ₀ = ((connectionScale L (L ^ 0) (M * K') ζ).1 + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ 0) (M * K') ζ).2))
    (Fm : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
        * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
    (hFm : Fm =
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
    (hΓ₀ : levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ
      (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (1 / (L : ℝ)) (L ^ 0 * M)
      (expLinkC q fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod (L * K')) → ℂ) = Fm⁻¹)
    {κ eF εF : ℝ}
    (hFb : ∀ Y ∈ 𝒳,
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
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ eF)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * εF) ≤ 1)
    (h2ℓ : 2 * ℓ ≤ L ^ 0 * M) (hβ : IsTorusBlocks ℓ β)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (hφ : φ =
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
    (hu : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hΨ : ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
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
    {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
        (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
        (fun x ↦ chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
        (chamberStepOutgoingPhase L 0 (M * K') q A')
        (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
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
              externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1))
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
              wl 𝒳 𝒳 𝒳 Y ζ')
        (levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀ wl
          𝒳 𝒳 𝒳 f Ed)
        A' C' := by
  have hev := levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀ wl 𝒳 𝒳 𝒳
    f Ed
  have H := stepTransform_chamberLevelZeroDensity_eq_smul_exp_add_levelZero_of_det hL hLo hLM hρ
    hμ q α αχ εv m 𝔓 bE p₀ A' C' h₀ h₁ h₂ h hT' e B hB hF Ed ζ hζ hD β ℓ Γ τ h𝒳 wl ζ₀ hζ₀ Fm hFm
    hΓ₀ hFb hκ he hcS h2ℓ hβ lblk hlblk φ hφ u hu Ψ hΨ f cube
    ⟨_, chamberStepInteraction_mem_even ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT'
      cube ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) ((L : ℂ) * m)
      (connectedPolymers K') hev (chamberPhotonField L (0 + 1) (M * K') hT' A') C'⟩ rfl
  have hcard : (Fintype.card (Fin 3 → ZMod (M * K')) : ℂ) = ((M * K' : ℕ) : ℂ) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hmaps : ∀ X ∈ connectedPolymers (L * K'),
      X.image (torusCoarse L K') ∈ connectedPolymers K' :=
    fun X hX ↦ image_connectedPolymers_subset L K' (mem_image_of_mem _ hX)
  have hs : -((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)) *
        (Fintype.card (Fin 3 → ZMod (M * K')) : ℂ)) +
      ∑ X ∈ connectedPolymers (L * K'), (𝔓 X (connectionScale L (L ^ 0) (M * K') (C', 0)).1 +
        externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') ζ).2) =
      -((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)) *
        ((M * K' : ℕ) : ℂ) ^ 3) +
      ∑ Y ∈ connectedPolymers K', ∑ X ∈ connectedPolymers (L * K') with
        X.image (torusCoarse L K') = Y,
        (𝔓 X (connectionScale L (L ^ 0) (M * K') (C', 0)).1 +
          externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') (C', 0)).1) := by
    rw [hcard, Finset.sum_fiberwise_of_maps_to hmaps]
    subst hζ
    rfl
  rw [H, hs]
  rfl

end LevelZeroExactStep

end AbelianGauge
