/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroOutgoingSum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepMass

/-!
# The exponent form of the level-zero step

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0` (l.12730–12741), proof l.12831–12841: "Insert
these identities in eq:rg-step-density-identity. All exponents are even and commute, so their sums
give eq:rgnl-exact-step" (l.12837–12840). The even part of a finite Grassmann algebra is a
commutative Banach algebra (`WeightedEven`), so a scalar summand of an exponent leaves the
exponential as a factor. At the data of the level-zero step the outgoing evaluation of
`∑_{Y ∈ 𝒫_1} 𝓔⁺(Y; ζ)` is the determinant sum plus the level-zero activities of the exponent
(`map_sum_levelZeroStepActivity_eq_algebraMap_add_sum`), so its exponential is
`exp(∑ δE^det) · exp(∑ Ψ)`; with the mass slot of the step
(`map_smul_pairMap_gaussianForm_levelZero_eq_chamberStepInteraction`) the evaluated interaction of
the OUTPUT density at level one with mass `L m` and activity `𝓔⁺` is the image of the level-zero
mass form plus that sum.

* `ExteriorAlgebra.WeightedEven.exp_algebraMap_add`: `exp(a + y) = e^a exp y` for a scalar `a`.
* `AbelianGauge.chamberStepInteraction_eq_add_map_sum`: the evaluated interaction is the one with
  no activity plus the evaluated sum of the activities.
* `AbelianGauge.exists_val_eq_and_exp_eq_exp_smul_exp_levelZeroStepActivity` (THE EXPONENT FORM,
  l.12837–12841): the outgoing evaluation of `∑_{Y ∈ 𝒫_1} 𝓔⁺(Y; ζ)` has an even lift, and the
  exponential of every even lift is `exp(∑_X δE^det(X; ζ_L)) · exp(∑_X Ψ X)`.
* `AbelianGauge.chamberStepInteraction_levelZeroStepActivity_eq_map_gaussianForm_add`: the
  evaluated interaction `I_1^x[L m, 𝓔⁺](H_1^ph A', 𝒞')` of the output density is the image of the
  level-zero mass form plus `∑_X δE^det(X; ζ_L) + ∑_X Ψ X`.

Not stated here: the insertion into the frame theorem of the step, `(EX₀)`, `(IN₀)` and the
clause l.12739–12741.

## References

* QED3.tex 31a47c5: l.10863–10866, l.12730–12741, l.12831–12841.
-/

@[expose] public section

noncomputable section

namespace ExteriorAlgebra.WeightedEven

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis I ℂ M) (w : I → ℝ)
  [Fintype I] [LinearOrder I] [Fact (∀ i, 0 < w i)]

/-- **A scalar summand leaves the exponential as a factor** (the even part of a finite Grassmann
algebra is a commutative Banach algebra): `exp(a + y) = e^a exp y` for every scalar `a`. -/
theorem exp_algebraMap_add (a : ℂ) (y : WeightedEven b w) :
    NormedSpace.exp (algebraMap ℂ (WeightedEven b w) a + y) =
      Complex.exp a • NormedSpace.exp y := by
  have h : NormedSpace.exp (algebraMap ℂ (WeightedEven b w) a + y) =
      NormedSpace.exp (algebraMap ℂ (WeightedEven b w) a) * NormedSpace.exp y := by
    let _ : NormedAlgebra ℚ (WeightedEven b w) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_add
  rw [h, ← NormedSpace.algebraMap_exp_comm, ← Algebra.smul_def, Complex.exp_eq_exp_ℂ]

end ExteriorAlgebra.WeightedEven

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace

section Interaction

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

omit [NeZero L] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] in
/-- **The evaluated interaction splits into its mass part and its activity part** (QED3.tex
31a47c5 eq:rg-step-interaction-action l.10636–10639; generic, every activity family):
`I_k^x[m, 𝓔](𝒜, C) = I_k^x[m, 0](𝒜, C) + ev_B ∑_{X ∈ Pol} 𝓔(X; 𝒜, C)` with
`B = 𝒜 + C + A_χ`. -/
theorem chamberStepInteraction_eq_add_map_sum (hT : T = L ^ k * N) (cube : ChamberSite T → Cb)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C =
      chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol (fun _ _ ↦ 0) 𝒜 C +
        ExteriorAlgebra.map (pairMap
          (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
            (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
            (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
            (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ)))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
            (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
            (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
            (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ)))))
          (∑ X ∈ Pol, 𝓔 X (𝒜, C)) := by
  simp only [chamberStepInteraction, stepInteraction, Finset.sum_const_zero, add_zero, map_add]

end Interaction

section LevelZeroExponent

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The exponent form of the level-zero step** (QED3.tex 31a47c5 l.12837–12841 at `k = 0`:
"All exponents are even and commute, so their sums give eq:rgnl-exact-step"; with l.12831–12836,
`𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)` of l.12730–12734). WEAKER THAN THE PRINT, said first: the
determinant family `E^d` is any family (at `E^d_0 = chamberDeterminantTerm … 0` its sums are those
of the determinant quotient,
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale`); the
statement is at the data of `map_sum_levelZeroStepActivity_eq_algebraMap_add_sum` (one outgoing
pair `ζ = (H_1^ph A', 𝒞')`). A THEOREM: the outgoing evaluation `ev'` of `∑_{Y ∈ 𝒫_1} 𝓔⁺(Y; ζ)`
has an even lift `v`, and for every even lift `exp v = exp(∑_{X ∈ 𝒫_0} δE^det(X; ζ_L)) ·
exp(∑_{X ∈ 𝒫_0} Ψ X)`: the lift is `∑ δE^det + ∑ Ψ` (`val` is injective) and the scalar summand
leaves the exponential (`WeightedEven.exp_algebraMap_add`). -/
theorem exists_val_eq_and_exp_eq_exp_smul_exp_levelZeroStepActivity
    (hL : 1 < L)
    (hT : L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K')) (hsc : L ^ 0 * M ≤ L * L ^ 0 * M)
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K'))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K')) (ρ μ q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
    [NeZero ℓ] (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))] (m : ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (hζ : ζ = (chamberPhotonField L (0 + 1) (M * K') hT' A', C'))
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (hζ₀ : ζ₀ = ((connectionScale L (L ^ 0) (M * K') ζ).1 + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ 0) (M * K') ζ).2))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (B' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (hB' : B' = chamberPhotonField L (0 + 1) (M * K') hT' A' + C' +
      chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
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
            ζ₀)) :
    (∃ v : WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      WeightedEven.val _ 1 v =
    ExteriorAlgebra.map (pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x))
          ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
          (chamberPairQuotient L (0 + 1) (L * L ^ 0 * M) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α B'))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x))
          ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
          (chamberPairQuotient L (0 + 1) (L * L ^ 0 * M) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α (-B'))))
      (∑ Y ∈ connectedPolymers K',
        (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
            (connectionScale L (L ^ 0) (M * K'))
            (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ +
          levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
            wl 𝒳 𝒳 𝒳 Y ζ))) ∧
    ∀ v : WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
      WeightedEven.val _ 1 v =
    ExteriorAlgebra.map (pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x))
          ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
          (chamberPairQuotient L (0 + 1) (L * L ^ 0 * M) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α B'))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * (M * K'))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ (0 + 1)) (M * K') (siteCast hT' x))
          ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
          (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
          (chamberPairQuotient L (0 + 1) (L * L ^ 0 * M) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α (-B'))))
      (∑ Y ∈ connectedPolymers K',
        (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
            (connectionScale L (L ^ 0) (M * K'))
            (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ +
          levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
            wl 𝒳 𝒳 𝒳 Y ζ)) →
      NormedSpace.exp v =
        Complex.exp (∑ X ∈ 𝒳, determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ)) •
          NormedSpace.exp (∑ X ∈ connectedPolymers (L * K'), Ψ X) := by
  have h5 := map_sum_levelZeroStepActivity_eq_algebraMap_add_sum hL hT hsc hT' h₀ h ρ μ q α αχ A'
    C' β ℓ Γ τ m h𝒳 bE p₀ wl f Ed ζ hζ ζ₀ hζ₀ B hB B' hB' φ hφ Ψ hΨ
  have hv : WeightedEven.val _ 1 (algebraMap ℂ (WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
      (∑ X ∈ 𝒳, determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ)) +
        ∑ X ∈ connectedPolymers (L * K'), Ψ X) =
      algebraMap ℂ _ (∑ X ∈ 𝒳, determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ)) +
        ∑ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) := by
    simp only [map_add, AlgHom.commutes, map_sum]
  refine ⟨⟨_, hv.trans h5.symm⟩, fun v hv' ↦ ?_⟩
  rw [WeightedEven.val_injective _ _ (hv'.trans (h5.trans hv.symm)),
    WeightedEven.exp_algebraMap_add]

/-- **The evaluated interaction of the output density at the outgoing activity** (QED3.tex
31a47c5 thm:rgnl-current-step at `k = 0`, l.12730–12738: `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`,
`m⁺ = L m`; proof l.12831–12841 with l.10863–10866). WEAKER THAN THE PRINT, said first: as in
`exists_val_eq_and_exp_eq_exp_smul_exp_levelZeroStepActivity` (any determinant family `E^d`, one
outgoing pair `ζ`); the identity is in the generator algebra, the density of the step is not
stated. A THEOREM: at the data of the level-zero step, the evaluated interaction
`I_1^x[L m, 𝓔⁺](H_1^ph A', 𝒞')` of the OUTPUT density (`chamberStepInteraction` at `k = 0 + 1` on
`(ℤ/L L^0 (M K'))³`, charge `L^{1/2} q`, character `L^{-1/2} α_χ`, reference mass `L μ`, leg cutoff
`L L^0 M`, the polymers `𝒫_1 = connectedPolymers K'`, any cube map) is
`φ_*(-m ⟨Ψ̄, Ψ⟩^ch) + ∑_{X ∈ 𝒫_0} δE^det(X; ζ_L) + ∑_{X ∈ 𝒫_0} Ψ X`, the image of the level-zero
mass form under the means `φ` plus the evaluated sum of
`map_sum_levelZeroStepActivity_eq_algebraMap_add_sum`
(`map_smul_pairMap_gaussianForm_levelZero_eq_chamberStepInteraction`,
`chamberStepInteraction_eq_add_map_sum`). -/
theorem chamberStepInteraction_levelZeroStepActivity_eq_map_gaussianForm_add
    (hL : 1 < L)
    (hT : L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K')) (hsc : L ^ 0 * M ≤ L * L ^ 0 * M)
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K'))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K')) (ρ μ q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
    [NeZero ℓ] (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))] (m : ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (hζ : ζ = (chamberPhotonField L (0 + 1) (M * K') hT' A', C'))
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (hζ₀ : ζ₀ = ((connectionScale L (L ^ 0) (M * K') ζ).1 + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ 0) (M * K') ζ).2))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (B' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (hB' : B' = chamberPhotonField L (0 + 1) (M * K') hT' A' + C' +
      chamberSeamField (L * L ^ 0 * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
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
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')) :
    chamberStepInteraction ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
              wl 𝒳 𝒳 𝒳 Y ζ')
        (chamberPhotonField L (0 + 1) (M * K') hT' A') C' =
      ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) • 1)) +
        (algebraMap ℂ _ (∑ X ∈ 𝒳, determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ)) +
          ∑ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X)) := by
  have h5 := map_sum_levelZeroStepActivity_eq_algebraMap_add_sum hL hT hsc hT' h₀ h ρ μ q α αχ A'
    C' β ℓ Γ τ m h𝒳 bE p₀ wl f Ed ζ hζ ζ₀ hζ₀ B hB B' hB' φ hφ Ψ hΨ
  have hm := map_smul_pairMap_gaussianForm_levelZero_eq_chamberStepInteraction L (M * K') hL ρ μ
    q α αχ m (L * L ^ 0 * M) A' C' h₀ h hT' hT.symm B hB cube (connectedPolymers K')
  subst hφ hB' hζ
  rw [chamberStepInteraction_eq_add_map_sum]
  exact congrArg₂ (· + ·) hm.symm h5

end LevelZeroExponent

end AbelianGauge
