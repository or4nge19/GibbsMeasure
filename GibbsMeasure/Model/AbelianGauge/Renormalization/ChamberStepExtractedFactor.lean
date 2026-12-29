/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepExtraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrableOn
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverse
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianDensityScalar

/-!
# The step transformation in the normalisation of the output density (a frame in `E^d`)

QED3.tex 31a47c5 prop:rg-step-density-identity (l.10760–10875) with l.12819–12825, in the proof
of thm:rgnl-current-step: the change of variables of the step (route step A2), the extraction at
the evaluated interaction (route step A1), the box normalisation (route step A5) and the
determinant quotient (route steps A6 and B4) turn the block transformation of the extracted
densities into the output normalisation `(det D_{k+1}(A'_χ))⁻¹ exp(-ε^{v,+} n_{k+1} + …)`.

* `AffineSignedPerm.inputDensityAt_mk_eq_of_eq_smul_one_add`: a scalar summand `-e ℓ³` of the
  interaction of an input density is a shift `ε^v ↦ ε^v + e` of its vacuum coefficient.
* `exists_chargeCeiling_stepTransform_chamberInputDensity_eq_smul_of_blockTransform_of_det`:
  a FRAME theorem in the determinant family `E^d` and the outgoing factor `Ξ` (coordinator ruling
  35 item 4 (a)); its two premises are named first.

## References

* QED3.tex 31a47c5: l.10760–10875, l.12752–12825.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] {p : (Fin (n + 1) → ℤ) →+ X} {γ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} {B : Type*} [DecidableEq B] [Fintype B] {β : X → B}
  {η b μ : ℝ} [LinearOrder (B × s)]

/-- **A scalar summand of the interaction is a shift of the vacuum coefficient** (QED3.tex
31a47c5 l.10766–10770, "Extraction gives `I_k^x[m, 𝓔] = -ε_v(𝓔) n_k + I_k^x[m', 𝓔^r]`", read in
the density eq:rg-step-input-density): if the even interaction is `I = -e ℓ³ · 1 + V`, the input
density at `I` is the input density at `V` with the vacuum coefficient `ε^v + e`. -/
theorem inputDensityAt_mk_eq_of_eq_smul_one_add {εv e : ℂ} {ℓ : ℕ} {ext : ℂ}
    {z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ₀ : X → ℂˣ}
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : X → ℂˣ}
    {I : ExteriorAlgebra ℂ ((B × s) ×ₗ Fin 2 → ℂ)}
    (hI : I ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ ((B × s) ×ₗ Fin 2 → ℂ)))
    (V : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1)
    (h : I = (-(e * (ℓ : ℂ) ^ 3)) • 1 + WeightedEven.val _ 1 V) :
    inputDensityAt p γ w ρ β η b μ εv ℓ ext z₀ ψ₀ z ψ ⟨I, hI⟩ =
      inputDensityAt p γ w ρ β η b μ (εv + e) ℓ ext z₀ ψ₀ z ψ V := by
  have hV : (⟨I, hI⟩ : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) =
      algebraMap ℂ (WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) (-(e * (ℓ : ℂ) ^ 3)) + V :=
    WeightedEven.val_injective _ _ (by
      rw [map_add, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact h)
  rw [hV]
  simp only [inputDensityAt]
  rw [WeightedEven.gaussianDensity_algebraMap_add]
  congr 1
  ring

end AffineSignedPerm

namespace AbelianGauge

section ExtractedFactor

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The step transformation in the normalisation of the output density: a FRAME theorem in the
determinant family `E^d` and the outgoing factor `Ξ`** (coordinator ruling 35 item 4 (a); not a
statement of the print). Its premises, named first: `hF`, the block transformation of the
EXTRACTED densities with its fluctuation factor written `Ξ` (route item B7, second part, with
`Ξ = exp(Σ_X ev E_k^#(X; 𝒜, 𝒞)) · exp(φ_* I_k^x[m', 𝓔^r](𝒜, 𝒞))` at the step; the theorem
`exists_chargeCeiling_chamberStep_blockTransform_inputDensityAt_eq_smul_exp_mul_exp`), and `hD`,
the determinant quotient for `E^d` (route steps A6 and B4; at `E^d = chamberDeterminantTerm` it is
`exists_chargeCeiling_inv_det_mul_det_eq_inv_det_mul_exp_chamberStep`). Weaker than the
print, first: `k ≥ 1`; the native instance of the two premises is a separate statement. The
exact-operator identities are used and name no weakened family: route step A2 (the change of
variables of the step, `exists_chargeCeiling_stepTransform_chamberInputDensity_eq_blockTransform`,
whose charge ceiling is the ceiling here), route step A1 (QED3.tex 31a47c5 l.10766–10770,
`chamberStepInteraction_extendFamily_eq_smul_one_add_remainder`, moved into the vacuum coefficient
by `inputDensityAt_mk_eq_of_eq_smul_one_add`) and route step A5 (l.10867–10870,
`μ_I(Box_k) = e^{-n_{k+1} L³ δε⁰_k}`, `pi_gaussianReal_box_toReal_eq_exp_step`). Statement: for
every charge `0 < q ≤ ē₀`, cube side `M ≥ 9` odd, `K' ≥ 13`, every rate `κ`, character `α_χ`,
`ε^v`, `m`, external family `𝔓_k`, `𝓔 ∈ K_k^{x,ℂ}(κ)`, box radius `0 < p₀ ≤ q^{-ε/4}`,
`A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`, every `E^d`, `Ξ` and extracted interactions `V(z)` at the box
connections (`m' = m + m(𝓔)`, `𝓔^r = R𝓔`): IF `hF` and `hD`, THEN
`T_k^x 𝓕_k^x[ε^v, m, 𝓔](A_k(ζ), 𝒞'_L) = (det D_{k+1}(A'_χ))⁻¹ exp(-L³(ε^v + ε_v(𝓔) + δε⁰_k)
n_{k+1} + Σ_X (𝔓_k(X, 𝒞'_L) + E^det(X, 𝒞'_L)) + Σ_X δE^det(X; 𝒜, 𝒞'_L)) •
(exp(-⟨Ψ̄', D_{k+1}(A'_χ') Ψ'⟩) · Ξ)` (QED3.tex 31a47c5 l.10872–10875 with l.12819–12825;
`D_{k+1}` the coarse operator of the output density at the mass `L μ`, the charge `L^{1/2} q` and
the character `L^{-1/2} α_χ`, `n_{k+1} = (M K')³`). -/
theorem exists_chargeCeiling_stepTransform_chamberInputDensity_eq_smul_of_blockTransform_of_det
    (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
    ∀ (ρ μ : ℝ) (M k K' : ℕ) [NeZero M] [NeZero K']
      [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))))],
      9 ≤ M → 13 ≤ K' → Odd M →
    ∀ (κ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
      (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
      (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
          ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
          (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
        ExteriorAlgebra ℂ
          (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (h𝓔K : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M))
      (p₀ : ℝ) [Fact (0 < p₀)], p₀ ≤ q ^ (-ε / 4) →
    ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
      A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
    ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
    ∀ (Ed : Finset (Fin 3 → ZMod (L * K')) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
      (Ξ : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
      (V : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
        WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)) 1),
      (∀ z, val _ 1 (V z) = chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
          (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ
          (m + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
          (connectedPolymers (L * K'))
          (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a ↦ (toLex (Sum.inl a, 0) :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers (L * K') L)
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
            (extendFamily _ 𝓔))
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE z))
          (connectionScale L (L ^ k) (M * K') (C', 0)).1) →
      ExteriorAlgebra.WeightedEven.blockTransform 1 1 1
        (Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
          (chamberBlockPhase L k (M * K') q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
          (chamberBlockPhase L k (M * K') q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ) e)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (fun ζ ↦ inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (εv + chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
          (L * (M * K'))
          (∑ X ∈ connectedPolymers (L * K'), 𝔓 X (connectionScale L (L ^ k) (M * K') (C', 0)).1)
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE ζ) +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              chamberPhotonField L k (L * (M * K')) rfl
                (chamberBlockFluctuation L (M * K') k bE ζ) +
                (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (V ζ)) =
        (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K'))
                  (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
              (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det)⁻¹ *
              Complex.exp (-((εv + chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                𝓔) * ((L * (M * K') : ℕ) : ℂ) ^ 3) +
                ∑ X ∈ connectedPolymers (L * K'),
                  𝔓 X (connectionScale L (L ^ k) (M * K') (C', 0)).1) *
          (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1)
              (M * K') (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField (L ^ k * (L *
                (M * K'))) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^ (k + 1) *
                  (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField (L ^ k * (L *
                (M * K'))) αχ)))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField (L ^ k * (L *
                  (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField (L ^ k * (L *
                  (M * K'))) αχ)))
          (1 / (L : ℝ))).det) •
          (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
              (ZMod.torusCast (L * L ^ k * (M * K'))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K') (siteCast (show L * L ^ k *
                  (M * K') = L ^ (k + 1) * (M * K') by ring) x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (k + 1)) (L * μ)
              (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) (M * K')
                  (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A' + C' +
                chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
              (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                (chamberPhotonField L (k + 1) (M * K') (show L * L ^ k * (M * K') = L ^ (k + 1) *
                    (M * K') by ring) A' + C' +
                  chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) *
            (((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal •
              Ξ)) →
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det)⁻¹ *
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det =
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K')
              (siteCast (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det)⁻¹ *
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              determinantShift Ed X
                ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A',
                (connectionScale L (L ^ k) (M * K') (C', 0)).1) +
            ∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant Ed X
                (connectionScale L (L ^ k) (M * K') (C', 0)).1) →
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L (M * K'))
        (chamberStepBlockPhase L k (M * K') q αχ A' C') (1 / L) L
        (chamberStepOutgoingPhase L k (M * K') q A')
        (fun ζ ↦ chamberInputDensity ρ μ L k (L * (M * K')) (L ^ k * M) rfl
          (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ εv m (connectedPolymers (L * K')) 𝔓
          (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
          (chamberBlockField L (M * K') k bE A' ζ)
          (connectionScale L (L ^ k) (M * K') (C', 0)).1) =
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K')
              (siteCast (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det)⁻¹ *
          Complex.exp (-((L : ℂ) ^ 3 * (εv +
              chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔 +
              (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)) * ((M * K' : ℕ) : ℂ) ^ 3) +
            ∑ X ∈ connectedPolymers (L * K'),
              (𝔓 X (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                externalDeterminant Ed X (connectionScale L (L ^ k) (M * K') (C', 0)).1) +
            ∑ X ∈ connectedPolymers (L * K'),
              determinantShift Ed X
                ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A',
                (connectionScale L (L ^ k) (M * K') (C', 0)).1))) •
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (coarseOperatorC (n := 2)
              (ZMod.torusCast (L * L ^ k * (M * K'))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K') (siteCast (show L * L ^ k *
                  (M * K') = L ^ (k + 1) * (M * K') by ring) x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (k + 1)) (L * μ)
              (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) (M * K')
                  (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A' + C' +
                chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
              (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
                (chamberPhotonField L (k + 1) (M * K') (show L * L ^ k * (M * K') = L ^ (k + 1) *
                    (M * K') by ring) A' + C' +
                  chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) *
          Ξ) := by
  obtain ⟨ē, hē, H2⟩ :=
    exists_chargeCeiling_stepTransform_chamberInputDensity_eq_blockTransform L hL hL38 hε hε' hα0
      hα1 bE
  refine ⟨ē, hē, fun q hq hqē ρ μ M k K' _ _ _ _ _ _ hM hK' hModd κ αχ εv m 𝔓 𝓔 h𝓔K p₀ _ hp₀ A'
    hA' C' hC' Ed Ξ V hV hF hD ↦ ?_⟩
  have hL1 : 1 ≤ L := NeZero.one_le
  have hK2 : 2 * (L + 2) ≤ L * K' := by
    have h2 := Nat.mul_le_mul_left L hK'
    omega
  have hbox := (pi_gaussianReal_box_toReal_eq_exp_step (L := L) (κb := κb) (M * K')
    (Fact.out : 0 < p₀)).1
  refine (H2 q hq hqē ρ μ M k K' (L * K') hM hK' (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) κ
    αχ εv m (connectedPolymers (L * K')) 𝔓 𝓔 h𝓔K p₀ hp₀ A' hA' C' hC').trans ?_
  refine Eq.trans ?_ (hF.trans ?_)
  · refine congrArg (WeightedEven.blockTransform 1 1 1 _ _ _ _ _ _ _) (funext fun z ↦ ?_)
    refine inputDensityAt_mk_eq_of_eq_smul_one_add _ (V z) ?_
    rw [hV z]
    exact chamberStepInteraction_extendFamily_eq_smul_one_add_remainder L k M K' ρ μ hq
      (hL.pow.mul hModd) hK2 h𝓔K q α αχ m _ _
  · rw [hbox, mul_right_comm _ (Complex.exp _), hD, ← Complex.coe_smul, mul_smul_comm, smul_smul]
    congr 1
    rw [Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin,
      sum_add_distrib]
    push_cast
    ring

end ExtractedFactor

end AbelianGauge
