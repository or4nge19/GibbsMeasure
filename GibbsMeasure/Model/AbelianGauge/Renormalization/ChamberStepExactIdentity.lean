/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepExtractedFactor
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInsertion

/-!
# The exact identity of the step at `k ≥ 1` (a frame in `E^d` and `E^♯`)

QED3.tex 31a47c5 eq:rgnl-exact-step (l.12702–12706) in the proof of thm:rgnl-current-step
(l.12752–12836): the last assembly. The step transformation of the level-`k` input density
`𝓕_k^x[ε^v, m, 𝓔]` is the level-`k + 1` input density at
`ε^{v,+} = L³(ε^v + ε_v(𝓔) + δε⁰_k)`, `m⁺ = L(m + m(𝓔))`, the external scalar map
`𝔓_{k+1} = externalStep … 𝔓_k E^d` and the outgoing activity `𝓔⁺ = stepActivity … E^d E^♯ 𝓔`,
for every determinant family `E^d` and logarithm family `E^♯` for which the two premises of the
step-normalisation frame hold (coordinator ruling 35 item 4 (a): the assembly factors through the
two slots of `stepActivity`; the native families enter only through the block transformation and
the determinant quotient).

* `AffineSignedPerm.inputDensityAt_mk_eq_smul_exp_mul_exp`: a scalar summand of the interaction
  of an input density moves into its constant, and the exponential of the two remaining commuting
  even parts splits.
* `exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_of_blockTransform_of_det`: the
  FRAME theorem; its premises are named first.

## References

* QED3.tex 31a47c5: l.10760–10875, l.12659–12663, l.12695–12836.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] {p : (Fin (n + 1) → ℤ) →+ X} {γ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} {B : Type*} [DecidableEq B] [Fintype B] {β : X → B}
  {η b μ : ℝ} [LinearOrder (B × s)]

/-- **The interaction of an input density in three commuting parts** (QED3.tex 31a47c5
l.12826–12836 read in eq:rg-step-input-density l.10650–10658): if the even interaction is
`I = a · 1 + Ψ + U` with a scalar `a` and even `Ψ`, `U`, the input density at `I` is
`(det D(z₀, ψ₀))⁻¹ e^{-ε^v ℓ³ + 𝔓 + a} • (exp(-⟨Ψ̄, D(z, ψ) Ψ⟩) · (exp Ψ · exp U))` (the weighted
even Grassmann algebra is a commutative Banach algebra). -/
theorem inputDensityAt_mk_eq_smul_exp_mul_exp {εv : ℂ} {ℓ : ℕ} {ext a : ℂ}
    {z₀ : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ₀ : X → ℂˣ}
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : X → ℂˣ}
    {I : ExteriorAlgebra ℂ ((B × s) ×ₗ Fin 2 → ℂ)}
    (hI : I ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ ((B × s) ×ₗ Fin 2 → ℂ)))
    {Ψ U : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (h : I = algebraMap ℂ (ExteriorAlgebra ℂ ((B × s) ×ₗ Fin 2 → ℂ)) a +
      WeightedEven.val _ 1 Ψ + WeightedEven.val _ 1 U) :
    inputDensityAt p γ w ρ β η b μ εv ℓ ext z₀ ψ₀ z ψ ⟨I, hI⟩ =
      (((coarseOperatorC p γ w ρ β η b μ z₀ ψ₀).det)⁻¹ *
          Complex.exp (-(εv * (ℓ : ℂ) ^ 3) + ext + a)) •
        (NormedSpace.exp
            (WeightedEven.gaussianFormEven 1 (coarseOperatorC p γ w ρ β η b μ z ψ)) *
          (NormedSpace.exp Ψ * NormedSpace.exp U)) := by
  have hV : (⟨I, hI⟩ : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) =
      algebraMap ℂ (WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) a + (Ψ + U) :=
    WeightedEven.val_injective _ _ (by
      rw [map_add, map_add, AlgHom.commutes, ← add_assoc]
      exact h)
  have he : ∀ x y : WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1,
      NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
    let _ : NormedAlgebra ℚ (WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    intro x y
    exact NormedSpace.exp_add
  rw [hV]
  simp only [inputDensityAt]
  rw [WeightedEven.gaussianDensity_algebraMap_add]
  simp only [WeightedEven.gaussianDensity]
  rw [he, he]

end AffineSignedPerm

namespace AbelianGauge

section ExactIdentity

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The exact identity of the step at `k ≥ 1`: a FRAME theorem in the determinant family `E^d`
and the logarithm family `E^♯`** (coordinator ruling 35 item 4 (a); not a statement of the
print). Its premises, named first: `hF`, the block transformation of the extracted densities with
its fluctuation factor `exp(Σ_X Ψ X) · exp u`, where `Ψ X = (Ψ^c ∘ ev_k)_* E^♯(X; ζ_L)` and
`u = Ψ^c_* I_k^x[m', 𝓔^r](ζ_L)` (named by `hΨ`, `hu`; at `E^♯ = chamberActivityLogarithm` it is
route item B7, `exists_chargeCeiling_chamberStep_blockTransform_inputDensityAt_eq_smul_exp_mul_exp`,
whose insertion `L⁻¹ (1ᵀ H_k^c)ᵀ ⊗ (1ᵀ H̄_k^c)ᵀ` is this `Ψ^c` by `Matrix.transpose_one` and
`Matrix.one_mul`), and `hD`, the determinant quotient for `E^d` (at `E^d = chamberDeterminantTerm`
it is `exists_chargeCeiling_inv_det_mul_det_eq_inv_det_mul_exp_chamberStep`). Weaker than the
print, first: `k ≥ 1` (the print states the step for every `k ≥ 0`, with `𝓔 = 0` at `k = 0`);
the antiperiodic character only; the cube side in the box frame of route step B6c (`L ∣ M`, `M/L`
odd, `4 L < M`, `M ≥ M₀`; along `M = L^j` these hold eventually); the native instance of the two
premises is a separate statement. QED3.tex 31a47c5 eq:rgnl-exact-step l.12702–12706 with
l.12752–12836: from the step-normalisation frame
(`exists_chargeCeiling_stepTransform_chamberInputDensity_eq_smul_of_blockTransform_of_det`; route
steps A2, A1, A5 and the two premises) and the insertion identity
(`exists_chargeCeiling_chamberStepInteraction_stepActivity_eq_add_sum_add_map`; route steps B6a,
B5, B6c, A4), the scalar `Σ_X δE^det(X; ζ_L)` moves into the constant and the exponential of the
two commuting even parts splits (`inputDensityAt_mk_eq_smul_exp_mul_exp`), and the external sums
reblock (route step B6b, `sum_externalStep` with `image_connectedPolymers_subset`):
`T_k^x 𝓕_k^x[ε^v, m, 𝓔] = 𝓕_{k+1}^x[L³(ε^v + ε_v(𝓔) + δε⁰_k), L(m + m(𝓔)), 𝓔⁺]` with `𝔓_k` on
the left, `𝔓_{k+1} = externalStep … 𝔓_k E^d` and `𝓔⁺ = stepActivity … E^d E^♯ 𝓔` on the right,
for every selector `P` of the pair part, every mass `μ ∈ [0, 1]` of the density and every proof
that the outgoing activity is even. -/
theorem exists_chargeCeiling_stepTransform_chamberInputDensity_eq_succ_of_blockTransform_of_det
    {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
    ∀ (μ : ℝ) (M k K' : ℕ) [NeZero M] [NeZero K']
      [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))))],
      1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M → 0 ≤ μ → μ ≤ 1 →
    ∀ (κ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
    ∀ (εv m : ℂ)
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
    ∀ (P : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) →
        Prop) [DecidablePred P]
      (Ed : Finset (Fin 3 → ZMod (L * K')) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
      (Esharp : Finset (Fin 3 → ZMod (L * K')) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2 → ℂ))
      (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
          (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
        (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
          chamberSeamField (L ^ k * (L * (M * K'))) αχ →
    ∀ (Ψ : Finset (Fin 3 → ZMod (L * K')) →
        WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
      (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
      (V : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
        WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)) 1),
      (∀ X ∈ connectedPolymers (L * K'), val _ 1 (Ψ X) = ExteriorAlgebra.map (
          ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (1 / (L : ℝ)))ᵀ
            (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
              (chamberBlockPhase L k (M * K') q B e)⁻¹)
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
              (chamberBlockPhase L k (M * K') q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ) ∘ₗ
        pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K'))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6]
            ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (chamberPairQuotient L k (L ^ k * M) q α B))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K'))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6]
            ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (chamberPairQuotient L k (L ^ k * M) q α (-B))))
            (Esharp X
            (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
              (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')))) →
      val _ 1 u = ExteriorAlgebra.map
          ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (1 / (L : ℝ)))ᵀ
            (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
              (chamberBlockPhase L k (M * K') q B e)⁻¹)
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
              (chamberBlockPhase L k (M * K') q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ)
            (chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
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
              (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
              (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).1
              (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
              (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).2) →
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
              (NormedSpace.exp (∑ X ∈ connectedPolymers (L * K'), Ψ X) *
                NormedSpace.exp u))) →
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
    ∀ h𝓔p : ∀ Y ζ,
      (stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
            P
            (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
              (show L ^ k * M ≤ L * L ^ k * M by
                rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
            (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
            (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
              (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
            Ed Esharp (extendFamily _ 𝓔)) Y ζ ∈
        CliffordAlgebra.even (0 : QuadraticForm ℂ _),
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L (M * K'))
        (chamberStepBlockPhase L k (M * K') q αχ A' C') (1 / L) L
        (chamberStepOutgoingPhase L k (M * K') q A')
        (fun ζ ↦ chamberInputDensity ρ μ L k (L * (M * K')) (L ^ k * M) rfl
          (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ εv m (connectedPolymers (L * K')) 𝔓
          (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
          (chamberBlockField L (M * K') k bE A' ζ)
          (connectionScale L (L ^ k) (M * K') (C', 0)).1) =
      chamberInputDensity ρ (L * μ) L (k + 1) (M * K') (L * L ^ k * M)
        (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring)
        (fun x ↦ cubeIndex (L * L ^ k * M) K' x.1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
        ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
        ((L : ℂ) ^ 3 * (εv + chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔 +
          (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)))
        ((L : ℂ) * (m + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔))
        (connectedPolymers K')
        (externalStep (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (fun c ↦ (connectionScale L (L ^ k) (M * K') (c, 0)).1) 𝔓 Ed)
        (stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
            P
            (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
              (show L ^ k * M ≤ L * L ^ k * M by
                rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
            (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
            (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
              (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
            Ed Esharp (extendFamily _ 𝓔))
        h𝓔p A' C' := by
  obtain ⟨ē₁, hē₁, H1⟩ :=
    exists_chargeCeiling_stepTransform_chamberInputDensity_eq_smul_of_blockTransform_of_det L hL
      hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē₂, hē₂, M₀, H2⟩ :=
    exists_chargeCeiling_chamberStepInteraction_stepActivity_eq_add_sum_add_map hρ L hL hL38 hε
      hε' hα0 hα1 bE
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, M₀, fun q hq hqē μ M k K' _ _ _ _ _ _ _ hk hM hK' hLM hodd
    h4 hM₀ hμ0 hμ1 κ αχ hχ εv m 𝔓 𝓔 h𝓔K p₀ _ hp₀ A' hA' C' hC' P _ Ed Esharp B hB Ψ u V hΨ hu
    hV hF hD h𝓔p ↦ ?_⟩
  have hModd : Odd M := by
    rw [← Nat.div_mul_cancel hLM]
    exact hodd.mul hL
  have h2 := H2 q hq (hqē.trans (min_le_right _ _)) M k K' hk hM hK' hLM hodd h4 hM₀ A' hA' C'
    hC' αχ hχ μ hμ0 hμ1 P (m + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
    Ed Esharp (extendFamily _ 𝓔) B hB
  rw [← hu, ← Finset.sum_congr rfl hΨ, ← map_sum (WeightedEven.val (Pi.basisFun ℂ
    (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)] at h2
  have hζ : connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
      (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') =
      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
        (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A',
        (connectionScale L (L ^ k) (M * K') (C', 0)).1) :=
    Prod.ext (connectionScale_chamberPhotonField_fst L k (M * K') _ _ A' C') rfl
  have hext : ∑ Y ∈ connectedPolymers K', externalStep (connectedPolymers (L * K'))
      (fun X ↦ X.image (torusCoarse L K')) (fun c ↦ (connectionScale L (L ^ k) (M * K') (c, 0)).1)
      𝔓 Ed Y C' = ∑ X ∈ connectedPolymers (L * K'),
        (𝔓 X (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
          externalDeterminant Ed X (connectionScale L (L ^ k) (M * K') (C', 0)).1) :=
    sum_externalStep (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
      (fun c ↦ (connectionScale L (L ^ k) (M * K') (c, 0)).1) 𝔓 Ed (𝒴 := connectedPolymers K')
      (fun _ hX ↦ mem_connectedPolymers.2
        (connected_induce_image_torusCoarse (mem_connectedPolymers.1 hX))) C'
  refine (H1 q hq (hqē.trans (min_le_left _ _)) ρ μ M k K' hM hK' hModd κ αχ εv m 𝔓 𝓔 h𝓔K p₀
    hp₀ A' hA' C' hC' Ed (NormedSpace.exp (∑ X ∈ connectedPolymers (L * K'), Ψ X) *
      NormedSpace.exp u) V hV hF hD).trans ?_
  simp only [chamberInputDensity]
  rw [inputDensityAt_mk_eq_smul_exp_mul_exp _ h2, hext, hζ]

end ExactIdentity

end AbelianGauge
