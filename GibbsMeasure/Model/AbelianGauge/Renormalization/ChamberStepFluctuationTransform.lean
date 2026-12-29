/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepFluctuationFactor
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrableOn

/-!
# Route item B7, second part: the block transformation of the step with its fluctuation factor

QED3.tex 31a47c5 l.10800–10838 (the block Gaussian integration of the step, route step A3) with
l.12807–12817 (route steps B2 and B3): the block transformation of the densities of the step at
the connections `𝒜 + Sq_k z + 𝒞 + A_χ` and the extracted interactions
`I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞)` is
`(det D_k(A_χ))⁻¹ e^{c} det K_k(𝒯) · exp(-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩) · μ_I(Box) ·
exp(Σ_X ev E_k^#(X; 𝒜, 𝒞)) · exp(I_k^x[m', 𝓔^r](𝒜, 𝒞; Ψ^c))`: the ζ-assembly
`exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral` with
its fluctuation integral evaluated by
`exists_chargeCeiling_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp_chamberStep`.

* `exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_exp`:
  a REDUCTION on the owed premise `h𝒴` of route step B2 (label L6).

## References

* QED3.tex 31a47c5: l.10675–10685, l.10800–10838, l.12752–12817.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section FluctuationTransform

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

open Classical in
/-- **Route item B7, the block transformation of the step with its fluctuation factor: a REDUCTION
on `h𝒴`** (the one owed premise of route step B2, label L6: the component restriction of the
first localization, prop:rgnl-finite-locality l.11593, at every box point; NOT proved here: this
statement without it is the theorem
`exists_chargeCeiling_chamberStep_blockTransform_inputDensityAt_eq_smul_exp_mul_exp` of
`ChamberStepFluctuationTheorem`).
Weaker than the print, first: a REDUCTION on `h𝒴`; `k ≥ 1`; the interactions are the EXTRACTED
ones `I_k^x[m', 𝓔^r]` with `m' = m_k + m(𝓔)` (route step A1 relates them to the densities of
the step; that identification and the steps A2, A4–A6, B4–B6 of the insertion are not part of this
statement). QED3.tex 31a47c5 l.10800–10838 with l.12807–12817: at the data of
thm:rgnl-current-step (as in
`exists_chargeCeiling_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp_chamberStep`), every
decay rate `κ_d` of the window fixed before `M` and the ceiling, every `ε^v`, `c` and every
insertion `φ = L⁻¹ (H_k^c)ᵀ ⊗ (H̄_k^c)ᵀ` of the external generators (the `Ψ^c` of the step, as
the ζ-assembly writes it): PROVIDED `h𝒴` holds at every box point, the block transformation of
the densities `𝓕(𝒜 + Sq_k z + 𝒞 + A_χ; I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞))` over the box with the
unit Gaussian measure is
`(det D_k(A_χ))⁻¹ e^{-ε^v (L N)³ + c} det K_k(𝒯) • (exp(-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩) ·
(μ_I(Box) • (exp(Σ_{X ∈ 𝒫_k} ev E_k^#(X; 𝒜, 𝒞)) · exp(φ_* I_k^x[m', 𝓔^r](𝒜, 𝒞)))))`. -/
theorem exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_exp
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M],
      ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      ∀ {k K' : ℕ} [NeZero K'] (m₀ : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (p₀ : ℝ) [Fact (0 < p₀)]
          [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
            (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
            (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
            (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
            (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      13 ≤ K' →
      1 ≤ k →
      0 ≤ m₀ →
      m₀ ≤ 1 / (L ^ k : ℕ) →
      p₀ ≤ q ^ (-ε / 4) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
        (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ = connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') →
      ∀ μ : ℝ, μ = (L : ℝ) ^ k * m₀ →
      ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ →
      ∀ Bz : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
          LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        (∀ z, Bz z = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockFluctuation L (M * K') k bE z) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ) →
      ∀ [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))] (εv ext : ℂ),
      ∀ φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
        φ = ((L : ℂ)⁻¹ • pairMap ((1 : Matrix ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
                    ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
                    ChamberDirac.terminalFieldMaps (coarseOperatorC
                    (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
                    ![6, 6 * √2, 6 * √2, 6] ρ
                    (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
                    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                    (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^
                          (k + 1) * (M * K') by ring) A' +
                        (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * (M * K'))) αχ))
                    (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^
                          (k + 1) * (M * K') by ring) A' +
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
                    (1 / (L : ℝ)))ᵀ
                    ((1 : Matrix ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))
                    ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)ᵀ *
                    ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
                    (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                    (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
                    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
                    (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^
                          (k + 1) * (M * K') by ring) A' +
                        (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * (M * K'))) αχ))
                    (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                      chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^
                          (k + 1) * (M * K') by ring) A' +
                        (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                          chamberSeamField (L ^ k * (L * (M * K'))) αχ)))ᵀ
                    (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun v ↦
                      (chamberBlockPhase L k (M * K') q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                        chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^
                            (k + 1) * (M * K') by ring) A' +
                          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                            chamberSeamField (L ^ k * (L * (M * K'))) αχ) v)⁻¹)
                    (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun v ↦
                      (chamberBlockPhase L k (M * K') q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                        chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^
                            (k + 1) * (M * K') by ring) A' +
                          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                            chamberSeamField (L ^ k * (L * (M * K'))) αχ) v)⁻¹)
                    (1 / (L : ℝ)))ᵀ) →
      (∀ z ∈ Set.univ.pi
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              Set.Icc (-p₀) p₀),
        (∀ i, ∀ X ∈ connectedPolymers (L * K'),
          ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
          X ∪ P.biUnion (Polymer.weakeningCells L) ∉ connectedPolymers (L * K') →
          interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
            (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K')))
              m₀
              chamberGammaFive
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
              (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
              (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
                (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
              (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2
                (fun X
                (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
                (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
                remainderFamily
                (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L)
                (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
                (fun X ζ ↦ ExteriorAlgebra.map
                (Function.ExtendByZero.linearMap ℂ ℂ
                (lexMap
                (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ)) X
                (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
                (localInteraction
                (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 0)
                (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
                (mₖ + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔) 0)
                i X) = 0)) →
      ∀ V : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
          WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)) 1,
        (∀ z ∈ Set.univ.pi
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              Set.Icc (-p₀) p₀),
          val _ 1 (V z) = chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            q α αχ (mₖ + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
            (connectedPolymers (L * K'))
            (remainderFamily
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔))
            (ζ.1 + chamberPhotonField L k (L * (M * K')) rfl
            (chamberBlockFluctuation L (M * K') k bE z)) ζ.2) →
      ∀ VT : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)) 1,
        val _ 1 VT = chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            q α αχ (mₖ + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
            (connectedPolymers (L * K'))
            (remainderFamily
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔)) ζ.1 ζ.2 →
      ∀ u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
        val _ 1 u = ExteriorAlgebra.map φ (val _ 1 VT) →
      ∀ Ψ : Finset (Fin 3 → ZMod (L * K')) → WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod
          (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1,
        (∀ X ∈ connectedPolymers (L * K'), val _ 1 (Ψ X) = ExteriorAlgebra.map (φ ∘ₗ pairMap
          (evalMatrix
            (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (chamberPairQuotient L k (L ^ k * M) q α B))
          (evalMatrix
            (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (chamberPairQuotient L k (L ^ k * M) q α (-B))))
          (chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K')) mₖ 𝓔 X ζ)) →
      WeightedEven.blockTransform 1 1 1
          (Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.gaussianReal 0 1)
          (Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            Set.Icc (-p₀) p₀)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^ (k + 1) *
                  (M * K') by ring) A' + (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun v ↦
            (chamberBlockPhase L k (M * K') q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
              chamberPhotonField L (k + 1) (M * K') (show L ^ k * (L * (M * K')) = L ^ (k + 1) *
                  (M * K') by ring) A' + (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ) v)⁻¹)
          ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
          (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
          (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
          (fun z ↦ inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K'))
                (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ εv (L * (M * K')) ext
            (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (linkPhaseC q (Bz z))
            (chamberSitePhase L k q (Bz z)) (V z)) =
        (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K'))
                  (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
              (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det)⁻¹ *
              Complex.exp (-(εv * ((L * (M * K') : ℕ) : ℂ) ^ 3) + ext) *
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
              (NormedSpace.exp (∑ X ∈ connectedPolymers (L * K'), Ψ X) * NormedSpace.exp u))) := by
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) := by
    have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have key : ((L : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (L : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    rw [key]
    have h125 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hL5' 3
    norm_num at h125 ⊢
    linarith
  obtain ⟨ē₀, hē₀, M₀, HA3⟩ :=
    exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_setIntegral
      (s := Fin 2 ⊕ Fin 2) isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul
      sum_smul_bondDirection_standard standardWeights_pos hρ L hL hL38 hε hε' hα0 hα1 bE
  have H7 := exists_chargeCeiling_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp_chamberStep
    hρ hρ1 L hL hL8 hε hε' hα0 hα1 bE
  refine fun κd hκ hLκ ↦ ((H7 κd hκ hLκ).and (eventually_chamberInverse_conditions hL hL5 M₀)).mono
    fun M hM ↦ ?_
  intro _
  obtain ⟨ē, hē⟩ := hM.1
  obtain ⟨hM9, hLM, hodd, h4L, hM₀⟩ := hM.2
  refine ⟨min ē₀ ē, lt_min hē₀ hē.1, fun q hq hqē ↦ ?_⟩
  intro k K' _ m₀ _ _ _ _ p₀ _ _ _ hK' hk hm0 hm1 hp₀ αχ mₖ 𝓔 h𝓔 hn hm A' hA' C' hC' ζ hζ μ hμ
    B hB Bz hBz _ εv ext φ hφ h𝒴 V hV VT hVT u hu Ψ hΨ
  subst hB hφ
  obtain rfl := funext hBz
  have hLk0 : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hμ0 : 0 ≤ μ := by
    rw [hμ]
    exact mul_nonneg hLk0.le hm0
  have hμ1 : μ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hm1 hLk0.le
    rw [Nat.cast_pow, mul_one_div_cancel hLk0.ne'] at h
    rw [hμ]
    exact h
  have hfo : Fact (∀ j, 0 < Sum.elim (fun _ ↦ (1 : ℝ))
      (1 : (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℝ)
      (ofLex j : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕
        (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))) :=
    ⟨fun j ↦ by cases ofLex j <;> simp⟩
  obtain ⟨Φ, hΦ, hBT⟩ := HA3 q hq (hqē.trans (min_le_left _ _)) M k K' (M * K') rfl hk hM9 hK'
    hLM hodd h4L hM₀ (by ring) (by ring) (by ring) μ hμ0 hμ1 αχ εv ext A' hA' C' hC'
    (Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.gaussianReal 0 1) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    (fun z ↦ (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
      (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
      chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE z)) V
  have H := hē.2 q hq (hqē.trans (min_le_right _ _)) m₀ p₀ hK' hk hm0 hm1 hp₀ αχ mₖ 𝓔 h𝓔 hn hm
    A' hA' C' hC' ζ hζ μ hμ _ rfl _ (fun _ ↦ rfl) (Pi.basisFun ℂ _) 1 _ h𝒴 V hV VT hVT u hu _ rfl
    Φ (fun z _ ↦ hΦ z) Ψ hΨ
  have hbox := (pi_gaussianReal_box_toReal_eq_exp_step (L := L) (κb := κb) (M * K')
    (Fact.out : 0 < p₀)).1
  have hμne : ((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K') ↦ ProbabilityTheory.gaussianReal 0 1)
      (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal ≠ 0 := by
    rw [hbox]
    exact (Real.exp_pos _).ne'
  rw [← H, smul_smul, mul_inv_cancel₀ hμne, one_smul]
  exact hBT

end FluctuationTransform

end AbelianGauge
