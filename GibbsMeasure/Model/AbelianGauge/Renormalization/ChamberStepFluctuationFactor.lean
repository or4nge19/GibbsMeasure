/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepLogIdentitySource
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationEquation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverse
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezinExp

/-!
# Route item B7, first part: the fluctuation factor of the step

QED3.tex 31a47c5 l.12807–12817, in the proof of thm:rgnl-current-step: the exponent of the
fluctuation integral splits as `R(Ψ^f) = I(Ψ^c) + V_k^x` (route step B2,
`exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep`, lane C9), so
`∫ dμ_I(W) dμ̂_k(ζ) e^{R(Ψ^f)} = e^{I(Ψ^c)} Ξ_k^x` with
`Ξ_k^x = exp{Σ_X ev E_k^#(m, 𝓔)(X; 𝒜, 𝒞)}` (route step B3 at the source data,
`exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm_source`). This file
composes the two at the data of the step: it is the compiled check that the finite activities of
route step B2 are literally the term of route step B3.

* `exists_chargeCeiling_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp_chamberStep`:
  a REDUCTION on the owed premise `h𝒴` of route step B2 (label L6).

## References

* QED3.tex 31a47c5: l.12752–12817, l.10733–10741.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section FluctuationFactor

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

open Classical in
/-- **Route item B7, the fluctuation factor of the step: a REDUCTION on `h𝒴`** (the one owed
premise of route step B2, label L6: the component restriction of the first localization,
prop:rgnl-finite-locality l.11593, at every box point; NOT proved here: it is discharged inside
lane C9's theorem `exists_chargeCeiling_chamberStep_eq_secondEvaluation_sum_chamberFiniteActivity`,
and this statement without it is the theorem
`exists_chargeCeiling_chamberStep_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp` of
`ChamberStepFluctuationTheorem`). Weaker than the print,
first: a REDUCTION on `h𝒴`; `k ≥ 1` only. QED3.tex 31a47c5 l.12807–12817 with l.10733–10741: at
the data of thm:rgnl-current-step (FBM1's weights, `0 < ρ ≤ 1`, odd `L ≥ 4^8`, the source phase
frame, the site weight `η_k³/48`, `𝒫_k = connectedPolymers (L K')`, `w_W = 1`, the chain's leg
weights) and for every decay rate `κ_d` of the window fixed before `M` and the ceiling, every
charge `0 < q ≤ ē`, `k ≥ 1`, `K' ≥ 13`, `μ = L^k m₀ ∈ [0, 1]`, `p₀ ≤ q^{-ε/4}`, `α_χ`,
`𝓔 ∈ K_k^{x,ℂ}(κ_d)` in `Ball_k^x(4)`, `|m_k| ≤ 4 q^{3/4-8ε}`, `A' ∈ Dom_{k+1}`,
`𝒞' ∈ 𝔛_{k+1}`, the pair `ζ = (𝒜, 𝒞)` of eq:rg-connection-scaling, the background
`B = 𝒜 + 𝒞 + A_χ`, the box connections `B(z) = 𝒜 + Sq_k z + 𝒞 + A_χ`, and every insertion
`φ` of the external generators (`Ψ^c` of the step is an instance): PROVIDED `h𝒴` holds at every
box point, the normalised box average of the field integral
`∫ dμ_I(W) σ_* exp(I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞) - ⟨Ψ̄, (D_k(B(z)) - D_k(B)) Ψ⟩)` (`σ` the
substitution of the step with its external part `inr ∘ φ`, `m' = m_k + m(𝓔)`, the exponential of
the weighted even algebra) is `exp(Σ_{X ∈ 𝒫_k} ev E_k^#(X; 𝒜, 𝒞)) · exp(φ_* I_k^x[m', 𝓔^r](𝒜, 𝒞))`
(`e^{I(Ψ^c)} Ξ_k^x` of the print). Its proof composes route step B2 (lane C9; it supplies
`val x = ev Σ F` at the box points) with route step B3 at the source data: the finite activities
of B2 at `m' = m_k + m(𝓔)` are literally the term of B3 (`chamberFiniteActivity` with the source
frame, `η_k³/48`, the remainder at `(ζ'.1 - A_χ, ζ'.2)`, the local interaction, `𝒫_k` and the
pair `(𝒜 + A_χ, 𝒞)`). GENERALISATION, not claims of the print: every insertion `φ` and every
basis and weights of the external generators; every `ρ ∈ (0, 1]`. -/
theorem exists_chargeCeiling_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp_chamberStep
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
      ∀ {E' J' : Type*} [AddCommGroup E'] [Module ℂ E'] [Fintype J'] [LinearOrder J']
          (bo : Module.Basis J' ℂ E') (wo : J' → ℝ) [Fact (∀ j, 0 < wo j)]
          [Fact (∀ j, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) wo
            (ofLex j : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ J'))]
          (φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E'),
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
      ∀ u : WeightedEven bo wo, val bo wo u = ExteriorAlgebra.map φ (val _ 1 VT) →
      ∀ Φc : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E',
        Φc = LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E' ∘ₗ
          φ →
      ∀ Φ : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
          WeightedEven bo wo,
        (∀ z ∈ Set.univ.pi
            (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
              Set.Icc (-p₀) p₀),
          val bo wo (Φ z) = berezinPartial
            (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (ExteriorAlgebra.map
              (LinearMap.inl ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E')
              (IsNilpotent.exp (gaussianForm (1 : Matrix ((Fin 3 → ZMod (L * (M * K'))) ×
                (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))) *
            ExteriorAlgebra.map ((LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
              (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
                ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
                (chamberSitePhase L k q B))
              (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
                (chamberBlockPhase L k (M * K') q B))
              (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
                (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φc :
              (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
                (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E'))
              (val _ 1 (NormedSpace.exp (V z + WeightedEven.gaussianFormEven 1
                (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
                  ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (Bz z))
                  (chamberSitePhase L k q (Bz z)) -
                coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ
                  (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
                  ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
                  (chamberSitePhase L k q B))))))) →
      ∀ Ψ : Finset (Fin 3 → ZMod (L * K')) → WeightedEven bo wo,
        (∀ X ∈ connectedPolymers (L * K'), val bo wo (Ψ X) = ExteriorAlgebra.map (φ ∘ₗ pairMap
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
        ((Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal⁻¹ •
          ∫ z in Set.univ.pi
              (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
                Set.Icc (-p₀) p₀),
            Φ z ∂(Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1) =
          NormedSpace.exp (∑ X ∈ connectedPolymers (L * K'), Ψ X) * NormedSpace.exp u := by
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
  obtain ⟨ē₀, hē₀, M₀, H2⟩ :=
    exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep hρ L hL hL38 hε
      hε' hα0 hα1 bE
  have H3 := exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm_source
    hρ hρ1 L hL hL8 hα0 hα1 bE
  refine fun κd hκ hLκ ↦ ((H3 κd hκ hLκ).and (eventually_chamberInverse_conditions hL hL5 M₀)).mono
    fun M hM ↦ ?_
  intro _
  refine (hM.1 ε hε hε').elim fun ē hē ↦ ⟨min ē₀ ē, lt_min hē₀ hē.1, fun q hq hqē ↦ ?_⟩
  obtain ⟨hM9, hLM, hodd, h4L, hM₀⟩ := hM.2
  intro k K' _ m₀ _ _ _ _ p₀ _ _ _ hK' hk hm0 hm1 hp₀ αχ mₖ 𝓔 h𝓔 hn hm A' hA' C' hC' ζ hζ μ hμ
    B hB Bz hBz E' J' _ _ _ _ bo wo _ _ φ h𝒴 V hV VT hVT u hu Φc hΦc Φ hΦ Ψ hΨ
  subst hΦc
  have hLk0 : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hμ0 : 0 ≤ μ := by
    rw [hμ]
    exact mul_nonneg hLk0.le hm0
  have hμ1 : μ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hm1 hLk0.le
    rw [Nat.cast_pow, mul_one_div_cancel hLk0.ne'] at h
    rw [hμ]
    exact h
  have hB2 := fun z (hz : z ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀) ↦
    H2 q hq (hqē.trans (min_le_left _ _)) M k K' hk hM9 hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀
      hμ hμ0 hμ1 αχ B hB ζ hζ p₀ hp₀ z hz (Bz z) (hBz z) κd 𝓔 h𝓔
      (mₖ + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔) E'
      (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) E' ∘ₗ φ)
      (h𝒴 z hz)
  exact smul_setIntegral_eq_mul_exp_of_forall (Pi.basisFun ℂ _) 1 (Pi.basisFun ℂ _)
    (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod
      bo).reindex toLex) (fun j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) wo (ofLex j)) bo wo _ φ _
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) _ _ VT u hu Φ hΦ _ _
    fun x hx Φ' hΦ' ↦ hē.2 q hq (hqē.trans (min_le_right _ _)) m₀ p₀ hK' hk hm0 hm1 hp₀ αχ mₖ 𝓔
      h𝓔 hn hm A' hA' C' hC' ζ hζ bo wo φ φ 1 1 _ _ x (fun z hz ↦ by
        have e1 := hx z hz
        rw [map_add, hV z hz, WeightedEven.val_gaussianFormEven, hVT] at e1
        exact add_right_cancel (e1.trans (hB2 z hz))) Φ' hΦ' Ψ hΨ

end FluctuationFactor

end AbelianGauge
