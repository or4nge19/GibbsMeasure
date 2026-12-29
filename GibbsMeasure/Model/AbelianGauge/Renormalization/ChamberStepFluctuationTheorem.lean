/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepFluctuationTransform
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationChain

/-!
# Route item B7 as theorems: the fluctuation factor and the block transformation of the step

QED3.tex 31a47c5 l.12807–12817 (with l.10733–10741) and l.10800–10838: the two parts of route
item B7 with the premise `h𝒴` of route step B2 discharged. Lane C9's route step B2 is a THEOREM
(`exists_chargeCeiling_chamberStep_eq_secondEvaluation_sum_chamberFiniteActivity`), so the two
reductions of `ChamberStepFluctuationFactor` and `ChamberStepFluctuationTransform` hold without
their premise. The statements are those of the reductions with the premise removed; the
reductions stay alongside.

* `exists_chargeCeiling_chamberStep_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp`:
  the fluctuation factor `∫ dμ_I(W) dμ̂_k(ζ) e^{R(Ψ^f)} = e^{I(Ψ^c)} Ξ_k^x`.
* `exists_chargeCeiling_chamberStep_blockTransform_inputDensityAt_eq_smul_exp_mul_exp`:
  the block transformation of the step at the extracted interactions with its fluctuation factor.

## References

* QED3.tex 31a47c5: l.10733–10741, l.10800–10838, l.12752–12817.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section FluctuationTheorem

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

open Classical in
/-- **Route item B7, the fluctuation factor of the step: a THEOREM.** Weaker than the print,
first: `k ≥ 1` only; the further ceiling `q^ε ≤ 1 - L^{-7/8+ε/2}` of route step B3 at the source
data is a READING of eq:rg-scaled-domain-inclusion (l.9540–9545); `w_W = 1`. QED3.tex 31a47c5
l.12807–12817 with l.10733–10741: at the data of thm:rgnl-current-step (FBM1's weights,
`0 < ρ ≤ 1`, odd `L ≥ 4^8`, the source phase frame, the site weight `η_k³/48`,
`𝒫_k = connectedPolymers (L K')`, the chain's leg weights) and for every decay rate `κ_d` of the
window fixed before `M` and the ceiling, every charge `0 < q ≤ ē`, `k ≥ 1`, `K' ≥ 13`,
`μ = L^k m₀ ∈ [0, 1]`, `p₀ ≤ q^{-ε/4}`, `α_χ`, `𝓔 ∈ K_k^{x,ℂ}(κ_d)` in `Ball_k^x(4)`,
`|m_k| ≤ 4 q^{3/4-8ε}`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`, the pair `ζ = (𝒜, 𝒞)` of
eq:rg-connection-scaling, the background `B = 𝒜 + 𝒞 + A_χ`, the box connections
`B(z) = 𝒜 + Sq_k z + 𝒞 + A_χ` and every insertion `φ` of the external generators (`Ψ^c` of the
step is an instance): the normalised box average of the field integral
`∫ dμ_I(W) σ_* exp(I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞) - ⟨Ψ̄, (D_k(B(z)) - D_k(B)) Ψ⟩)` (`σ` the
substitution of the step with its external part `inr ∘ φ`, `m' = m_k + m(𝓔)`, the exponential of
the weighted even algebra) is `exp(Σ_{X ∈ 𝒫_k} ev E_k^#(X; 𝒜, 𝒞)) · exp(φ_* I_k^x[m', 𝓔^r](𝒜, 𝒞))`
(`e^{I(Ψ^c)} Ξ_k^x` of the print). It is the reduction
`exists_chargeCeiling_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp_chamberStep` without its
premise `h𝒴`: the proof is the reduction's with lane C9's route step B2 theorem
`exists_chargeCeiling_chamberStep_eq_secondEvaluation_sum_chamberFiniteActivity` in place of its
reduction. The ceiling is the minimum of the ceiling of that theorem (itself the minimum of the
ceiling of its reduction and of its domain theorem) and of the ceiling of route step B3 at the
source data; the cube threshold of route step B2 is unchanged. GENERALISATION, not claims of the
print: every insertion `φ` and every basis and weights of the external generators; every
`ρ ∈ (0, 1]`. -/
theorem exists_chargeCeiling_chamberStep_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp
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
    exists_chargeCeiling_chamberStep_eq_secondEvaluation_sum_chamberFiniteActivity hρ L hL hL38 hε
      hε' hα0 hα1 bE
  have H3 := exists_chargeCeiling_inv_smul_setIntegral_eq_exp_sum_chamberActivityLogarithm_source
    hρ hρ1 L hL hL8 hα0 hα1 bE
  refine fun κd hκ hLκ ↦ ((H3 κd hκ hLκ).and (eventually_chamberInverse_conditions hL hL5 M₀)).mono
    fun M hM ↦ ?_
  intro _
  refine (hM.1 ε hε hε').elim fun ē hē ↦ ⟨min ē₀ ē, lt_min hē₀ hē.1, fun q hq hqē ↦ ?_⟩
  obtain ⟨hM9, hLM, hodd, h4L, hM₀⟩ := hM.2
  intro k K' _ m₀ _ _ _ _ p₀ _ _ _ hK' hk hm0 hm1 hp₀ αχ mₖ 𝓔 h𝓔 hn hm A' hA' C' hC' ζ hζ μ hμ
    B hB Bz hBz E' J' _ _ _ _ bo wo _ _ φ V hV VT hVT u hu Φc hΦc Φ hΦ Ψ hΨ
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
  exact smul_setIntegral_eq_mul_exp_of_forall (Pi.basisFun ℂ _) 1 (Pi.basisFun ℂ _)
    (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod
      bo).reindex toLex) (fun j ↦ Sum.elim (fun _ ↦ (1 : ℝ)) wo (ofLex j)) bo wo _ φ _
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) _ _ VT u hu Φ hΦ _ _
    fun x hx Φ' hΦ' ↦ hē.2 q hq (hqē.trans (min_le_right _ _)) m₀ p₀ hK' hk hm0 hm1 hp₀ αχ mₖ 𝓔
      h𝓔 hn hm A' hA' C' hC' ζ hζ bo wo φ φ 1 1 _ _ x (fun z hz ↦ by
        have e1 := hx z hz
        rw [map_add, hV z hz, WeightedEven.val_gaussianFormEven, hVT] at e1
        exact add_right_cancel (e1.trans (hB2 z hz))) Φ' hΦ' Ψ hΨ

open Classical in
/-- **Route item B7, the block transformation of the step with its fluctuation factor: a
THEOREM.** Weaker than the print, first: `k ≥ 1`; the interactions are the EXTRACTED ones
`I_k^x[m', 𝓔^r]` with `m' = m_k + m(𝓔)` (route step A1 relates them to the densities of the step;
that identification and the steps A2, A4–A6, B4–B6 of the insertion are not part of this
statement); the further ceiling of route step B3 at the source data (a READING of l.9540–9545);
`w_W = 1`. QED3.tex 31a47c5 l.10800–10838 with l.12807–12817: at the data of
thm:rgnl-current-step (as in
`exists_chargeCeiling_chamberStep_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp`), every
decay rate `κ_d` of the window fixed before `M` and the ceiling, every `ε^v`, `c` and the
insertion `φ = L⁻¹ (H_k^c)ᵀ ⊗ (H̄_k^c)ᵀ` of the external generators (the `Ψ^c` of the step, as
the ζ-assembly writes it): the block transformation of the densities
`𝓕(𝒜 + Sq_k z + 𝒞 + A_χ; I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞))` over the box with the unit Gaussian
measure is
`(det D_k(A_χ))⁻¹ e^{-ε^v (L N)³ + c} det K_k(𝒯) • (exp(-⟨Ψ̄', D_{k+1}(𝒯') Ψ'⟩) ·
(μ_I(Box) • (exp(Σ_{X ∈ 𝒫_k} ev E_k^#(X; 𝒜, 𝒞)) · exp(φ_* I_k^x[m', 𝓔^r](𝒜, 𝒞)))))`. It is the
reduction `exists_chargeCeiling_blockTransform_inputDensityAt_chamberStep_eq_smul_exp_mul_exp`
without its premise `h𝒴`, proved as that reduction with
`exists_chargeCeiling_chamberStep_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp` in place of
the fluctuation-factor reduction; the ceiling is the minimum of the ceiling of the ζ-assembly
(route step A3) and of that theorem's. -/
theorem exists_chargeCeiling_chamberStep_blockTransform_inputDensityAt_eq_smul_exp_mul_exp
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
  have H7 := exists_chargeCeiling_chamberStep_inv_smul_setIntegral_berezinPartial_eq_exp_mul_exp
    hρ hρ1 L hL hL8 hε hε' hα0 hα1 bE
  refine fun κd hκ hLκ ↦ ((H7 κd hκ hLκ).and (eventually_chamberInverse_conditions hL hL5 M₀)).mono
    fun M hM ↦ ?_
  intro _
  obtain ⟨ē, hē⟩ := hM.1
  obtain ⟨hM9, hLM, hodd, h4L, hM₀⟩ := hM.2
  refine ⟨min ē₀ ē, lt_min hē₀ hē.1, fun q hq hqē ↦ ?_⟩
  intro k K' _ m₀ _ _ _ _ p₀ _ _ _ hK' hk hm0 hm1 hp₀ αχ mₖ 𝓔 h𝓔 hn hm A' hA' C' hC' ζ hζ μ hμ
    B hB Bz hBz _ εv ext φ hφ V hV VT hVT u hu Ψ hΨ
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
    A' hA' C' hC' ζ hζ μ hμ _ rfl _ (fun _ ↦ rfl) (Pi.basisFun ℂ _) 1 _ V hV VT hVT u hu _ rfl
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

end FluctuationTheorem

end AbelianGauge
