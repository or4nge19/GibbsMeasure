/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepEvaluation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepReblock
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDensityScaling

/-!
# The interaction of the output density at the step activity (a frame in `E^d` and `E^♯`)

QED3.tex 31a47c5 l.12826–12836 with l.10859–10866, in the proof of thm:rgnl-current-step: the
evaluated interaction of the level-`k + 1` density at the outgoing activity
`𝓔⁺ = 𝓛((R𝓔)^nat + δE^det + E^♯)` and the outgoing mass `L m'` is the scalar
`Σ_X δE^det(X; ζ_L)`, plus the substituted evaluations `Ψ^c ev_k E^♯(X; ζ_L)` of the logarithm,
plus the substituted interaction `I_k^x[m', 𝓔^r](ζ_L; Ψ^c)`: route steps B6a (the reblocked sum),
B5 (the adjustment changes no inserted value), B6c (`Ψ^c ∘ ev_k = ev' ∘ S_L`) and A4 (`m⁺ = L m'`).

* `map_neg_smul_add_map_sum_eq_of_comp_eq`: the exterior-algebra identity behind it.
* `exists_chargeCeiling_chamberStepInteraction_stepActivity_eq_add_sum_add_map`: a FRAME theorem in
  the determinant family `E^d` and the logarithm family `E^♯` (coordinator ruling 35 item 4 (a));
  no premise.

## References

* QED3.tex 31a47c5: l.10839–10866, l.12752–12836.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section StepInsertion

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The exterior-algebra identity of the insertion** (QED3.tex 31a47c5 l.12826–12836): if
`φ ∘ ev = ev' ∘ S`, `S_*(m D) = m' D'` and the evaluated images of `Rn X` and `R X` agree on `𝒳`,
then `ev'_*(-m' D' + S_* Σ_X (Rn X + δ X + E X)) = Σ_X δ X + Σ_X (φ ∘ ev)_* E X +
φ_* ev_*(-m D + Σ_X R X)`. -/
theorem map_neg_smul_add_map_sum_eq_of_comp_eq {ι G G' J₀ J : Type*} [AddCommGroup G]
    [Module ℂ G] [AddCommGroup G'] [Module ℂ G'] [AddCommGroup J₀] [Module ℂ J₀]
    [AddCommGroup J] [Module ℂ J] (𝒳 : Finset ι) {ev : G →ₗ[ℂ] J₀} {φ : J₀ →ₗ[ℂ] J}
    {ev' : G' →ₗ[ℂ] J} {S : G →ₗ[ℂ] G'} (h : φ ∘ₗ ev = ev' ∘ₗ S) {m m' : ℂ}
    {D : ExteriorAlgebra ℂ G} {D' : ExteriorAlgebra ℂ G'}
    (hD : ExteriorAlgebra.map S (m • D) = m' • D') {R Rn E : ι → ExteriorAlgebra ℂ G}
    {δ : ι → ℂ}
    (hR : ∀ X ∈ 𝒳, ExteriorAlgebra.map ev' (ExteriorAlgebra.map S (Rn X)) =
      ExteriorAlgebra.map ev' (ExteriorAlgebra.map S (R X))) :
    ExteriorAlgebra.map ev' (-(m' • D') + ExteriorAlgebra.map S
        (∑ X ∈ 𝒳, (Rn X + algebraMap ℂ (ExteriorAlgebra ℂ G) (δ X) + E X))) =
      algebraMap ℂ (ExteriorAlgebra ℂ J) (∑ X ∈ 𝒳, δ X) +
        ∑ X ∈ 𝒳, ExteriorAlgebra.map (φ ∘ₗ ev) (E X) +
        ExteriorAlgebra.map φ (ExteriorAlgebra.map ev (-(m • D) + ∑ X ∈ 𝒳, R X)) := by
  have hc : ∀ x, ExteriorAlgebra.map (φ ∘ₗ ev) x =
      ExteriorAlgebra.map ev' (ExteriorAlgebra.map S x) := fun x ↦ by
    rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  rw [← AlgHom.comp_apply (ExteriorAlgebra.map φ), ExteriorAlgebra.map_comp_map]
  simp only [hc, map_add, map_neg, hD, map_sum, AlgHom.commutes, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hR]
  abel

/-- **The evaluated interaction of the output density at the step activity: a FRAME theorem in
the determinant family `E^d` and the logarithm family `E^♯`** (coordinator ruling 35 item 4 (a);
not a statement of the print, and no premise: every family `E^d`, `E^♯`, every incoming family
`G`, mass `m'` and selector `P` of the pair part). Weaker than the print, first: `k ≥ 1`; the
antiperiodic character only. QED3.tex 31a47c5 l.12826–12836 with l.10859–10866: in the box frame
of route step B6c
(`exists_chargeCeiling_inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep`,
whose ceiling and cube threshold are the ones here), for `B = 𝒯 + A_χ` and the scaled pair
`ζ_L = (𝒜'_L, 𝒞'_L)` of `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`: the level-`k + 1` evaluated
interaction `I_{k+1}^x[L m', 𝓔⁺](H_{k+1}^ph A', 𝒞')` at the outgoing activity
`𝓔⁺ = stepActivity … E^d E^♯ G` (classes `X̄^L`, block scaling `S_L`, connection scaling,
small polymers, extraction signs, chain images of lane C9) is
`Σ_X δE^det(X; ζ_L) + Σ_X (Ψ^c ∘ ev_k)_* E^♯(X; ζ_L) + Ψ^c_* I_k^x[m', R G](ζ_L)`, with
`Ψ^c = L⁻¹ (H_k^c)ᵀ ⊗ (H̄_k^c)ᵀ` the means of the step and `ev_k` the level-`k` evaluation at
`B`. Route steps used: B6a (`sum_stepActivity_connectedPolymers`), B5
(`map_adjustFamily_chamberChainImg_chamberStep`), B6c (closed, above) and A4
(`map_chamberLegScaling_diagBilin` at the site measures `η_k³/48`, `η_{k+1}³/48`). -/
theorem exists_chargeCeiling_chamberStepInteraction_stepActivity_eq_add_sum_add_map {ρ : ℝ}
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ, (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
        (P : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) →
          Prop) [DecidablePred P] (m' : ℂ)
        (Ed : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
        (Esharp G : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ))
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
            (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ →
      chamberStepInteraction ρ (L * μ) L (k + 1) (M * K') (L * L ^ k * M)
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring)
          (fun x ↦ cubeIndex (L * L ^ k * M) K' x.1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) ((L : ℂ) * m') (connectedPolymers K')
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
          Ed Esharp G)
          (chamberPhotonField L (k + 1) (M * K')
            (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A') C' =
        algebraMap ℂ (ExteriorAlgebra ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
            (∑ X ∈ connectedPolymers (L * K'), determinantShift Ed X
            (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
              (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C'))) +
          ∑ X ∈ connectedPolymers (L * K'), ExteriorAlgebra.map (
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
              (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C'))) +
          ExteriorAlgebra.map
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
              (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ m' (connectedPolymers (L * K'))
              (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
                  cubeIndex (L ^ k * M) (L * K') x.1)
                (fun a ↦ (toLex (Sum.inl a, 0) :
                  ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
                (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers (L * K') L)
                (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0 G)
              (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
              (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).1
              (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
              (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).2) := by
  have hγ : ∀ μ, (chamberGamma μ).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  obtain ⟨ē, hē, M₀, H6⟩ :=
    exists_chargeCeiling_inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep
      hγ (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard
      standardWeights_pos hρ L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē, hē, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ A' hA' C' hC' αχ hχ μ hμ0
    hμ1 _ _ _ _ P _ m' Ed Esharp G B hB ↦ ?_⟩
  have hsc : L ^ k * M ≤ L * L ^ k * M := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (NeZero.pos L)
  have key := H6 q hq hqē M k K' hk hM hK' hLM hodd h4 hM₀ A' hA' C' hC' αχ μ hμ0 hμ1
    (L ^ k * M) (L * L ^ k * M) (by ring) hsc (by ring) (by ring) B hB _ rfl
  have hlin := (LinearMap.cancel_left LinearMap.inr_injective).1
    ((LinearMap.comp_assoc _ _ _).symm.trans key)
  have hBζ : (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
        (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).1 +
      (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
        (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).2 +
      chamberSeamField (L ^ k * (L * (M * K'))) αχ = B :=
    (congrArg (fun x ↦ x + (connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M *
        K')
        (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C')).2 +
      chamberSeamField (L ^ k * (L * (M * K'))) αχ)
      (connectionScale_chamberPhotonField_fst L k (M * K') _ _ A' C')).trans hB.symm
  have hνk : ∀ j : ℕ, (((L ^ j : ℕ) : ℝ)⁻¹ ^ 3 / 48) * (48 * ((L ^ j * M : ℕ) : ℝ) ^ 3) =
      (M : ℝ) ^ 3 := fun j ↦ by
    have hLj : ((L ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero j (NeZero.ne L))
    rw [Nat.cast_mul]
    field_simp
  have hν := chamberSiteMeasure_eq_pow_mul (NeZero.ne L) (NeZero.ne M) (hνk k) (hνk (k + 1))
  simp only [chamberStepInteraction, stepInteraction, hBζ]
  rw [sum_stepActivity_connectedPolymers]
  exact map_neg_smul_add_map_sum_eq_of_comp_eq _ hlin
    (by rw [map_smul, map_chamberLegScaling_diagBilin _ _
      (Nat.cast_pos.2 (NeZero.pos L) : (0 : ℝ) < L) α hν 1
      (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (fun x : ChamberSite (L * L ^ k * (M * K')) ↦ cubeIndex (L * L ^ k * M) K' x.1),
      Complex.ofReal_natCast, smul_smul, mul_comm m'])
    (fun X hX ↦ map_adjustFamily_chamberChainImg_chamberStep L k M K' hK' _ _ α hχ P _ hX
      (chamberPhotonField L (k + 1) (M * K')
        (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A') C')

end StepInsertion

end AbelianGauge
