/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivityLogarithmAgreement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeSucc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership

/-!
# The logarithm entry of the step comparison at the data of the flow

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13283–13288 with l.13294–13300 ("The
outgoing connection pair scales into `R̃_k^- × 𝔛_k` by eq:rg-scaled-domain-inclusion; scaling
and pullback commute"): the entry (L) of `chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat` at the
data of the two flows of thm:rgfl-common-pair (l.13779–13789): the top torus's own flow on the
side `T + 1` and the flow at the projected photon family on the side `T`.

* `agreeOnFlat_chamberActivityLogarithmOf_projected_connectionScale`: the agreement of
  `agreeOnFlat_chamberActivityLogarithmOf_projected` on the scaled outgoing connection domains
  and at the generator weights `legWeight`, with the photon bound asked of the top torus's own
  family only: the scaled domains lie in `R̃_k^- × 𝔛_k` (`connectionScale_mem_splitGaugeDomain`),
  the weights `legWeight` depend on the kind of the generator only, and the bound of the projected
  family descends from the top one (`weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily`,
  `IsLocallyRegular.of_comp_torusReduce`).
* `exists_chargeCeiling_agreeOnFlat_chamberActivityLogarithmOf_chamberFlowProjectedFamily`:
  below one charge ceiling, at every level `j + 1 ≥ 1` of the two flows with non-degenerate level
  data and every two members of the pair spaces that agree on flat polymers, the premise (L) of
  the step comparison, in its own words.

NARROWER THAN THE PRINT: the photon family only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac AffineSignedPerm MeasureTheory
  EuclideanSpace Localization SimpleGraph Metric Filter
open scoped Kronecker NNReal

namespace AbelianGauge

open Extraction OddCover Polymer

/-- HYPOTHESES, said first, each with its line of the print (QED3.tex 31a47c5): `h𝓔₁`, `h𝓔₂`,
`hagree`, `hmass` as in `agreeOnFlat_chamberActivityLogarithmOf_projected`; `hZ₂`, the top
torus's own photon family is locally regular at every box point with coordinates in `{0, 1}`
(l.13256–13258 with l.11293–11297); the charge conditions `e ≤ 1`, `e^{1/4} + e^ε ≤ 1`,
`1 ≤ r₁(e, ε)` and `e^ε ≤ 1 - L^{-7/8+ε/2}` (eq:rg-scaled-domain-inclusion); the window of the
comparison with `13 ≤ K', K''`.
**The logarithms at the activity legs of the two tori agree on flat polymers on the scaled
outgoing connection domains, at the generator weights `legWeight`** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13283–13288 with l.13298–13300): the conclusion of
`agreeOnFlat_chamberActivityLogarithmOf_projected` on the images under `connectionScale` of the
connection domains of level `k + 1` at the charge `L^{1/2} e`, with the photon bound of the
projected family, the agreement of the weights and the domain inclusions discharged. NARROWER
THAN THE PRINT: the photon family only. -/
theorem agreeOnFlat_chamberActivityLogarithmOf_projected_connectionScale (w : Fin 4 → ℝ)
    (ρ : ℝ) {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (h : K' ∣ K'')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K''))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K''))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hL3 : 3 ≤ L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (hLM : L ∣ M)
    (h3 : 3 * M + L ≤ L * (M * K')) (h4 : 4 * L < M) (hK'13 : 13 ≤ K') (hK''13 : 13 ≤ K'')
    (hR : 2 * (L * L ^ k) ≤ L ^ k * M) (hkd : L * L ^ k ∣ L ^ k * M)
    (hodd : Odd (L ^ k * M / (L * L ^ k))) (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (m : ℝ) {e ε θ κ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ)
    (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2)) (ν' : ℝ) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (w₃ h₁ h₂ : ℝ)
    [Fact (∀ g, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K'))) w₃ h₁ h₂ g)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K'))) w₃ h₁ h₂)
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [Fact (∀ g, 0 < legWeight (N := L ^ k * (L * (M * K''))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K''))) w₃ h₁ h₂ g)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) (legWeight (N := L ^ k * (L * (M * K'')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K''))) w₃ h₁ h₂)
      (ofLex g : (((Fin 3 → ZMod (L * (M * K''))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (mₖ : ℂ)
    {𝓔₁ : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    {𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K''))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔₁ : 𝓔₁ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ ((L : ℝ) * M))
    (h𝓔₂ : 𝓔₂ ∈ chamberActivitySpace (L ^ k) (L * (M * K'')) M (L * K'') e ε θ κ
      ((L : ℝ) * M))
    {r : ℕ} (hr : 2 * L + 4 ≤ r) (hagree : AgreeOnFlat (L ^ k * M) r 𝓔₂ 𝓔₁)
    (hmass : chamberMassExtraction L k M K'' ν' 𝓔₂ = chamberMassExtraction L k M K' ν' 𝓔₁)
    (hZ₂ : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K''),
        Set.Icc (-p₀) p₀) (σ' : (Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ),
      (∀ c, σ' c = 0 ∨ σ' c = 1) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        ((weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE fun c ↦ (z c : ℝ)) σ')) :
    AgreeOnFlat (L ^ k * M) r
      (fun X (ζ : connectionScale L (L ^ k) (M * K'') ''
          connectionDomain (ι := Fin 3) (L * L ^ k) (M * K'') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) ↦
        chamberActivityLogarithmOf w ρ L α M k K''
          (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) m e
          (fun _ ↦ Real.pi / e) ν' (connectedPolymers (L * K'')) p₀ wW (legWeight w₃ h₁ h₂)
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'')))
          (connectedPolymers (L * K'')) (connectedPolymers (L * K'')) mₖ 𝓔₂ X ζ.1)
      (fun X (ζ : connectionScale L (L ^ k) (M * K') ''
          connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) ↦
        chamberActivityLogarithmOf w ρ L α M k K'
          (projectedFluctuationFamily hL h
            (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)) m e
          (fun _ ↦ Real.pi / e) ν' (connectedPolymers (L * K')) p₀ wW (legWeight w₃ h₁ h₂)
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) mₖ 𝓔₁ X ζ.1) := by
  have hL1 : 1 < L := by omega
  have hsc₁ := chamberScale_conditions (L := L) (M := M) hL3 NeZero.one_le hK'13
  have hsc₂ := chamberScale_conditions (L := L) (M := M) hL3 NeZero.one_le hK''13
  have hZ₁gen : ∀ z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ c, |z₁ c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ,
      (∀ c, σ' c = 0 ∨ σ' c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2)
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁ σ') :=
    fun z₁ hz₁ σ' hσ' ↦ by
    have hbox : ∀ Υ, z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) ∈ Set.Icc (-p₀) p₀ :=
      fun Υ ↦ Set.mem_Icc.2 (abs_le.1 (hz₁ _))
    have hreg : IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE
          (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
          (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
            (torusReduce (Fin 3) h) t))) :=
      hZ₂ (fun Υ ↦ ⟨_, hbox Υ⟩) _ (fun c ↦ hσ' _)
    rw [weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily hL hM hK'' h bE z₁ σ']
      at hreg
    exact IsLocallyRegular.of_comp_torusReduce _ hreg
  have hZ₁box : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ),
      (∀ c, σ' c = 0 ∨ σ' c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (e ^ (-ε / 2) / 2)
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) (fun c ↦ (z c : ℝ)) σ') :=
    fun z σ' hσ' ↦ hZ₁gen (fun c ↦ (z c : ℝ))
      (fun c ↦ abs_le.2 (Set.mem_Icc.1 (z c).2)) σ' hσ'
  have hw : ∀ (Bu B : Finset (Fin 3 → ℤ))
      (hB₁ : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
      (hB₂ : Set.InjOn (latticeProj (L ^ k * (L * (M * K'')))) (B : Set (Fin 3 → ℤ)))
      (g : CoverFirstLeg Bu B (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2),
      legWeight (N := L ^ k * (L * (M * K''))) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2)
          (B₁ := Fin 3 → ZMod (L * (M * K''))) w₃ h₁ h₂
          (lexMap (coverFirstLegProj (L * (M * K'')) hB₂) g) =
        legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2)
          (B₁ := Fin 3 → ZMod (L * (M * K'))) w₃ h₁ h₂
          (lexMap (coverFirstLegProj (L * (M * K')) hB₁) g) := by
    intro Bu B hB₁ hB₂ g
    obtain ⟨x, b, rfl⟩ : ∃ x b, g = toLex (x, b) := ⟨(ofLex g).1, (ofLex g).2, rfl⟩
    rcases x with _ | (_ | _) <;> rfl
  refine agreeOnFlat_chamberActivityLogarithmOf_projected w ρ h hL hL1 hk hM hK'' hLM h3 h4
    (by omega) (by omega) hR hkd hodd α bE m he he1 hε hsmall hr₁ ν' p₀ wW
    (legWeight w₃ h₁ h₂) (legWeight w₃ h₁ h₂) hw mₖ h𝓔₁ h𝓔₂ hr hagree hmass hZ₁box hZ₂ ?_ ?_
  · rintro ζ ⟨ζ', hζ', rfl⟩
    exact Set.mem_prod.2 (connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k)
      (N' := M * K'') (M := M) hL1 he hε1 hθ (NeZero.pos M) (by positivity) hsc₂.1 hsc₂.2 hc
      hζ')
  · rintro ζ ⟨ζ', hζ', rfl⟩
    exact Set.mem_prod.2 (connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k)
      (N' := M * K') (M := M) hL1 he hε1 hθ (NeZero.pos M) (by positivity) hsc₁.1 hsc₁.2 hc
      hζ')

open Classical in
/-- FRAME, said first: for every `p₀` an existential charge ceiling `ē`, asked of the charge
`e_k = exp(-v̂_{K-k})` of the level `k = j + 1` (that of
`exists_chargeCeiling_domainPremises_chamberScaledCorrection` at `θ = α` and of the box radius
`v̂^{p₀} ≤ e_k^{-ε/4}`); odd `L ≥ 13`, `0 ≤ α < 1`, `0 < ε ≤ 1/200`, `m ≥ 2`; the non-degenerate
level data on both sides.
**Entry (L) of the step comparison at the levels `k = j + 1 ≥ 1`, at the data of the two flows**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13283–13288, at the induction step of
thm:rgfl-common-pair l.13779–13789): for the top torus's own photon family on the side `T + 1`
and the flow's projected family `chamberFlowProjectedFamily` on the side `T`, every real mass
`μ` and every two members `𝓔`, `𝓖` of the pair spaces of level `j + 1` that agree on flat
polymers (`chamberFlowPairAgree`), the logarithms at the activity legs
`chamberActivityLogarithmOf` at `(μ, 𝓔)` and `(μ, 𝓖)` agree on flat polymers at the scaled
connections of the outgoing domains: the premise (L) of
`chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat` at `T := T + 1`, `S := T`, in its own words
(the statement is sliced from that premise by the lane's generator). No ball condition and no
membership of the outgoing step is asked. Proof:
`agreeOnFlat_chamberActivityLogarithmOf_projected_connectionScale` at `M = L^m`,
`K' = K'_{j+1}(T)`, `K'' = K'_{j+1}(T + 1)`: the sides are odd powers of `L`, at least `13 L`
(`thirteen_mul_le_chamberFlowSide`), and divide; the members of the pair spaces are members of
the activity spaces; the extracted masses agree
(`chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq`,
`chamberFlowPairMassExtraction_eq_of_massCoeff_eq`); the charge conditions and the photon bound
of the top family at every box point hold below the ceiling. NARROWER THAN THE PRINT: the photon
family only. -/
theorem exists_chargeCeiling_agreeOnFlat_chamberActivityLogarithmOf_chamberFlowProjectedFamily
    (ρ : ℝ) (L : ℕ) [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {ε : ℝ} (hε : 0 < ε)
    (hεbar : ε ≤ 1 / 200)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] :
    ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧ ∀ m : ℕ, 2 ≤ m → ∀ (T K : ℕ) (vK κ mbar : ℝ) (j : ℕ),
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē →
      ∀ (μ : ℝ) (E : chamberFlowPairSpace L m (T + 1) K vK ε α κ (j + 1))
        (G : chamberFlowPairSpace L m T K vK ε α κ (j + 1)),
      chamberFlowPairAgree L m (T + 1) T K vK ε α κ (j + 1) E G →
      ∀ (h₁ : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
          m + 2 ≤ T + 1 + (K - (j + 1 + 1)))
        (_ : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
          m + 2 ≤ T + (K - (j + 1 + 1))),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h₁.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h₁.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI lT : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m (T + 1) K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI l'T : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI lS : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI l'S : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩;
      AgreeOnFlat (L ^ (j + 1) * L ^ m) (14 * (2 * L + 1))
        (fun X (ζ : connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m (T + 1) K (j + 1))
            ''
            connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m (T + 1) K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 3 * ε))) ↦
          chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
          (chamberFlowSide L m (T + 1) K (j + 1))
          (weakenedBasisFluctuation (L ^ (j + 1)) L (L ^ m)
            (L * chamberFlowSide L m (T + 1) K (j + 1)) (L ^ m)
            (chamberFlowSide L m (T + 1) K (j + 1)) (j + 1) bE) (depthMass L mbar K)
          (Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (connectedPolymers (L * chamberFlowSide L m (T + 1) K (j + 1)))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
              Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L (j + 1)
            (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1))))
          (connectedPolymers (L * chamberFlowSide L m (T + 1) K (j + 1)))
          (connectedPolymers (L * chamberFlowSide L m (T + 1) K (j + 1))) (μ : ℂ) E.1.1 X ζ.1)
        (fun X (ζ : connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1)) ''
            connectionDomain (ι := Fin 3) (L * L ^ (j + 1))
            (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) *
              Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
              (-1 + 3 * ε))) ↦
          chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
          (chamberFlowSide L m T K (j + 1))
          (chamberFlowProjectedFamily L hL m T K bE (j + 1)) (depthMass L mbar K)
          (Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
              Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (μ : ℂ) G.1.1 X ζ.1) := by
  intro p0
  obtain ⟨ē₁, hē₁, hall⟩ := exists_chargeCeiling_domainPremises_chamberScaledCorrection hα0 hα1
    L hL (by omega : 3 ≤ L) bE hε hεbar
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_rpow_le_exp_neg_rpow p0 hε
  refine ⟨min ē₁ ē₃, lt_min hē₁ hē₃, fun m hm2 T K vK κ mbar j hq μ E G hagree h₁ h₂ ↦ ?_⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hch := hall _ he (hq.trans (min_le_left _ _))
  have hLpos : 0 < L := by omega
  have h13T := thirteen_mul_le_chamberFlowSide (m := m) (T := T) hL13 h₂.2.2.1 h₂.2.2.2
  have h13T' := thirteen_mul_le_chamberFlowSide (m := m) (T := T + 1) hL13 h₁.2.2.1 h₁.2.2.2
  have hsq : L * L ≤ L ^ m := by
    rw [← sq]
    exact Nat.pow_le_pow_right hLpos hm2
  have hLm : L ≤ L ^ m := Nat.le_self_pow (by omega) L
  have h13L : 13 * L ≤ L * L := Nat.mul_le_mul_right L hL13
  have h4 : 4 * L < L ^ m := by linarith
  have h9 : 9 ≤ L ^ m := le_trans (by omega) hLm
  have hK'13 : 13 ≤ chamberFlowSide L m T K (j + 1) :=
    le_trans (Nat.le_mul_of_pos_right 13 hLpos) h13T
  have hK''13 : 13 ≤ chamberFlowSide L m (T + 1) K (j + 1) :=
    le_trans (Nat.le_mul_of_pos_right 13 hLpos) h13T'
  have h3 : 3 * L ^ m + L ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) := by
    have e1 : 5 * L ^ m ≤ L * L ^ m := Nat.mul_le_mul_right _ (by omega)
    have e2 : L * L ^ m ≤ L * (L ^ m * chamberFlowSide L m T K (j + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hLM : L ∣ L ^ m := dvd_pow_self L (by omega)
  have hK'' : Odd (chamberFlowSide L m (T + 1) K (j + 1)) := by
    unfold chamberFlowSide
    exact hL.pow
  have hR : 2 * (L * L ^ (j + 1)) ≤ L ^ (j + 1) * L ^ m := by
    have h2 : 2 * L ≤ L ^ m := le_trans (Nat.mul_le_mul_right L (by omega)) hsq
    calc 2 * (L * L ^ (j + 1)) = L ^ (j + 1) * (2 * L) := by ring
      _ ≤ L ^ (j + 1) * L ^ m := Nat.mul_le_mul_left _ h2
  have hkd : L * L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m := by
    rw [mul_comm L]
    exact mul_dvd_mul_left _ hLM
  have hodd : Odd (L ^ (j + 1) * L ^ m / (L * L ^ (j + 1))) := by
    have e : L ^ m = L * L ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have e' : L ^ (j + 1) * L ^ m = L * L ^ (j + 1) * L ^ (m - 1) := by
      rw [e]
      ring
    rw [e', Nat.mul_div_cancel_left _ (Nat.mul_pos hLpos (pow_pos hLpos _))]
    exact hL.pow
  have hsT : L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m T K (j + 1) := by
    linarith [Nat.mul_le_mul_left L h13T]
  have hsT' : L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m (T + 1) K (j + 1) := by
    linarith [Nat.mul_le_mul_left L h13T']
  have hma := (chamberFlowPairAgree.massCoeff_eq_and_vacuumCoeff_eq L m (T + 1) T K vK ε α κ j
    E G hsT' hsT hagree).1
  have hmass := chamberFlowPairMassExtraction_eq_of_massCoeff_eq L m (T + 1) T K vK ε α κ j E G
    (lt_of_le_of_lt (by omega) hsT') (lt_of_le_of_lt (by omega) hsT) hma
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h₁.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
      (by exact_mod_cast h₁.1)))) (Real.rpow_pos_of_pos he _)) four_pos
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have lT : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
      chamberFlowSide L m (T + 1) K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
    ⟨legWeight_pos hw hw₁ hw₂⟩
  have l'T : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (T + 1) K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact one_pos
      · exact legWeight_pos hw hw₁ hw₂ b⟩
  have lS : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
    ⟨legWeight_pos hw hw₁ hw₂⟩
  have l'S : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
      (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact one_pos
      · exact legWeight_pos hw hw₁ hw₂ b⟩
  have hp₀e := H₃ _ (hq.trans (min_le_right _ _))
  have hZ₂ := hch.2.2.2.2.2 (j + 1) (L ^ m) (chamberFlowSide L m (T + 1) K (j + 1)) h9
    (depthLogCharge L vK (K - (j + 1)) ^ p0) hp.out.le hp₀e
  unfold chamberFlowProjectedFamily
  exact agreeOnFlat_chamberActivityLogarithmOf_projected_connectionScale ![6, 6 * √2, 6 * √2, 6]
    ρ (chamberFlowSide_dvd_chamberFlowSide L m K (j + 1) (Nat.le_succ T)) hL (by omega)
    (by omega) hL.pow hK'' hLM h3 h4 hK'13 hK''13 hR hkd hodd α bE (depthMass L mbar K) he
    hch.1 hε.le (hεbar.trans (by norm_num)) hα0 hch.2.1 hch.2.2.1 hch.2.2.2.1
    (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
    (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
    (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
    (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) (μ : ℂ) G.2.2 E.2.2
    (by omega) hagree hmass hZ₂

end AbelianGauge
