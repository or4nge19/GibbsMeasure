/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroSubvolume
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationPairKernel
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteBounds

/-!
# The charge symmetry of the level-zero connected logarithm

[NL1, prop:rgnl-symmetries] eq:rgnl-charge-symmetry at the first level `k = 0` (QED3.tex 31a47c5
l.12263–12264, proof l.12388–12494): `Cg E_0^#(Y; -𝒜, -𝒞) = E_0^#(Y; 𝒜, 𝒞)` for RN1's
`Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ`, `𝖢 = iγ₂`, on every domain, with no reduction premise. The source's
route (comparison of Wick covariances, subvolume integrals, finite Mayer inversion;
`isChargeConjugate_fluctuationActivity_of_val_eq`) with its four inputs proved at `k = 0`:

* the subvolume substitution `∑_{Y ⊆ U} F(Y) = I_{1_U} 𝒱` (l.12425–12435,
  `sum_levelZeroFiniteActivity_filter_subset`);
* the pair expectations at `-ζ` and at `ζ` after `Cg` (l.12450–12474,
  `gaussianMoment_levelZeroFluctuationField_neg_vertex`, from `Γ_0(t, -B)ᵀ = 𝖢⁻¹ Γ_0(t, B) 𝖢`);
* `Cg 𝒱(-ζ) = 𝒱(ζ)` up to the box reflection `Φ ↦ -Φ` (l.12397–12399, l.12423–12424,
  l.12481–12483): the first-vertex charge line at the reflected box point
  (`map_chamberChargeConj_firstActivity_levelZeroFirstFamily_neg`) and the mass form
  (`map_chamberChargeConj_localInteraction_zero`);
* the lift values of the local terms (`val_liftContinuous_levelZeroFiniteActivity`, every pair).

At `k ≥ 1` the same assembly is a reduction to the lift identity `hV`
(`isChargeConjugate_chamberFluctuationLogarithm_of_val_eq`); at `k = 0` that identity holds at
every connection pair, so the charge symmetry of `E_0^#` is a theorem.

* `map_chamberChargeConj_firstActivity_levelZeroFirstFamily_neg`: `Cg E_{≤3}(X; Z') =
  E_{≤3}(X; Z)` when `Z' = -Z` (`Localization.map_localize`).
* `sum_subtype_levelZeroFiniteActivity_filter_subset`,
  `map_chamberChargeConj_sum_levelZeroFirstActivity_add_localInteraction_box`,
  `map_chamberChargeConj_sum_levelZeroLocalInteraction`: the premises `hsub`, `ha`, `hi` in the
  shape of the generic assembly.
* `isChargeConjugate_fluctuationActivity_levelZeroFiniteActivity`: the assembly, in the
  fluctuation-activity form.
* `isChargeConjugate_levelZeroFluctuationLogarithm`: the charge symmetry of `E_0^#`.

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, proof of prop:rgnl-symmetries.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac Localization MeasureTheory
open scoped Kronecker

namespace AbelianGauge

open AffineSignedPerm Extraction

section FirstActivityCharge

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K']

/-- **Charge conjugation of the level-zero first activity** (QED3.tex 31a47c5 l.12397–12399 at
`k = 0`: "The first-step vertex has this symmetry by its explicit two-half formula", carried
through the first localization `E_{≤3} = Loc G₁`, which commutes with `Cg`): if the photon fields
satisfy `Z'(σ') = -Z(σ')`, then `Cg E_{≤3}(X; Z') = E_{≤3}(X; Z)` at the chamber data, every
polymer set and polymer (`map_chamberChargeConj_levelZeroFirstFamily_neg`,
`Localization.map_localize`). -/
theorem map_chamberChargeConj_firstActivity_levelZeroFirstFamily_neg
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (q : ℝ) (L : ℕ)
    (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (hZ : ∀ σ', Zf' σ' = -Zf σ')
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K)) :
    ExteriorAlgebra.map (chamberChargeConj (Complex.I • chamberGamma 1))
      (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
        (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf') X) =
      firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
        (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf) X := by
  have h : ∀ i X' t, ExteriorAlgebra.map (chamberChargeConj (Complex.I • chamberGamma 1))
      (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf' i X' t) =
      levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf i X' t := fun i X' t ↦
    map_chamberChargeConj_levelZeroFirstFamily_neg w ρ p q Zf Zf' i X' t (hZ _)
  simp only [firstActivity, map_sum, Localization.map_localize, LinearMap.id_apply, h]

end FirstActivityCharge


section LevelZeroLogarithmCharge

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K']

/-- **The subvolume substitution of `E_0^#` over the polymer subtype** (the premise `hsub` of
`isChargeConjugate_fluctuationActivity_of_val_eq` at the level-zero local terms, in its shape:
the local terms are indexed by the polymers `t ∈ 𝒳` and summed over `t ⊆ U`;
`sum_levelZeroFiniteActivity_filter_subset`, `Finset.sum_coe_sort`). -/
theorem sum_subtype_levelZeroFiniteActivity_filter_subset
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {B₀ : Type*} [DecidableEq B₀]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = L ^ 0 * (L * (M * K'))) (h2ℓ : 2 * ℓ ≤ sc) (m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (U : Finset (Fin 3 → ZMod K)) :
    ∑ t ∈ univ.filter fun t : 𝒳 ↦ (t : Finset (Fin 3 → ZMod K)) ⊆ U,
        levelZeroFiniteActivity chamberGamma w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ t =
      ExteriorAlgebra.map (LinearMap.inl ℂ
          ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
          (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) ∘ₗ
          pairMap (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2)
              (vertex U))
            (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L (ζ.1 + ζ.2)
              (vertex U)) +
          LinearMap.inr ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (∑ X ∈ 𝒳 with X ⊆ U,
          (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
              (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
              (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf) X +
            localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
              (fun a ↦ (toLex (Sum.inl a, 0) :
                ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
              (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) -
      ExteriorAlgebra.map (LinearMap.inr ℂ
          ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
          (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (∑ X ∈ 𝒳 with X ⊆ U,
          localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (fun a ↦ (toLex (Sum.inl a, 0) :
              ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) := by
  refine Eq.trans ?_ (sum_levelZeroFiniteActivity_filter_subset chamberGamma w ρ p β ℓ m Γ bL τ
    q α L hp hNK h2ℓ NeZero.one_le hβ m' Zf h𝒳 ζ U)
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_coe_sort _ fun Y ↦ if Y ⊆ U then
    levelZeroFiniteActivity chamberGamma w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y else 0

/-- **The old-generator part of the subvolume integrand under charge conjugation, up to the box
reflection** (QED3.tex 31a47c5 l.12397–12399, l.12423–12424, l.12481–12483 at `k = 0`; the
premise `ha` of `isChargeConjugate_fluctuationActivity_of_val_eq`):
`Cg ∑_{X ⊆ U} (E_{≤3}(X; Z(Φ)) + I(X)) = ∑_{X ⊆ U} (E_{≤3}(X; Z(-Φ)) + I(X))`, since
`Z(-Φ) = -Z(Φ)` (`weakenedBasisFluctuation_piCongrRight_iccNeg`),
`map_chamberChargeConj_firstActivity_levelZeroFirstFamily_neg` and
`map_chamberChargeConj_localInteraction_zero`. -/
theorem map_chamberChargeConj_sum_levelZeroFirstActivity_add_localInteraction_box
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) (q : ℝ) (m' : ℂ)
    {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {p₀ : ℝ} (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (U : Finset (Fin 3 → ZMod K))
    (Φ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀) :
    ExteriorAlgebra.map (chamberChargeConj (Complex.I • chamberGamma 1))
      (∑ X ∈ 𝒳 with X ⊆ U,
        (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
            (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
            (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q
              (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (Φ c : ℝ))) X +
          localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (fun a ↦ (toLex (Sum.inl a, 0) :
              ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) =
      ∑ X ∈ 𝒳 with X ⊆ U,
        (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
            (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
            (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q
              (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦
                ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ)))) X +
          localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (fun a ↦ (toLex (Sum.inl a, 0) :
              ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) := by
  have hZ : ∀ σ', weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b (fun c ↦ (Φ c : ℝ)) σ' =
      -weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b
        (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ))) σ' :=
    fun σ' ↦ by rw [weakenedBasisFluctuation_piCongrRight_iccNeg, neg_neg]
  rw [map_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [map_add, map_chamberChargeConj_localInteraction_zero,
    map_chamberChargeConj_firstActivity_levelZeroFirstFamily_neg w ρ p q L _ _ hZ]

omit [NeZero K] in
/-- **The local terms of the subvolume integrand are charge symmetric** (the premise `hi` of
`isChargeConjugate_fluctuationActivity_of_val_eq` at `k = 0`;
`map_chamberChargeConj_localInteraction_zero`). -/
theorem map_chamberChargeConj_sum_levelZeroLocalInteraction
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (U : Finset (Fin 3 → ZMod K)) :
    ExteriorAlgebra.map (chamberChargeConj (Complex.I • chamberGamma 1))
      (∑ X ∈ 𝒳 with X ⊆ U,
        localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) :
            ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) =
      ∑ X ∈ 𝒳 with X ⊆ U,
        localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) :
            ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun X _ ↦ map_chamberChargeConj_localInteraction_zero _ _ _ X

open Classical in
/-- **[NL1, eq:rgnl-charge-symmetry] for `E_0^#`, in the fluctuation-activity form** (the
assembly; `isChargeConjugate_levelZeroFluctuationLogarithm` is the same statement for
`levelZeroFluctuationLogarithm`). -/
theorem isChargeConjugate_fluctuationActivity_levelZeroFiniteActivity
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {B₀ : Type*} [DecidableEq B₀]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = L ^ 0 * (L * (M * K'))) (h2ℓ : 2 * ℓ ≤ sc) (m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ) (m' : ℂ)
    {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)] (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom
      (fluctuationActivity
        (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) wl
        (Real.sqrt 48)
        (Ω := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          Set.Icc (-p₀) p₀) (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
        (fun _ ↦ ProbabilityTheory.boxGaussian p₀)
        (Subtype.val : (univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
            (X : Set (Fin 3 → ZMod K))).Connected) → Finset (Fin 3 → ZMod K))
        (fun ζ Y ↦ WeightedEven.liftContinuous _ _ fun z ↦
          levelZeroFiniteActivity chamberGamma w ρ p β ℓ m Γ bL τ q α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ))
            (univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
              ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
                (X : Set (Fin 3 → ZMod K))).Connected) ζ Y)
        (univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
            (X : Set (Fin 3 → ZMod K))).Connected)) := by
  have hp₀ : 0 < p₀ := Fact.out
  have hcg : ((LinearEquiv.ofInvolutive (chamberChargeConj (N := L ^ 0 * (L * (M * K')))
      (sc := sc) (Complex.I • chamberGamma 1))
      (chamberChargeConj_involutive smul_chamberGamma_one_mul_self) :
        (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ]
        (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) :
      (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) =
      chamberChargeConj (Complex.I • chamberGamma 1) :=
    LinearMap.ext fun _ ↦ rfl
  rw [← hcg]
  refine isChargeConjugate_fluctuationActivity_of_val_eq wl (Real.sqrt 48)
    (Ω := fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      Set.Icc (-p₀) p₀)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀)
    (LinearEquiv.ofInvolutive _ (chamberChargeConj_involutive smul_chamberGamma_one_mul_self))
    Subtype.val (fun t ↦ ?_) _ _ (fun Y hY ↦ (mem_filter.1 hY).2)
    (fun ζ Φ t ↦ levelZeroFiniteActivity chamberGamma w ρ p β ℓ m Γ bL τ q α L m'
      (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (Φ c : ℝ))
      (univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          (X : Set (Fin 3 → ZMod K))).Connected) ζ t)
    (fun ζ _ t Φ ↦ val_liftContinuous_levelZeroFiniteActivity chamberGamma w ρ p β ℓ m Γ bL τ q
      α m' _ b p₀ wl ζ t.1 Φ)
    (fun ζ U ↦ pairMap
      (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) (vertex U))
      (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) q α L (ζ.1 + ζ.2)
        (vertex U)))
    (fun _ U Φ ↦ ∑ X ∈ (univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          (X : Set (Fin 3 → ZMod K))).Connected) with X ⊆ U,
      (firstActivity (univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
            (X : Set (Fin 3 → ZMod K))).Connected)
        (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
        (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (Φ c : ℝ))) X +
      localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) :
          ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X))
    (fun _ U ↦ ∑ X ∈ (univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          (X : Set (Fin 3 → ZMod K))).Connected) with X ⊆ U,
      localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) :
          ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)
    (fun _ U Φ ↦ Subalgebra.sum_mem _ fun X _ ↦ add_mem
      (firstActivity_levelZeroFirstFamily_mem_even chamberGamma w ρ p q L _ _ X)
      (levelZeroLocalInteraction_mem_even m' X))
    (fun _ U ↦ Subalgebra.sum_mem _ fun X _ ↦ levelZeroLocalInteraction_mem_even m' X)
    (Homeomorph.piCongrRight fun _ ↦ ProbabilityTheory.iccNeg p₀)
    (ProbabilityTheory.measurePreserving_piCongrRight_iccNeg hp₀)
    (fun ζ _ U Φ ↦ sum_subtype_levelZeroFiniteActivity_filter_subset w ρ p hp β ℓ hβ hNK h2ℓ m Γ
      bL τ q α m' _ (fun X ↦ by simp) ζ U)
    (fun ζ _ U u v ↦ gaussianMoment_levelZeroFluctuationField_neg_vertex w ρ p β ℓ m Γ bL τ q α L
      (Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero) ζ U u v)
    (fun _ _ U Φ ↦ by
      rw [hcg]
      exact map_chamberChargeConj_sum_levelZeroFirstActivity_add_localInteraction_box w ρ p q m'
        b _ U Φ)
    (fun _ _ U ↦ by
      rw [hcg]
      exact map_chamberChargeConj_sum_levelZeroLocalInteraction m' _ U)
  obtain ⟨⟨x, hx⟩⟩ := (mem_filter.1 t.2).2.nonempty
  exact ⟨x, hx⟩

open Classical in
/-- **[NL1, eq:rgnl-charge-symmetry] for `E_0^#`** (QED3.tex 31a47c5 l.12263–12264 at `k = 0`,
proof l.12388–12494): at the chamber spin matrices (`γ_μ = diag(σ_μ, -σ_μ)`, any `Γ` in the slot
of `γ₅`), RN1's `𝖢 = iγ₂` (`Cg = chamberChargeConj (iγ₂)`), a lattice embedding mapping unit
vectors to unit vectors (the source's `torusCast`), aligned blocks of side `ℓ` with `2ℓ ≤ s` (the
source's `L`-blocks, `ℓ = L`, `s = L^0 M`), cubes of side `s` tiling the torus (`s K = N`), any
linear phase map `τ`, mass `m`, `b_L`, `q`, `α`, `m'`, basis, box half-width and leg weights, and
the source's polymer families (all connected polymers in both localizations and in the Mayer
expansion, l.12012–12024): `Cg E_0^#(X; -ζ) = E_0^#(X; ζ)` on EVERY domain, no other hypothesis
(`isChargeConjugate_fluctuationActivity_of_val_eq` with the subvolume substitution
`sum_levelZeroFiniteActivity_filter_subset`, the pair expectations
`gaussianMoment_levelZeroFluctuationField_neg_vertex` at the level-zero mode weight `1/48`, the
vertex `map_chamberChargeConj_firstActivity_levelZeroFirstFamily_neg` at the box reflection
(`weakenedBasisFluctuation_piCongrRight_iccNeg`, `measurePreserving_piCongrRight_iccNeg`), the
mass form `map_chamberChargeConj_localInteraction_zero` and the lift values
`val_liftContinuous_levelZeroFiniteActivity`). The data hypotheses hold together at the source's
level-zero data (`levelZeroSubvolumeData_five`: `L = 5`, `M = 25`, `K' = 13`, `torusCast`, the
`L`-blocks, `ℓ = 5`, `s = 25`, `K = 65`, the connected polymers). -/
theorem isChargeConjugate_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {B₀ : Type*} [DecidableEq B₀]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = L ^ 0 * (L * (M * K'))) (h2ℓ : 2 * ℓ ≤ sc) (m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ) (m' : ℂ)
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom
      (levelZeroFluctuationLogarithm chamberGamma w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ) := by
  obtain rfl : 𝒳 = univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (X : Set (Fin 3 → ZMod K))).Connected := Finset.ext fun X ↦ by simp [h𝒳c X]
  obtain rfl : 𝒴 = univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (X : Set (Fin 3 → ZMod K))).Connected := Finset.ext fun X ↦ by simp [h𝒴c X]
  obtain rfl : Λ = univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (X : Set (Fin 3 → ZMod K))).Connected := Finset.ext fun X ↦ by simp [hΛc X]
  have key := isChargeConjugate_fluctuationActivity_levelZeroFiniteActivity w ρ p hp β ℓ hβ hNK
    h2ℓ m Γ bL τ q α m' b p₀ wl dom
  intro X ζ hζ
  unfold levelZeroFluctuationLogarithm
  exact key X ζ hζ

end LevelZeroLogarithmCharge

end AbelianGauge
