/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFluctuationFamilyBox
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionNonconstant

/-!
# Charge conjugation and reality of `E_0^*` at a photon fluctuation family

The charge and reality clauses of `E_0^* ∈ K_1^{x,ℂ}` and its real subspace (QED3.tex
31a47c5 prop:rgnl-symmetries l.12249–12386 and prop:rgnl-scaled-correction l.12525–12544 at
`k = 0`) for the objects `levelZeroFluctuationLogarithmOf` and `levelZeroScaledCorrectionOf` at a
family `Z` of box coordinates and photon parameters. Each statement is its source with `Z` in the
place of the torus's own family; where the source's proof reads a property of that family, the
property is a premise on `Z`:

* `hZs`: homogeneity in the box coordinates, `Z(c z) = c Z(z)`, hence oddness at the reflected box
  point (l.12481–12483; the clause `map_smul`);
* `hZc`: continuity in the box coordinates (l.11589;
  `IsWeakenedFluctuationFamily.continuous_apply`);
* `hZstar`: reality, `star (Z z σ') = Z z (star σ')` (l.11230–11232; the clause `star_apply`);

## Main results

* `isChargeConjugate_levelZeroScaledCorrectionOf_antiperiodic`: charge conjugation;
* `isRealFamily_extendFamily_restrictFamily_levelZeroScaledCorrectionOf_seam`: reality.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra ExteriorAlgebra.WeightedEven LatticeGauge
  LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac Localization MeasureTheory
  AffineSignedPerm

open scoped Kronecker

namespace AbelianGauge

open Extraction EuclideanSpace

section LevelZeroLogarithmChargeOf

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K']

/-- **The old-generator part of the subvolume integrand under charge conjugation, up to the box
reflection, at a family homogeneous in the box coordinates**
(`map_chamberChargeConj_sum_levelZeroFirstActivity_add_localInteraction_box` with the family `Z`;
QED3.tex 31a47c5 l.12481–12483 at `k = 0`): `Z(-Φ) = -Z(Φ)` from `hZs`
(`apply_piCongrRight_iccNeg_of_map_smul`). -/
theorem map_chamberChargeConj_sum_levelZeroFirstActivity_add_localInteraction_box_of_map_smul
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) (q : ℝ) (m' : ℂ)
    {κb : Type*}
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZs : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    {p₀ : ℝ} (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (U : Finset (Fin 3 → ZMod K))
    (Φ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀) :
    ExteriorAlgebra.map (chamberChargeConj (Complex.I • chamberGamma 1))
      (∑ X ∈ 𝒳 with X ⊆ U,
        (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
            (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
            (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q
              (Z fun c ↦ (Φ c : ℝ))) X +
          localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (fun a ↦ (toLex (Sum.inl a, 0) :
              ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) =
      ∑ X ∈ 𝒳 with X ⊆ U,
        (firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
            (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
            (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q
              (Z fun c ↦
                ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ)))) X +
          localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (fun a ↦ (toLex (Sum.inl a, 0) :
              ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) := by
  have hZ : ∀ σ', Z (fun c ↦ (Φ c : ℝ)) σ' =
      -Z
        (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ))) σ' :=
    fun σ' ↦ by rw [apply_piCongrRight_iccNeg_of_map_smul hZs, neg_neg]
  rw [map_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [map_add, map_chamberChargeConj_localInteraction_zero,
    map_chamberChargeConj_firstActivity_levelZeroFirstFamily_neg w ρ p q L _ _ hZ]

open Classical in
/-- **The charge symmetry of the level-zero fluctuation activity at a family**
(`isChargeConjugate_fluctuationActivity_levelZeroFiniteActivity` with the family `Z`, homogeneous
(`hZs`) and continuous (`hZc`) in the box coordinates; the lift of the local terms is
`val_liftContinuous_levelZeroFiniteActivity_of_continuous`). -/
theorem isChargeConjugate_fluctuationActivity_levelZeroFiniteActivity_of_map_smul
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {B₀ : Type*} [DecidableEq B₀]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (hβ : IsTorusBlocks ℓ β) (hNK : sc * K = L ^ 0 * (L * (M * K'))) (h2ℓ : 2 * ℓ ≤ sc) (m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ) (m' : ℂ)
    {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZs : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    (hZc : ∀ σ' l, Continuous fun z : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K') → ℝ ↦ Z z σ' l)
    (p₀ : ℝ)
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
            (Z fun c ↦ (z c : ℝ))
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
      (Z fun c ↦ (Φ c : ℝ))
      (univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
          (X : Set (Fin 3 → ZMod K))).Connected) ζ t)
    (fun ζ _ t Φ ↦ val_liftContinuous_levelZeroFiniteActivity_of_continuous chamberGamma w ρ p β ℓ m
      Γ bL τ q α L wl (Zf := fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦ Z fun c ↦ (z c : ℝ))
      (fun σ' l ↦ (hZc σ' l).comp
        (continuous_pi fun c ↦ continuous_subtype_val.comp (continuous_apply c))) m' _ ζ t.1 Φ)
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
          (Z fun c ↦ (Φ c : ℝ))) X +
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
      exact map_chamberChargeConj_sum_levelZeroFirstActivity_add_localInteraction_box_of_map_smul w
        ρ p q m'
        Z hZs _ U Φ)
    (fun _ _ U ↦ by
      rw [hcg]
      exact map_chamberChargeConj_sum_levelZeroLocalInteraction m' _ U)
  obtain ⟨⟨x, hx⟩⟩ := (mem_filter.1 t.2).2.nonempty
  exact ⟨x, hx⟩

open Classical in
/-- **eq:rgnl-charge-symmetry for `E_0^#` at a family** (`isChargeConjugate_
levelZeroFluctuationLogarithm` with the family `Z` and the premises `hZs`, `hZc`; QED3.tex 31a47c5
l.12397–12399, l.12481–12483 at `k = 0`). -/
theorem isChargeConjugate_levelZeroFluctuationLogarithmOf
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
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZs : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    (hZc : ∀ σ' l, Continuous fun z : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K') → ℝ ↦ Z z σ' l)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom
      (levelZeroFluctuationLogarithmOf chamberGamma w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ) := by
  obtain rfl : 𝒳 = univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (X : Set (Fin 3 → ZMod K))).Connected := Finset.ext fun X ↦ by simp [h𝒳c X]
  obtain rfl : 𝒴 = univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (X : Set (Fin 3 → ZMod K))).Connected := Finset.ext fun X ↦ by simp [h𝒴c X]
  obtain rfl : Λ = univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
        (X : Set (Fin 3 → ZMod K))).Connected := Finset.ext fun X ↦ by simp [hΛc X]
  have key := isChargeConjugate_fluctuationActivity_levelZeroFiniteActivity_of_map_smul w ρ p hp β
    ℓ hβ hNK
    h2ℓ m Γ bL τ q α m' Z hZs hZc p₀ wl dom
  intro X ζ hζ
  unfold levelZeroFluctuationLogarithmOf
  exact key X ζ hζ

end LevelZeroLogarithmChargeOf

section PeriodLogarithmOf

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
  (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) {D : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}

/-- **A period of the readings is a period of `E_0^#` at a family in the first connection**
(`levelZeroFluctuationLogarithm_add_fst_of_period` with the family `Z`; no property of `Z` is
read). -/
theorem levelZeroFluctuationLogarithmOf_add_fst_of_period
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ Bl c c', pairTransport q (Bl + D) c c' = pairTransport q Bl c c') (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X (ζ.1 + D, ζ.2) =
      levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X ζ := by
  unfold levelZeroFluctuationLogarithmOf fluctuationActivity
  refine congrArg _ (fluctuationLogarithm_congr _ _ _ _ _ Λ X fun Y _ ↦ ?_)
  exact congrArg _ (funext fun z ↦ levelZeroFiniteActivity_add_fst_of_period γ w ρ p β ℓ m Γ bL
    τ q α L hl hτ hU m' _ 𝒳 ζ Y)

end PeriodLogarithmOf

section ReblockChargeOf

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **`E_0^*` at a family is charge conjugate where `E_0^#` at the family is**
(`isChargeConjugate_levelZeroScaledCorrection_of_isChargeConjugate` with the family `Z`). -/
theorem isChargeConjugate_levelZeroScaledCorrectionOf_of_isChargeConjugate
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
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L (L ^ 0) (M * K') ζ ∈ domF)
    (hE : IsChargeConjugate (chamberChargeConj C) domF fun X ζ ↦
      levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) :
    IsChargeConjugate (chamberChargeConj C) dom'
      (levelZeroScaledCorrectionOf γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳') := by
  unfold levelZeroScaledCorrectionOf
  exact hE.reblockFamily 𝒳' _ _ (connectionScale_neg L (L ^ 0) (M * K')) hdom
    (chamberLegScaling_comp_chamberChargeConj _ _ _ _ _)

/-- **`E_0^*` at a family is real where `E_0^#` at the family is**
(`isRealFamily_levelZeroScaledCorrection_of_isRealFamily` with the family `Z`). -/
theorem isRealFamily_levelZeroScaledCorrectionOf_of_isRealFamily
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
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (κr : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L (L ^ 0) (M * K') ζ ∈ domF)
    (hE : IsRealFamily (chamberReality κr) domF fun X ζ ↦
      levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) :
    IsRealFamily (chamberReality κr) dom'
      (levelZeroScaledCorrectionOf γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳') := by
  unfold levelZeroScaledCorrectionOf
  exact hE.reblockFamily 𝒳' _ _ (connectionScale_neg_star L (L ^ 0) (M * K')) hdom
    (fun v ↦ star_chamberLegScaling _ _ _ _ v) (chamberLegScaling_comp_chamberReality _ _ _ _ _)

/-- **The charge clause of `E_0^*` at a family at the seam translation**
(`isChargeConjugate_levelZeroScaledCorrection_seam` with the family `Z` and the premises `hZs`,
`hZc`). -/
theorem isChargeConjugate_levelZeroScaledCorrectionOf_seam (w : Fin 4 → ℝ) (ρ : ℝ)
    (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K') (h2L : 2 * L ≤ L ^ 0 * M)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZs : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    (hZc : ∀ σ' l, Continuous fun z : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K') → ℝ ↦ Z z σ' l)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom'
      (levelZeroScaledCorrectionOf chamberGamma w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 Z p₀ wl 𝒴 Λ 𝒳') := by
  set A : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ := fun l ↦
    ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) with hAdef
  have hSS : (fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) =
      (fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ b : ℝ) : ℂ)) +
        fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ b : ℝ) : ℂ) := by
    funext c
    simp only [hAdef, Pi.add_apply, Equiv.apply_symm_apply]
  have hτf : nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift
      (fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    rw [hSS, map_add, nestedPhaseMap_seam_eq_zero (NeZero.pos L) ⟨M * K', by ring⟩ αχ, add_zero]
  have hlink : ∀ C, expLinkC q (C + fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q C := fun C ↦ by
    rw [hSS, ← add_assoc]
    exact expLinkC_add_seam_add_seam q αχ hχ C
  have hK : Odd (L ^ 0 * (L * (M * K'))) := hL.pow.mul (hL.mul (hMo.mul hK'o))
  refine isChargeConjugate_levelZeroScaledCorrectionOf_of_isChargeConjugate chamberGamma w ρ _ _ L m
    Γ bL _ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳' _ (domF := Set.univ) (fun _ _ ↦ Set.mem_univ _)
    fun X ζ _ ↦ ?_
  have hpt : (((-ζ).1 + A, (-ζ).2) :
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) =
      ((-(ζ.1 + A, ζ.2)).1 + (A + A), (-(ζ.1 + A, ζ.2)).2) := by
    refine Prod.ext ?_ rfl
    change -ζ.1 + A = -(ζ.1 + A) + (A + A)
    abel
  beta_reduce
  rw [hpt, levelZeroFluctuationLogarithmOf_add_fst_of_period chamberGamma w ρ (ZMod.torusCast _)
    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α
    hlink hτf (fun Bl c c' ↦ pairTransport_add_seam_add_seam_of_sq hK hχ Bl c c')]
  exact isChargeConjugate_levelZeroFluctuationLogarithmOf (sc := L ^ 0 * M) (K := L * K') w ρ
    (ZMod.torusCast _) (fun μ ↦ ZMod.torusCast_single _ μ) _ L
    (isTorusBlocks_torusCoarse_torusCoarse_pow_zero L (M * K')) (by ring) h2L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m'
    h𝒳c h𝒴c hΛc Z hZs hZc p₀ wl Set.univ X (ζ.1 + A, ζ.2) (Set.mem_univ _)

/-- **The charge clause of `E_0^* ∈ K_1^{x,ℂ}` at a family, at the antiperiodic character**
(`isChargeConjugate_levelZeroScaledCorrection_antiperiodic` with the family `Z` and the premises
`hZs`, `hZc`). -/
theorem isChargeConjugate_levelZeroScaledCorrectionOf_antiperiodic (w : Fin 4 → ℝ) (ρ : ℝ)
    (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K') (h2L : 2 * L ≤ L ^ 0 * M)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZs : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    (hZc : ∀ σ' l, Continuous fun z : (Fin 3 → ZMod (M * K')) × κb ⊕
      NoncentralFace (Fin 3) L (M * K') → ℝ ↦ Z z σ' l)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom'
      (levelZeroScaledCorrectionOf chamberGamma w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 Z p₀ wl 𝒴 Λ 𝒳') :=
  isChargeConjugate_levelZeroScaledCorrectionOf_seam w ρ m Γ bL q α
    (exp_sq_eq_one_of_antiperiodic hχ) hL hMo hK'o h2L m' h𝒳c h𝒴c hΛc Z hZs hZc p₀ wl 𝒳' dom'

end ReblockChargeOf

section LevelZeroLogarithmRealityOf

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K']

/-- **eq:rgnl-reality-symmetry for `E_0^#` at a family**
(`mapRingHom_map_chamberReality_levelZeroFluctuationLogarithm_neg_star` with the family `Z`,
homogeneous in the box coordinates (`hZs`) and real (`hZstar`); QED3.tex 31a47c5 l.12271–12275 at
`k = 0`): at real parameters `Z(σ'; -z) = -conj Z(σ'; z)`
(`apply_piCongrRight_iccNeg_eq_neg_star_of_map_smul`). -/
theorem mapRingHom_map_chamberReality_levelZeroFluctuationLogarithmOf_neg_star
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B₀ : Type*}
    [DecidableEq B₀] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₀) (ℓ : ℕ) [NeZero ℓ]
    (m bL : ℝ) (p' : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) (L' k : ℕ)
    (lift : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Fin 3 → ℤ) (q α : ℝ) {m' : ℂ}
    (hm' : starRingEnd ℂ m' = m') (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*}
    [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZs : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    (hZstar : ∀ z σ', star (Z z σ') = Z z (star σ'))
    (p₀ : ℝ)
    [Fact (0 < p₀)] (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    mapRingHom (starRingEnd ℂ) (map (chamberReality
        (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (levelZeroFluctuationLogarithmOf chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α m' 𝒳 Z p₀ wl 𝒴 Λ X (-star ζ))) =
      levelZeroFluctuationLogarithmOf chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α m' 𝒳 Z p₀ wl 𝒴 Λ X ζ := by
  have hS := chamberReality_comp_chamberReality (N := L ^ 0 * (L * (M * K'))) (sc := sc)
    chamberReality_map_star_mul_map_star
  have hc : star ((Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero : ℂˣ) : ℂ) =
      (Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero : ℂˣ) := by
    rw [Units.val_mk0, Complex.star_def, map_inv₀, map_ofNat]
  unfold levelZeroFluctuationLogarithmOf
  exact mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq_const wl (Real.sqrt 48)
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀) (Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero) hc
    ((1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K')))) (ChamberSite (L ^ 0 * (L * (M * K'))))
      ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
    ((1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K')))) (ChamberSite (L ^ 0 * (L * (M * K'))))
      ℂ) ⊗ₖ (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
    (by convert one_kronecker_chamberReality_transpose_mul_transpose
          (ChamberSite (L ^ 0 * (L * (M * K')))))
    (LinearEquiv.ofLinearMap _ _ hS hS)
    (Homeomorph.piCongrRight fun _ ↦ ProbabilityTheory.iccNeg p₀)
    (ProbabilityTheory.measurePreserving_piCongrRight_iccNeg Fact.out)
    (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
    (fun (b' : Bool) (Y : 𝒴)
      (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        Set.Icc (-p₀) p₀) ↦ cond b'
      (levelZeroFiniteActivity chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α L m'
        (Z fun c ↦ (z c : ℝ)) 𝒳 (-star ζ) Y)
      (levelZeroFiniteActivity chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α L m'
        (Z fun c ↦ (z c : ℝ)) 𝒳 ζ Y))
    Λ X (ζ' := true) (ζ := false)
    (fun Y Φ ↦ mapSemilinear_star_map_levelZeroFiniteActivity_neg_star w ρ p β ℓ m bL p' L' k
      lift q α L hm' _ _
      (fun _ hσ' ↦ apply_piCongrRight_iccNeg_eq_neg_star_of_map_smul hZs hZstar Φ hσ') 𝒳 ζ
        Y)

end LevelZeroLogarithmRealityOf

section SeamRealityOf

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The reality clause of `E_0^*` at a family at the seam translation**
(`isRealFamily_levelZeroScaledCorrection_seam` with the family `Z` and the premises `hZs`,
`hZstar`). -/
theorem isRealFamily_levelZeroScaledCorrectionOf_seam (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K')
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] {m' : ℂ}
    (hm' : starRingEnd ℂ m' = m') (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*}
    [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZs : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    (hZstar : ∀ z σ', star (Z z σ') = Z z (star σ'))
    (p₀ : ℝ)
    [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom'
      (levelZeroScaledCorrectionOf chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 Z p₀ wl 𝒴 Λ 𝒳') := by
  set A : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ := fun l ↦
    ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) with hAdef
  have hAstar : star A = A :=
    funext fun l ↦ by rw [Pi.star_apply, Complex.star_def, hAdef, Complex.conj_ofReal]
  have hSS : (fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) =
      (fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ b : ℝ) : ℂ)) +
        fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ b : ℝ) : ℂ) := by
    funext c
    simp only [hAdef, Pi.add_apply, Equiv.apply_symm_apply]
  have hχ2 : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1 := fun I ↦ by
    obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
    rw [hχ μ]
    norm_num
  have hτf : nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift
      (fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    rw [hSS, map_add, nestedPhaseMap_seam_eq_zero hL.pos ⟨M * K', by ring⟩ αχ, add_zero]
  have hlink : ∀ C, expLinkC q (C + fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q C := fun C ↦ by
    rw [hSS, ← add_assoc]
    exact expLinkC_add_seam_add_seam q αχ hχ2 C
  have hK : Odd (L ^ 0 * (L * (M * K'))) := hL.pow.mul (hL.mul (hMo.mul hK'o))
  refine isRealFamily_levelZeroScaledCorrectionOf_of_isRealFamily chamberGamma w ρ p β ℓ m
    chamberGammaFive bL _ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳' _ (domF := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) fun X ζ _ ↦ ?_
  have hpt : (((-star ζ).1 + A, (-star ζ).2) :
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) =
      ((-star (ζ.1 + A, ζ.2)).1 + (A + A), (-star (ζ.1 + A, ζ.2)).2) := by
    refine Prod.ext ?_ rfl
    change -star ζ.1 + A = -(star (ζ.1 + A)) + (A + A)
    rw [star_add, hAstar]
    abel
  beta_reduce
  rw [hpt, levelZeroFluctuationLogarithmOf_add_fst_of_period chamberGamma w ρ p β ℓ m
    chamberGammaFive bL _ q α hlink hτf
    (fun Bl c c' ↦ pairTransport_add_seam_add_seam hK hχ Bl c c')]
  exact mapRingHom_map_chamberReality_levelZeroFluctuationLogarithmOf_neg_star w ρ p β ℓ m bL
    (ZMod.torusCast _) L 1 ZMod.torusLift q α hm' 𝒳 Z hZs hZstar p₀ wl 𝒴 Λ X (ζ.1 + A, ζ.2)

/-- **The reality clause of `E_0^* ∈ K_1^x` at a family** on a connection domain
(`isRealFamily_extendFamily_restrictFamily_levelZeroScaledCorrection_seam` with the family `Z` and
the premises `hZs`, `hZstar`). -/
theorem isRealFamily_extendFamily_restrictFamily_levelZeroScaledCorrectionOf_seam (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*}
    [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ]
    (m bL q α : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K')
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] {m' : ℂ}
    (hm' : starRingEnd ℂ m' = m') (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*}
    [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hZs : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    (hZstar : ∀ z σ', star (Z z σ') = Z z (star σ'))
    (p₀ : ℝ)
    [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M R θ θ₁ θ₂ θ₃ t₁ t₂)
      (extendFamily _ (restrictFamily
        (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M R θ θ₁ θ₂ θ₃ t₁ t₂)
        (levelZeroScaledCorrectionOf chamberGamma w ρ p β ℓ m chamberGammaFive bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ
          m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳'))) := fun X ζ hζ ↦ by
  rw [extendFamily_apply_of_mem _ hζ,
    extendFamily_apply_of_mem _ (neg_star_mem_connectionDomain hζ)]
  exact isRealFamily_levelZeroScaledCorrectionOf_seam w ρ p β ℓ m bL q α hχ hL hMo hK'o hm' 𝒳 Z hZs
    hZstar p₀
    wl 𝒴 Λ 𝒳' Set.univ X ζ trivial

end SeamRealityOf

end AbelianGauge
