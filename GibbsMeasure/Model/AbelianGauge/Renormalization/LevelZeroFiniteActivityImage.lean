/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivityImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroVertexImage

/-!
# The level-zero finite activity at two photon-family binders

The actual `levelZeroFiniteActivity` on two tori transports once its first-family values,
local mass forms and shifts are identified on the finite local indices. Both photon fields
are binders. The second-localization parameter correspondence is derived; the remaining
geometric correspondence belongs to the first localization.

This is a reduction of the finite-activity input of QED3.tex 31a47c5, l.13245–13288.
The local first-family, mass and shift hypotheses are not instantiated at the chamber seams
or flow sides here. Consequently this file does not prove the chamber comparison, premise
(ii) of `ChamberFlowPairAgreeOneDet`, or the agreement at level one.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra Localization LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- Identify all three level-zero first families from their local signed generators and
both boundary coefficients. The zero families and the single-cube cutoff are included. -/
theorem map_levelZeroFirstFamily_image
    {N₁ N₂ K₁ K₂ K₁' K₂' sc : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero K₁] [NeZero K₂] [NeZero K₁'] [NeZero K₂']
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₁))
    (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₂)) (q : ℝ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) →
      LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) →
      LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ)
    (t₁ : (((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁)) → ℂ)
    (t₂ : (((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂)) → ℂ)
    (φ : ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ) →ₐ[ℂ]
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ))
    {f : (Fin 3 → ZMod K₁) → (Fin 3 → ZMod K₂)} (hf : Function.Injective f)
    (e : ChamberSite N₁ → ChamberSite N₂) (ε εb : ChamberSite N₁ → ℂ)
    (X : Finset (Fin 3 → ZMod K₁)) (i : Fin 3) :
    let S₁ := ({x | cubeIndex sc K₁ x.1 ∈ X} : Finset (ChamberSite N₁))
    let S₂ := ({x | cubeIndex sc K₂ x.1 ∈ X.image f} : Finset (ChamberSite N₂))
    let z₁ := expLinkC q fun c ↦ Z₁ (fun j ↦ t₁ (.inl j)) (LatticeLink.equivCubicalCell.symm c)
    let z₂ := expLinkC q fun c ↦ Z₂ (fun j ↦ t₂ (.inl j)) (LatticeLink.equivCubicalCell.symm c)
    Set.InjOn e ↑S₁ → S₂ = S₁.image e → (∀ x ∈ S₁, εb x * ε x = 1) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (toLex (Sum.inl (x, β), 0) : ActivityLeg N₁ sc s ×ₗ Fin 2)) =
        ε x • gen (toLex (Sum.inl (e x, β), 0) : ActivityLeg N₂ sc s ×ₗ Fin 2)) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (toLex (Sum.inl (x, β), 1) : ActivityLeg N₁ sc s ×ₗ Fin 2)) =
        εb x • gen (toLex (Sum.inl (e x, β), 1) : ActivityLeg N₂ sc s ×ₗ Fin 2)) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (pairGen (sc := sc) 0 (x, chamberNeighbor p₁ x (Fin.last 3), β))) =
        ε x • gen (pairGen (sc := sc) 0 (e x, chamberNeighbor p₂ (e x) (Fin.last 3), β))) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (pairGen (sc := sc) 1 (x, chamberNeighbor p₁ x (Fin.last 3), β))) =
        εb x • gen (pairGen (sc := sc) 1 (e x, chamberNeighbor p₂ (e x) (Fin.last 3), β))) →
    (∀ x ∈ S₁, ∀ α β,
      bondHopping γ w ρ x.2 (Fin.last 3) α β * (bondPhaseC p₁ z₁ x (Fin.last 3) - 1) =
        bondHopping γ w ρ (e x).2 (Fin.last 3) α β *
          (bondPhaseC p₂ z₂ (e x) (Fin.last 3) - 1)) →
    (∀ x ∈ S₁, ∀ α β,
      bondHopping γ w ρ (chamberNeighbor p₁ x (Fin.last 3)).2 (Fin.last 3) α β *
          (bondPhaseC p₁ z₁ (chamberNeighbor p₁ x (Fin.last 3)) (Fin.last 3) - 1) =
        bondHopping γ w ρ (chamberNeighbor p₂ (e x) (Fin.last 3)).2 (Fin.last 3) α β *
          (bondPhaseC p₂ z₂ (chamberNeighbor p₂ (e x) (Fin.last 3)) (Fin.last 3) - 1)) →
    φ (levelZeroFirstFamily (sc := sc) γ w ρ p₁ q Z₁ i X t₁) =
      levelZeroFirstFamily (sc := sc) γ w ρ p₂ q Z₂ i (X.image f) t₂ := by
  intro S₁ S₂ z₁ z₂ he hsite hε hψ hψb hχ hχb hforward hbackward
  fin_cases i
  · by_cases hX : X.card = 1
    · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero,
        card_image_of_injective _ hf, hX, ↓reduceIte]
      change φ (firstVertex p₁ γ w ρ _ _ _ _ (1 / 48) z₁ S₁) =
        firstVertex p₂ γ w ρ _ _ _ _ (1 / 48) z₂ S₂
      rw [hsite]
      exact map_firstVertex_image p₁ p₂ γ w ρ _ _ _ _ _ _ _ _ φ S₁ he ε εb hε
        hψ hψb hχ hχb (1 / 48) z₁ z₂ hforward hbackward
    · simp [levelZeroFirstFamily, card_image_of_injective _ hf, hX]
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

/-- Transport the native level-zero finite activity between different tori at arbitrary photon
fields. The remaining inputs are the first-localization geometry, its local first-family
values, the mass forms and the two shifts at the indicator parameters actually used.
There is no finite-activity equality hypothesis. -/
theorem map_levelZeroFiniteActivity_image
    {N₁ N₂ K₁ K₂ K₁' K₂' sc ℓ : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero K₁] [NeZero K₂]
    [NeZero K₁'] [NeZero K₂'] [NeZero ℓ]
    {s B₁ B₂ : Type*} [DecidableEq s] [Fintype s] [DecidableEq B₁] [DecidableEq B₂]
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₁)) (β₁ : (Fin 3 → ZMod N₁) → B₁)
    (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₂)) (β₂ : (Fin 3 → ZMod N₂) → B₂)
    (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod N₁) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N₁) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod N₂) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N₂) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (L : ℕ) (m' : ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) →
      LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) →
      LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ)
    (𝒳₁ : Finset (Finset (Fin 3 → ZMod K₁)))
    (𝒳₂ : Finset (Finset (Fin 3 → ZMod K₂)))
    (ζ₁ : (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))
    (ζ₂ : (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))
    (Φ : ExteriorAlgebra ℂ (((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)) →ₐ[ℂ]
      ExteriorAlgebra ℂ (((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)))
    {f : (Fin 3 → ZMod K₁) → (Fin 3 → ZMod K₂)} (hf : Function.Injective f)
    {g : (((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁)) →
      (((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂))}
    (hg : Function.Injective g) (Y : Finset (Fin 3 → ZMod K₁)) :
    let P₁ := fun X : Finset (Fin 3 → ZMod K₁) ↦
      ({c | Polymer.weakeningCells L c ⊆ X} : Finset
        (((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁)))
    let P₂ := fun X : Finset (Fin 3 → ZMod K₂) ↦
      ({c | Polymer.weakeningCells L c ⊆ X} : Finset
        (((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂)))
    let V₁ := fun i X t ↦ map (LinearMap.inr ℂ ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) _)
      (levelZeroFirstFamily (sc := sc) γ w ρ p₁ q Z₁ i X t)
    let V₂ := fun i X t ↦ map (LinearMap.inr ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) _)
      (levelZeroFirstFamily (sc := sc) γ w ρ p₂ q Z₂ i X t)
    let I₁ := fun X ↦ map (LinearMap.inr ℂ ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₁ sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)
    let I₂ := fun X ↦ map (LinearMap.inr ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₂ sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)
    let W₁ := fun t ↦ (fluctuationShift (pairMap
      (levelZeroFluctuationField (sc := sc) γ w ρ p₁ β₁ ℓ m Γ bL τ₁ q α L (ζ₁.1 + ζ₁.2) t)
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₁.1 + ζ₁.2) t))).toLinearMap
    let W₂ := fun t ↦ (fluctuationShift (pairMap
      (levelZeroFluctuationField (sc := sc) γ w ρ p₂ β₂ ℓ m Γ bL τ₂ q α L (ζ₂.1 + ζ₂.2) t)
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₂.1 + ζ₂.2) t))).toLinearMap
    (∀ U ⊆ Y,
      𝒳₂.filter (· ⊆ U.image f) = (𝒳₁.filter (· ⊆ U)).image (fun X ↦ X.image f)) →
    (∀ X ∈ 𝒳₁, X ⊆ Y → P₂ (X.image f) = (P₁ X).image g) →
    (∀ U ⊆ Y, ∀ X ∈ 𝒳₁, X ⊆ U →
        ((univ \ P₂ (X.image f)).powerset.filter
          (fun P ↦ X.image f ∪ P.biUnion (Polymer.weakeningCells L) = U.image f)) =
          ((univ \ P₁ X).powerset.filter
            (fun P ↦ X ∪ P.biUnion (Polymer.weakeningCells L) = U)).image (fun P ↦ P.image g)) →
    (∀ U ⊆ Y, ∀ i, ∀ X ∈ 𝒳₁, X ⊆ U → ∀ P ⊆ univ \ P₁ X,
        X ∪ P.biUnion (Polymer.weakeningCells L) = U → ∀ Q ⊆ P,
        Φ (V₁ i X (vertex (P₁ X) + ∑ j ∈ Q, Pi.single j 1)) =
          V₂ i (X.image f) (vertex ((P₁ X).image g) + ∑ j ∈ Q.image g, Pi.single j 1)) →
    (∀ X ∈ 𝒳₁, X ⊆ Y → Φ (I₁ X) = I₂ (X.image f)) →
    (∀ X ∈ 𝒳₁, X ⊆ Y → ∀ Q ⊆ Y \ X,
        ∀ x ∈ ({(firstActivity 𝒳₁ P₁ (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
          (fun _ ↦ LinearMap.id) V₁ X), I₁ X} : Set _),
        Φ (W₁ (vertex X + ∑ j ∈ Q, Pi.single j 1) x) =
          W₂ (vertex (X.image f) + ∑ j ∈ Q.image f, Pi.single j 1) (Φ x)) →
      Φ (levelZeroFiniteActivity γ w ρ p₁ β₁ ℓ m Γ bL τ₁ q α L m' Z₁ 𝒳₁ ζ₁ Y) =
        levelZeroFiniteActivity γ w ρ p₂ β₂ ℓ m Γ bL τ₂ q α L m' Z₂ 𝒳₂ ζ₂ (Y.image f) := by
  intro P₁ P₂ V₁ V₂ I₁ I₂ W₁ W₂ h𝒳 hP₀ hP hV hI hW
  have hfirst : ∀ U ⊆ Y,
      Φ (firstActivity 𝒳₁ P₁ (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
        (fun _ ↦ LinearMap.id) V₁ U) =
      firstActivity 𝒳₂ P₂ (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
        (fun _ ↦ LinearMap.id) V₂ (U.image f) := by
    intro U hUY
    simp only [firstActivity, LinearMap.id_apply, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    exact map_localize_image Φ.toAddMonoidHom hg 𝒳₁ P₁ _ (V₁ i) 𝒳₂ P₂ _ (V₂ i) U
      (fun X _ P _ h ↦ h ▸ subset_union_left)
      (fun X _ P _ h ↦ h ▸ subset_union_left)
      (fun X _ X' _ h ↦ (image_inj hf).1 h) (h𝒳 U hUY)
      (fun X hX hXU ↦ hP₀ X hX (hXU.trans hUY))
      (hP U hUY) (hV U hUY i)
  change Φ (finiteActivity 𝒳₁ P₁ _ (fun _ ↦ LinearMap.id) V₁ 𝒳₁ (fun X ↦ X)
    (fun X P ↦ X ∪ P) W₁ I₁ Y) =
      finiteActivity 𝒳₂ P₂ _ (fun _ ↦ LinearMap.id) V₂ 𝒳₂ (fun X ↦ X)
        (fun X P ↦ X ∪ P) W₂ I₂ (Y.image f)
  unfold finiteActivity
  refine map_localize_union_image Φ.toAddMonoidHom hf 𝒳₁ 𝒳₂ _ _ Y (h𝒳 Y subset_rfl) ?_
  intro X hX hXY Q hQ
  change Φ (secondFamily W₁ _ I₁ X _) = _
  simp only [secondFamily, map_add, map_sub,
    hW X hX hXY Q hQ _ (Set.mem_insert _ _),
    hW X hX hXY Q hQ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    hfirst X hXY, hI X hX hXY]

end AbelianGauge
