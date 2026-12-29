/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionGauge

/-!
# Legs, read-locality, balance and gauge covariance of `E_0^*` at a photon fluctuation family

The leg, read-locality, balance and gauge clauses of `E_0^* ∈ K_1^{x,ℂ}` (QED3.tex 31a47c5
l.8613–8664 at level `1`; prop:rgnl-scaled-correction l.12525–12544 at `k = 0`) for the objects
`levelZeroFluctuationLogarithmOf` and `levelZeroScaledCorrectionOf` at a family `Z` of box
coordinates and photon parameters. The source proofs (`LevelZeroScaledCorrectionLocality`,
`LevelZeroScaledCorrectionGauge`) keep the photon field fixed and read no property of it, so each
statement here is its source with `Z` in the place of the torus's own family and no premise on
`Z`.

## Main results

* `isLocal_levelZeroScaledCorrectionOf`, `isReadLocal_levelZeroScaledCorrectionOf`,
  `repr_levelZeroScaledCorrectionOf_eq_zero_of_card_ne`: legs, read-locality, balance;
* `isGaugeCovariant_levelZeroScaledCorrectionOf`: gauge covariance.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm

namespace AbelianGauge

open Extraction Localization

section LevelZeroLogLegsOf

open WeightedEven

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
  (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ)

/-- **`E_0^#(X)` at a family has only the activity legs admissible for `X`**
(`levelZeroFluctuationLogarithm_mem_supportAlg_isActivityLeg` with the family `Z`; no property of
`Z` is read). -/
theorem levelZeroFluctuationLogarithmOf_mem_supportAlg_isActivityLeg
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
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
    levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X ζ ∈
      supportAlg ℂ
        {ξ : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s | IsActivityLeg p sc K X ξ} := by
  unfold levelZeroFluctuationLogarithmOf
  refine fluctuationActivity_mem_supportAlg_of_subset (Real.sqrt 48) _ _ wl _ _ Λ X ζ
    fun t ht Φ ↦ ?_
  exact (Subalgebra.mem_toSubmodule _).1 (val_liftContinuous_mem (S := Subalgebra.toSubmodule _)
    (fun z ↦ (Subalgebra.mem_toSubmodule _).2
      (levelZeroFiniteActivity_mem_adjoin_isActivityLeg γ w ρ p β ℓ m Γ bL τ q α L m' _ 𝒳 ζ ht))
    Φ)

/-- **The leg clause for `E_0^#` at a family** (`isLocal_levelZeroFluctuationLogarithm` with
the family `Z`). -/
theorem isLocal_levelZeroFluctuationLogarithmOf
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) :
    IsLocal (activityLegs p sc K) fun X ζ ↦
      levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X ζ := by
  intro X ζ
  have h := mem_adjoin_gen_of_mem_supportAlg
    (levelZeroFluctuationLogarithmOf_mem_supportAlg_isActivityLeg γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z
      p₀ wl 𝒴 Λ X ζ)
  exact h

/-- **The balance clause for `E_0^#` at a family**
(`levelZeroFluctuationLogarithm_repr_eq_zero_of_card_ne` with the family `Z`). -/
theorem levelZeroFluctuationLogarithmOf_repr_eq_zero_of_card_ne
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (m' : ℂ)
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
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (S : Finset (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (levelZeroFluctuationLogarithmOf γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X ζ) S = 0 := by
  obtain ⟨Dκ, hDκ⟩ := exists_apply_eq_mul fun g : (ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ
    Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨DG, hDG⟩ := exists_apply_eq_mul fun g : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ
    Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  unfold levelZeroFluctuationLogarithmOf
  refine repr_fluctuationActivity_eq_zero_of_card_ne (Real.sqrt 48) _ _ wl _ _
    (fun ζ' t Φ S' hS' ↦ ?_) Λ X ζ S hS
  exact (map_eq_self_iff_repr_eq_zero_of_card_ne _ _ (prodMap_reindex_basis_of_apply_eq_mul
    (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2) hDκ hDG) _).1
    ((AlgHom.mem_equalizer _ _ _).1 (val_liftContinuous_mem
      (S := Subalgebra.toSubmodule (AlgHom.equalizer (map (Dκ.prodMap DG)) (AlgHom.id ℂ _)))
      (fun z ↦ (AlgHom.mem_equalizer _ _ _).2
        (map_levelZeroFiniteActivity_of_apply_eq_mul γ w ρ p β ℓ m Γ bL τ q α L hDκ hDG m' _ 𝒳
          ζ' t.1)) Φ)) S' hS'

end LevelZeroLogLegsOf

section LevelZeroScaledLegsOf

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The leg clause of `E_0^* ∈ K_1^{x,ℂ}` at a family** (`isLocal_levelZeroScaledCorrection`
with the family `Z`; QED3.tex 31a47c5 l.8613–8614 at level `1`). -/
theorem isLocal_levelZeroScaledCorrectionOf
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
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
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    IsLocal (activityLegs ((Int.castAddHom (ZMod (L * L ^ 0 * (M * K')))).compLeft (Fin 3))
        (L * L ^ 0 * M) K')
      (levelZeroScaledCorrectionOf γ w ρ (ZMod.torusCast _) β ℓ m Γ bL τ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ
        𝒳') := by
  have hE := isLocal_levelZeroFluctuationLogarithmOf γ w ρ (ZMod.torusCast _) β ℓ m Γ bL τ q α m'
    𝒳 Z p₀ wl 𝒴 Λ
  unfold levelZeroScaledCorrectionOf
  refine isLocal_reblockFamily (legs := activityLegs (ZMod.torusCast _) (L ^ 0 * M) (L * K'))
    _ _ _ _ (fun X _ g hg j hj ↦ ?_) (fun X ζ ↦ hE X _)
  rw [eq_of_chamberLegScaling_single_ne_zero _ _ _ _ hj]
  exact scaleLeg_mem_activityLegs (n := L ^ 0) (Nu := M * K') (Nc := K') rfl _ _ hg

/-- **The balance clause of `E_0^* ∈ K_1^{x,ℂ}` at a family**
(`repr_levelZeroScaledCorrection_eq_zero_of_card_ne` with the family `Z`). -/
theorem repr_levelZeroScaledCorrectionOf_eq_zero_of_card_ne
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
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
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (S : Finset (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (levelZeroScaledCorrectionOf γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳' Y ζ) S =
        0 := by
  obtain ⟨D₂, hD₂⟩ := exists_apply_eq_mul fun g : ActivityLeg (L ^ 0 * (L * (M * K')))
    (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  obtain ⟨D₃, hD₃⟩ := exists_apply_eq_mul fun g : ActivityLeg (L * L ^ 0 * (M * K'))
    (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (if (ofLex g).2 = 0 then 2 else 2⁻¹ : ℂ)
  unfold levelZeroScaledCorrectionOf
  exact repr_reblockFamily_eq_zero_of_card_ne _ _ hD₂ hD₃
    (chamberLegScaling_comp_of_apply_eq_mul _ _ _ _ hD₂ hD₃) _
    (fun X ζ' S' hS' ↦ levelZeroFluctuationLogarithmOf_repr_eq_zero_of_card_ne γ w ρ p β ℓ m Γ bL
      τ q α m' 𝒳 Z p₀ wl 𝒴 Λ X _ S' hS') Y ζ S hS

end LevelZeroScaledLegsOf

section LevelZeroReadOf

open EuclideanSpace

/-- **`E_0^#` at a family reads the connection pair only near its polymer**
(`levelZeroFluctuationLogarithm_congr_of_meets` with the family `Z`). -/
theorem levelZeroFluctuationLogarithmOf_congr_of_meets {L M K K' sc : ℕ} [NeZero L] [NeZero M]
    [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * (M * K'))) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * (M * K'))) (hsc : 4 * L < sc) (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)}
    (h : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3),
      (cubeIndex sc K l.site ∈ X ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X) →
        (ζ.1 + ζ.2) l = (ζ'.1 + ζ'.2) l) :
    levelZeroFluctuationLogarithmOf γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 Z p₀ wl 𝒴 Λ X ζ =
      levelZeroFluctuationLogarithmOf γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 Z p₀ wl 𝒴 Λ X ζ' := by
  unfold levelZeroFluctuationLogarithmOf fluctuationActivity
  refine congrArg _ (fluctuationLogarithm_congr _ _ _ _ _ Λ X fun t ht ↦ ?_)
  dsimp only
  refine congrArg _ (funext fun z ↦ ?_)
  exact levelZeroFiniteActivity_congr_of_meets (N' := M * K') γ w ρ m Γ bL q α hL hNK hdvd hodd
    hN3 hsc m' _ 𝒳 fun l hl ↦ h l (Or.imp (fun h' ↦ ht h') (fun h' ↦ ht h') hl)

/-- **The read-locality clause of `E_0^* ∈ K_1^{x,ℂ}` at a family**
(`isReadLocal_levelZeroScaledCorrection` with the family `Z`). -/
theorem isReadLocal_levelZeroScaledCorrectionOf {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (hL : Odd L)
    (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K'))) (hsc : 4 * L < L ^ 0 * M) (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    IsReadLocal (fun Y ζ ζ' ↦ AgreeOnMeets (cubeIndex (L * L ^ 0 * M) K') Y ζ ζ')
      (levelZeroScaledCorrectionOf γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ 𝒳') := by
  unfold levelZeroScaledCorrectionOf
  refine isReadLocal_reblockFamily
    (rd := fun X p p' ↦ AgreeOnMeets (cubeIndex (L ^ 0 * M) (L * K')) X p p') _ _ _
    (fun X _ ζ ζ' h ↦ agreeOnMeets_connectionScale rfl h) fun X p p' h ↦ ?_
  exact levelZeroFluctuationLogarithmOf_congr_of_meets (K := L * K') γ w ρ m Γ bL q α hL (by ring)
    hdvd hodd hN3 hsc m' 𝒳 Z p₀ wl 𝒴 Λ X fun l hl ↦ by
      simp only [Pi.add_apply, (h l hl).1, (h l hl).2]

end LevelZeroReadOf

section LevelZeroGaugeOf

open EuclideanSpace

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
  (Γ : Matrix s s ℂ) (bL q α : ℝ)

/-- **eq:rgnl-gauge-symmetry for `E_0^#` at a family**
(`isGaugeCovariant_levelZeroFluctuationLogarithm` with the family `Z`; QED3.tex 31a47c5
l.12261–12270 at `k = 0`; no property of `Z` is read). -/
theorem isGaugeCovariant_levelZeroFluctuationLogarithmOf
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * (M * K'))) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * (M * K'))) (hsc : 4 * L < sc) (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (R : ℕ)
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))) :
    IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R (cubeIndex sc K)) dom
      (levelZeroFluctuationLogarithmOf γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 Z p₀ wl 𝒴 Λ) :=
  isGaugeCovariant_fluctuationActivity_liftContinuous wl (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Pi.single · 1) q _ _ _ _ dom
    (fun _ _ h ↦ nearLinks_subset_of_subset _ _ h)
    (fun lam ↦ map_gaugeSubst_barSign_gaussianForm_diagonal q
      (fun t : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦ t.1.1) lam _)
    (fun lam ↦ det_gaugeSubst_barSign q
      (fun t : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦ t.1.1) lam)
    Subtype.val _ Λ fun _ lam lam' p _ p₁ _ h₁ h₂ _ ↦
      map_prodMap_gaugeSubst_levelZeroFiniteActivity_of_meets (N' := M * K') γ w ρ m Γ bL q α hL
        hNK hdvd hodd hN3 hsc m' _ 𝒳 (lam + lam') (ζ := p) (ζ₁ := p₁) fun l hl ↦ by
          simp only [Pi.add_apply, h₁ l (mem_nearLinks_of_meets R hl),
            h₂ l (mem_nearLinks_of_meets R hl), map_add, Complex.ofReal_add]
          ring

end LevelZeroGaugeOf

section LevelZeroScaledGaugeOf

open EuclideanSpace

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The gauge clause of `E_0^* ∈ K_1^{x,ℂ}` at a family**
(`isGaugeCovariant_levelZeroScaledCorrection` with the family `Z`). -/
theorem isGaugeCovariant_levelZeroScaledCorrectionOf
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (hL : Odd L)
    (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K'))) (hsc : 4 * L < L ^ 0 * M) (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (R' : ℕ)
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R' (cubeIndex (L * L ^ 0 * M) K')) dom'
      (levelZeroScaledCorrectionOf γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α αχ m' 𝒳 Z p₀ wl 𝒴 Λ
        𝒳') := by
  have hE := isGaugeCovariant_levelZeroFluctuationLogarithmOf (K := L * K') γ w ρ m Γ bL q α hL
    (by ring) hdvd hodd hN3 hsc m' 𝒳 Z p₀ wl 𝒴 Λ 0 Set.univ
  unfold levelZeroScaledCorrectionOf
  refine isGaugeCovariant_reblockFamily_chamberLegScaling rfl (Nat.zero_le R') q α 𝒳'
    (dom := Set.univ) (fun _ _ ↦ Set.mem_univ _) fun X lam lam' p _ p₁ _ h₁ h₂ ↦
      hE X lam lam' _ (Set.mem_univ _) _ (Set.mem_univ _) (fun l hl ↦ ?_) h₂
  simp only [Pi.add_apply, h₁ l hl]
  ring

end LevelZeroScaledGaugeOf

end AbelianGauge
