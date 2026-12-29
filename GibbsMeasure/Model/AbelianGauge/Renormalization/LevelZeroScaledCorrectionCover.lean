/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily

/-!
# Reblocking the level-zero logarithm comparison

Premise (ii) of `ChamberFlowPairAgreeOneDet` is reduced to agreement of the incoming logarithms,
including each torus's own seam translation. This is the reblocking operation in the proof of
QED3.tex 31a47c5, thm:rgcov-step-comparison, l.13295–13313, at level zero. It is an instance of
`agreeOnFlat_reblockFamily_chamberLegScaling` at the existing `levelZeroScaledCorrectionOf`.

The two photon families are binders. The logarithm-agreement premise is not proved in this file;
at the chamber data it is the theorem `agreeOnFlat_levelZeroFluctuationLogarithmOf_chamber`
(`Renormalization/LevelZeroLogarithmCoverAgreement`). In particular the seam-free covariance
comparison is not substituted for a comparison at the seam. At the native top family and the
projected reference family this gives premise (ii), now the theorem
`agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily`
(`Renormalization/LevelZeroScaledCorrectionAgreement`), and with it the agreement at level one
with no premise beyond the frame of the reduction:
`exists_chargeCeiling_chamberFlowPairAgree_one_projected`
(`Renormalization/ChamberFlowPairAgreeOneProjected`).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

/-- Agreement of the incoming level-zero logarithms at their seam-translated connections implies
agreement of the scaled corrections. The index `a : Fin 2` labels the two tori, whose data and
photon coordinate types may differ. The domains are arbitrary and scaling must map each outgoing
domain into its incoming domain. This is a reduction, with the logarithm agreement as a premise. -/
theorem agreeOnFlat_levelZeroScaledCorrectionOf_of_logarithm
    {L M : ℕ} [NeZero L] [NeZero M] (K : Fin 2 → ℕ) [∀ a, NeZero (K a)]
    [∀ a, LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K a))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [∀ a, LinearOrder (ActivityLeg (L * L ^ 0 * (M * K a)) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [∀ a, LinearOrder (ChamberSite (L ^ 0 * (L * (M * K a))) × (Fin 2 ⊕ Fin 2))]
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : ∀ a, (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K a)))))
    {B : Fin 2 → Type*} [∀ a, DecidableEq (B a)]
    (β : ∀ a, (Fin 3 → ZMod (L ^ 0 * (L * (M * K a)))) → B a)
    (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : ∀ a, (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K a)))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K a)))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ)
    (𝒳 𝒴 Λ : ∀ a, Finset (Finset (Fin 3 → ZMod (L * K a))))
    {κb : Fin 2 → Type*} [∀ a, Fintype (κb a)]
    (Z : ∀ a, ((Fin 3 → ZMod (M * K a)) × κb a ⊕
        NoncentralFace (Fin 3) L (M * K a) → ℝ) →
      ((Fin 3 → ZMod (L * K a)) ⊕ (Fin 3 → ZMod (K a)) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K a)))) (Fin 3) → ℂ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ∀ a, ActivityLeg (L ^ 0 * (L * (M * K a))) (L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [∀ a, Fact (∀ j, 0 < wl a j)]
    [∀ a, Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) (wl a)
      (ofLex g : (((ChamberSite (L ^ 0 * (L * (M * K a)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom : ∀ a, Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K a)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K a)))) (Fin 3) → ℂ)))
    (dom' : ∀ a, Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K a))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K a))) (Fin 3) → ℂ)))
    (hdom : ∀ a ζ, ζ ∈ dom' a → connectionScale L (L ^ 0) (M * K a) ζ ∈ dom a)
    {r : ℕ} (hr : 2 ≤ r)
    (hlog : AgreeOnFlat (L ^ 0 * M) r
      (fun X (ζ : dom 0) ↦ levelZeroFluctuationLogarithmOf γ w ρ (p 0) (β 0) ℓ m Γ bL (τ 0)
        q α m' (𝒳 0) (Z 0) p₀ (wl 0) (𝒴 0) (Λ 0) X
        (ζ.1.1 + fun l ↦ ((CubicalCochain.seam
          (n := fun _ ↦ L ^ 0 * (L * (M * K 0))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
          ζ.1.2))
      (fun X (ζ : dom 1) ↦ levelZeroFluctuationLogarithmOf γ w ρ (p 1) (β 1) ℓ m Γ bL (τ 1)
        q α m' (𝒳 1) (Z 1) p₀ (wl 1) (𝒴 1) (Λ 1) X
        (ζ.1.1 + fun l ↦ ((CubicalCochain.seam
          (n := fun _ ↦ L ^ 0 * (L * (M * K 1))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
          ζ.1.2))) :
    AgreeOnFlat (L * L ^ 0 * M) r
      (fun X (ζ : dom' 0) ↦ levelZeroScaledCorrectionOf γ w ρ (p 0) (β 0) ℓ m Γ bL (τ 0)
        q α αχ m' (𝒳 0) (Z 0) p₀ (wl 0) (𝒴 0) (Λ 0) (connectedPolymers (L * K 0)) X ζ.1)
      (fun X (ζ : dom' 1) ↦ levelZeroScaledCorrectionOf γ w ρ (p 1) (β 1) ℓ m Γ bL (τ 1)
        q α αχ m' (𝒳 1) (Z 1) p₀ (wl 1) (𝒴 1) (Λ 1) (connectedPolymers (L * K 1)) X ζ.1) := by
  exact agreeOnFlat_reblockFamily_chamberLegScaling (n := L ^ 0) (L := L) (M := M)
    (Nc₁ := K 0) (Nc₂ := K 1) (Nu₁ := M * K 0) (Nu₂ := M * K 1) hr α
    (hdom 0) (hdom 1) hlog

end AbelianGauge
