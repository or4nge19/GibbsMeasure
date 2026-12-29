/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverCopySignPullback
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube

/-!
# The link fields of two tori at the seam connections

QED3.tex 31a47c5 prop:rgcov-supported-rows l.13121–13124 (connections agreeing on the bonds
meeting `X̃`), at the link fields `e^{i q B_i}` of the connections `B_i = F_i + A_χ` with the seams
`A_χ` of a character with `e^{i q α_χ} = -1`, on site tori of sides `T ∣ T'`, `T' = J T`, `J` odd:
where the seam-free connections agree at a link, the link field of the top torus is the link field
of the smaller torus at the reduced link times the gauge link of the antiperiodic sign. This is
the hypothesis `hz` of `weakenedDiracPrimitive_apply_eq_signed_of_cover`
(`Renormalization/DiracPrimitiveSignedCover`) at the chain's connections, as used by
`weakenedDiracCell_apply_eq_copySign_mul_of_agree`
(`Renormalization/CoverFirstFamilyCopyLiftAgree`).

* `OddCover.linkPhaseC_add_chamberSeamField_signedPullback_apply_of_eq`,
  `OddCover.expLinkC_add_chamberSeamField_signedPullback_apply_of_eq`.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
  AffineSignedPerm
open scoped Kronecker NNReal

universe v

namespace AbelianGauge

namespace OddCover

/-- PREMISE, said first: `hF`, the seam-free connections agree at the link `(x, μ)`.
**The link field of the top torus at a link is the signed pullback of the link field of the
smaller torus** (QED3.tex 31a47c5 l.12925–12930, l.13121–13124): for a top side `T' = J T`, `J`
odd, and the seams of a character with `e^{i q α_χ} = -1`, `e^{i q (F₁ + A_χ)}` at the reduced
link times the gauge link `dσ` of the antiperiodic sign is `e^{i q (F₂ + A_χ)}` at the link. -/
theorem linkPhaseC_add_chamberSeamField_signedPullback_apply_of_eq {J T T' : ℕ} [NeZero J]
    [NeZero T] [NeZero T'] (hT : T' = J * T) (hTT : T ∣ T') (hJ : Odd J) {q : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (F₁ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ) {x : Fin 3 → ZMod T'} {μ : Fin 3}
    (hF : F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) hTT x, μ⟩) :
    linkPhaseC q (F₁ + chamberSeamField T αχ) (linkEquiv (torusReduce (Fin 3) hTT x, μ)) *
        (gaugeLinkField (ZMod.torusCast T')
          (fun x : Fin 3 → ZMod T' ↦ Circle.exp (Real.pi * (∑ μ, (x μ).val / T : ℕ)))
          (linkEquiv (x, μ)) : ℂ) =
      linkPhaseC q (F₂ + chamberSeamField T' αχ) (linkEquiv (x, μ)) := by
  have h := congrFun (linkPhaseC_chamberSeamField_signedPullback_of_eq hT hTT hJ hχ)
    (linkEquiv (x, μ))
  simp only [Pi.mul_apply, Equiv.symm_apply_apply, linkPhaseC_linkEquiv, Pi.add_apply, mul_add,
    Complex.exp_add] at h ⊢
  rw [h, hF]
  ring

/-- The statement of `linkPhaseC_add_chamberSeamField_signedPullback_apply_of_eq` for the link
fields `expLinkC` of the connections read on the cells (the form of `weakenedDiracCell`). -/
theorem expLinkC_add_chamberSeamField_signedPullback_apply_of_eq {J T T' : ℕ} [NeZero J]
    [NeZero T] [NeZero T'] (hT : T' = J * T) (hTT : T ∣ T') (hJ : Odd J) {q : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (F₁ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ) {x : Fin 3 → ZMod T'} {μ : Fin 3}
    (hF : F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) hTT x, μ⟩) :
    expLinkC q (fun c ↦ (F₁ + chamberSeamField T αχ) (LatticeLink.equivCubicalCell.symm c))
          (linkEquiv (torusReduce (Fin 3) hTT x, μ)) *
        (gaugeLinkField (ZMod.torusCast T')
          (fun x : Fin 3 → ZMod T' ↦ Circle.exp (Real.pi * (∑ μ, (x μ).val / T : ℕ)))
          (linkEquiv (x, μ)) : ℂ) =
      expLinkC q (fun c ↦ (F₂ + chamberSeamField T' αχ) (LatticeLink.equivCubicalCell.symm c))
        (linkEquiv (x, μ)) :=
  linkPhaseC_add_chamberSeamField_signedPullback_apply_of_eq hT hTT hJ hχ F₁ F₂ hF

end OddCover

end AbelianGauge
