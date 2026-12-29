/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators

/-!
# The adjustment `(·)^nat` of the step at the chamber data

The outgoing activity of the step (QED3.tex 31a47c5 eq:rgnl-full-step l.12651–12653,
`𝓔⁺ = 𝓛(R𝓔)^nat + 𝓛δE^det + E^*`) is the carrier's `Extraction.stepActivity`, whose remainder
`R`, adjustment `(·)^nat` (the pair part `P` and the chain images `img`) and small polymers `𝒮`
are arguments. Their chamber instance is lane C9's `chamberContraction`
(R/NormalizedMembership: `𝓛(R𝓔)^nat` with the selector of the pair part
`S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false` and the chain images `chamberChainImg`, on the
small polymers `d_M(X) ≤ L` of `𝒳`; RV74 F1). This file pins `stepActivity` to it:

* `filter_connectedPolymers_size_le`: the small polymers of `𝒫_k` (l.8551, l.9410–9419:
  `(R𝓔)^nat` changes `𝓔^{[2,0]}` on the small polymers only) are the carrier's `smallPolymers`;
* `stepActivity_eq_chamberContraction`: at the selector and the chain images, the first summand
  of `stepActivity` on `𝒫_k` is `chamberContraction`, so lane C9's contraction and membership
  theorems apply to it.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

open Extraction Polymer

/-- **The small polymers of `𝒫_k`** (QED3.tex 31a47c5 l.8551, l.9410–9419): the polymers of the
cube torus `(ℤ/K)³` of size `d_M(X) ≤ L` (the filter of `chamberContraction`) are the
wall-connected sets of free tree length at most `L` (`smallPolymers`); the free tree length of a
wall-connected set is finite (`torusFreeTreeLength_ne_top`). -/
theorem filter_connectedPolymers_size_le (K L : ℕ) [NeZero K] :
    (connectedPolymers K).filter (fun X ↦ size K X ≤ L) = smallPolymers K L := by
  ext X
  simp only [mem_filter, mem_connectedPolymers, mem_smallPolymers]
  refine and_congr_right fun hc ↦ ?_
  rw [size, ← ENNReal.toReal_natCast L, ENNReal.toReal_le_toReal
    (torusFreeTreeLength_ne_top hc) (ENNReal.natCast_ne_top L)]

section Step

variable (L : ℕ) [NeZero L] (k M K' : ℕ) [NeZero M] [NeZero K'] {s : Type*} [Fintype s]
  [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s)]

/-- **The outgoing activity at the chamber adjustment** (QED3.tex 31a47c5 eq:rgnl-full-step
l.12651–12653; RN1's `(R𝓔)^nat`, eq:rg-adjustment-definition l.9410–9419, with the chain images
of l.9371–9388): with the pair-part selector `S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false`
and the chain images `chamberChainImg` at the charge `q`, the Hölder exponent `α` and the signs
`σ`, on `𝒫_k = connectedPolymers (L K')` with the small polymers `smallPolymers (L K') L`, the
outgoing activity `stepActivity` is `chamberContraction` (lane C9's `𝓛(R𝓔)^nat`) plus the
reblocked determinant shift and the reblocked `E^♯` (`stepActivity_eq`). -/
theorem stepActivity_eq_chamberContraction (q α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * K')) → ChamberSite (L ^ k * (L * (M * K'))) → ℂ)
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (Esharp 𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s ×ₗ Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)) :
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s ×ₗ
        Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
        (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s ×ₗ Fin 2) ↦
          S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
        (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L) ν σ
        (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
          (L ^ k) q α σ X ζ) Ed Esharp 𝓔 Y ζ =
      chamberContraction (rfl : M * K' = M * K') q α ν σ (connectedPolymers (L * K')) 𝓔 Y ζ +
        algebraMap ℂ _ (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
          determinantShift Ed X (connectionScale L (L ^ k) (M * K') ζ)) +
        reblockFamily (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ k) (M * K')) Esharp Y ζ := by
  rw [stepActivity_eq, chamberContraction, filter_connectedPolymers_size_le]
  convert rfl

end Step

end AbelianGauge
