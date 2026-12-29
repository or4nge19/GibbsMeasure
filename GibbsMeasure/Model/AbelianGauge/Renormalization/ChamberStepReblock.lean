/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDensityScaling

/-!
# The outgoing sums of the step at the chamber data

Route step B6 of the proof of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12833–12836): "Each fine
polymer has exactly one outgoing reblocking polymer. Thus the three activity sums combine into the
outgoing `𝓔⁺`, and the two scalar external sums combine into eq:rgnl-external-scalar-map."
The fine polymers are `𝒫_k = connectedPolymers (L K')`, the outgoing ones
`𝒫_{k+1} = connectedPolymers K'`, the reblocking `X ↦ X̄^L = X.image (torusCoarse L K')`
(`image_connectedPolymers`: it maps `𝒫_k` onto `𝒫_{k+1}`).

* `sum_connectedPolymers_fiberwise_torusCoarse`: every fine polymer lies in exactly one class
  `X̄^L = L Y` of an outgoing polymer, so the sums over the classes add up to the sum over `𝒫_k`.
* `sum_stepActivity_connectedPolymers`: `∑_{Y ∈ 𝒫_{k+1}} 𝓔⁺(Y; ζ) =
  S_L ∑_{X ∈ 𝒫_k} ((R𝓔)^nat + δE^det + E^♯)(X; ζ_L)` for every block scaling `S_L`, connection
  scaling `ζ ↦ ζ_L`, selector, small polymers, signs, chain images and families (in particular at
  the data of the frozen step identity).
* `sum_chamberExternalStep_connectedPolymers`: `∑_{Y ∈ 𝒫_{k+1}} 𝔓_{k+1}(Y, 𝒞') =
  ∑_{X ∈ 𝒫_k} 𝔓_k(X, 𝒞'_L) + ∑_{X ∈ 𝒫_k} E_k^det(X, 𝒞'_L)`.

The first sentence of the same lines (l.12831–12832, `ev = ev' S_L`: the level-`k` evaluation at
the inserted fields is the level-`k + 1` evaluation after the block scaling) is a separate
identity of the evaluation maps; it is not stated in this file.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

open Extraction Polymer

section Classes

variable (L : ℕ) [NeZero L] (K' : ℕ) [NeZero K']

/-- **Each fine polymer has exactly one outgoing reblocking polymer** (QED3.tex 31a47c5
l.12833–12834): for every family `f` on `𝒫_k = connectedPolymers (L K')`, the sum over the outgoing
polymers `Y ∈ 𝒫_{k+1} = connectedPolymers K'` of the sums over their classes `X̄^L = L Y` is the
sum over `𝒫_k` (`image_connectedPolymers_subset`, `Finset.sum_fiberwise_of_maps_to`). -/
theorem sum_connectedPolymers_fiberwise_torusCoarse {R : Type*} [AddCommMonoid R]
    (f : Finset (Fin 3 → ZMod (L * K')) → R) :
    ∑ Y ∈ connectedPolymers K',
        ∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y, f X =
      ∑ X ∈ connectedPolymers (L * K'), f X :=
  sum_fiberwise_of_maps_to
    (fun _ hX ↦ image_connectedPolymers_subset L K' (mem_image_of_mem _ hX)) f

end Classes

section Step

variable (L : ℕ) [NeZero L] (K' : ℕ) [NeZero K']

/-- **The three activity sums combine into the outgoing activity** (QED3.tex 31a47c5
l.12833–12835, with eq:rgnl-full-step l.12651–12653 and RN1's reblocked sum): with the fine
polymers `𝒫_k = connectedPolymers (L K')` and the classes `X̄^L = X.image (torusCoarse L K')`, the
outgoing activity `𝓔⁺ = stepActivity …` summed over `𝒫_{k+1} = connectedPolymers K'` is the block
scaling `S_L = map f` of the sum over `𝒫_k` of `(R𝓔)^nat + δE^det + E^♯` at the scaled connections
`ζ_L = scale ζ`, for every cube map, generator maps, pair-part selector `P`, small polymers `𝒮`,
extraction weight `ν`, signs `σ`, chain images `img`, determinant family `E^d` and families
`E^♯`, `𝓔` (in particular at the data of the frozen step identity: the selector of
`chamberContraction`, `chamberChainImg`, `chamberLegScaling`, `connectionScale`,
`smallPolymers (L K') L`, `polymerLiftSign`, `chamberDeterminantTerm`,
`chamberActivityLogarithm`). -/
theorem sum_stepActivity_connectedPolymers {A A' G J V s : Type*} [Fintype G] [LinearOrder G]
    [Fintype V] [Fintype s] [NormedAddCommGroup A] (cube : V → Fin 3 → ZMod (L * K'))
    (ψ ψb : V × s → G) (P : Finset G → Prop) [DecidablePred P] (f : (G → ℂ) →ₗ[ℂ] (J → ℂ))
    (scale : A' → A × A) (𝒮 : Finset (Finset (Fin 3 → ZMod (L * K')))) (ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * K')) → V → ℂ)
    (img : Finset (Fin 3 → ZMod (L * K')) → A × A → G → G → ℂ)
    (Ed : Finset (Fin 3 → ZMod (L * K')) → A → ℂ)
    (Esharp 𝓔 : Finset (Fin 3 → ZMod (L * K')) → A × A → ExteriorAlgebra ℂ (G → ℂ)) (ζ : A') :
    ∑ Y ∈ connectedPolymers K', stepActivity cube ψ ψb P (connectedPolymers (L * K'))
        (fun X ↦ X.image (torusCoarse L K')) f scale 𝒮 ν σ img Ed Esharp 𝓔 Y ζ =
      map f (∑ X ∈ connectedPolymers (L * K'),
        (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔) X (scale ζ) +
          algebraMap ℂ _ (determinantShift Ed X (scale ζ)) + Esharp X (scale ζ))) :=
  sum_stepActivity cube ψ ψb P _ _ f scale 𝒮 ν σ img Ed Esharp 𝓔
    (fun _ hX ↦ image_connectedPolymers_subset L K' (mem_image_of_mem _ hX)) ζ

end Step

section External

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The two scalar external sums combine into the external scalar map** (QED3.tex 31a47c5
l.12835–12836, eq:rgnl-external-scalar-map l.12659–12663): over the outgoing polymers
`𝒫_{k+1} = connectedPolymers K'`, `∑_Y 𝔓_{k+1}(Y, 𝒞') = ∑_{X ∈ 𝒫_k} 𝔓_k(X, 𝒞'_L) +
∑_{X ∈ 𝒫_k} E_k^det(X, 𝒞'_L)`, `𝒫_k = connectedPolymers (L K')` (`sum_chamberExternalStep`,
`image_connectedPolymers`). -/
theorem sum_chamberExternalStep_connectedPolymers (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (c : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    ∑ Y ∈ connectedPolymers K',
        chamberExternalStep ρ L M K' k m q αχ (connectedPolymers (L * K')) 𝔓 Y c =
      ∑ X ∈ connectedPolymers (L * K'), 𝔓 X (connectionScale L (L ^ k) (M * K') (c, 0)).1 +
        ∑ X ∈ connectedPolymers (L * K'), externalDeterminant
          (chamberDeterminantTerm ρ L M K' k m q αχ) X
          (connectionScale L (L ^ k) (M * K') (c, 0)).1 := by
  have h := sum_chamberExternalStep (ρ := ρ) k m q αχ (connectedPolymers (L * K')) 𝔓 c
  rwa [image_connectedPolymers] at h

end External

end AbelianGauge
