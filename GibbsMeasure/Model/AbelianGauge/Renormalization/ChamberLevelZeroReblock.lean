/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockPhase

/-!
# The outgoing sums of the level-zero step

The first step of the reblocking of `E_0^det + E_0^*(m, 0)` into `𝓔⁺` (QED3.tex 31a47c5
thm:rgnl-current-step at `k = 0`, l.12730–12733, `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)`; proof
l.12833–12835: "Each fine polymer has exactly one outgoing reblocking polymer. Thus the three
activity sums combine into the outgoing `𝓔⁺`"; at `k = 0` the incoming activity is `0`, so two
sums remain). With the fine polymers `𝒫_0` (the wall-connected polymers of `(ℤ/L K')³`), the
outgoing ones `𝒫_1 = connectedPolymers K'` and the classes `X̄^L = X.image (torusCoarse L K')`
(eq:rg-reblocking-definition l.9594–9599, eq:rg-reblocked-sum l.10205–10211), the outgoing activity
of `exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace` (the carrier's
`𝓛δE_0^det + E_0^*(m, 0)`) summed over `𝒫_1` is the sum over `𝒫_0` of `δE_0^det` at the scaled
pair plus the block scaling `S_L` of the sum over `𝒫_0` of `E_0^#` at the scaled pair translated
by the seam.

* `AbelianGauge.sum_levelZeroStepActivity_connectedPolymers`: that identity (no premise).

The `k ≥ 1` statement `sum_stepActivity_connectedPolymers` is about `stepActivity` (one generator
map for the three summands, the adjusted input activity); the level-zero `𝓔⁺` has two summands
with two maps (`f` and `chamberLegScaling`) and is not a `stepActivity`, so this file applies
`Extraction.sum_reblockFamily` directly. Not stated here: `ev = ev' S_L` at level zero
(l.12831–12832), the identification of the determinant terms with those of the determinant
quotient, and the assembly into the exponent of the step.

## References

* QED3.tex (31a47c5): l.9594–9599, l.10205–10211, l.12509–12515, l.12645–12653, l.12730–12733,
  l.12831–12836.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace

section LevelZeroReblock

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The two activity sums of the level-zero step combine into the outgoing activity**
(QED3.tex 31a47c5 l.12833–12835 at `k = 0`, with `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)` of l.12730–12733,
eq:rg-reblocked-sum l.10205–10211 and eq:rgnl-scaled-correction l.12511–12515). A THEOREM (no
premise): for the wall-connected polymers `𝒳'` of `(ℤ/L K')³`, every generator map `f`, every
determinant family `E^d` and all data of `levelZeroScaledCorrection`, at every outgoing pair `ζ`,
`∑_{Y ∈ 𝒫_1} (𝓛δE^det + E_0^*)(Y; ζ) = Σ_{X ∈ 𝒫_0} δE^det(X; ζ_L) +
S_L Σ_{X ∈ 𝒫_0} E_0^#(X; ζ_L.1 + A_χ, ζ_L.2)`, `ζ_L = connectionScale L (L^0) (M K') ζ`,
`S_L = chamberLegScaling`, `A_χ` the seam of `α_χ` (`Extraction.sum_reblockFamily` for each
summand; every fine polymer has one class in `𝒫_1`, `image_connectedPolymers_subset`). -/
theorem sum_levelZeroStepActivity_connectedPolymers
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
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳' : ∀ X, X ∈ 𝒳' ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) :
    ∑ Y ∈ connectedPolymers K',
        (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K')) f
            (connectionScale L (L ^ 0) (M * K'))
            (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ +
          levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' Y ζ) =
      algebraMap ℂ _ (∑ X ∈ 𝒳', determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ)) +
        ExteriorAlgebra.map
          (chamberLegScaling (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring)
            (show L ^ 0 * M ≤ L * L ^ 0 * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (∑ X ∈ 𝒳', levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X
            ((connectionScale L (L ^ 0) (M * K') ζ).1 + fun l ↦
              ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
                (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
              (connectionScale L (L ^ 0) (M * K') ζ).2)) := by
  have hmaps : ∀ X ∈ 𝒳', X.image (torusCoarse L K') ∈ connectedPolymers K' := fun X hX ↦
    image_connectedPolymers_subset L K'
      (mem_image_of_mem _ (mem_connectedPolymers.2 ((h𝒳' X).1 hX)))
  rw [sum_add_distrib, levelZeroScaledCorrection, sum_reblockFamily _ _ _ _ _ hmaps,
    sum_reblockFamily _ _ _ _ _ hmaps, ← map_sum (algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))),
    AlgHom.commutes]

end LevelZeroReblock

end AbelianGauge
