/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPenalizedDefect
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.PolymerImage

/-!
# Theorem F at the operators of the chain: the polymer kernels grouped by projection

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054), whose polymer families are
`Õ(X) = ∑_{p X' = X} O₂(X')` (l.12965–12972). At the chain's operators and under the deeper
window `3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J_c`, the sum of the polymer kernels `S'(Z)` of the cover over
the supports `Z` that project onto `Z₁` is the `fermionSign`-weighted image of the polymer kernel
of the smaller torus at `Z₁`, for cube supports of the corners compatible with the projection.
REDUCTION on the summability of the two walk series at the supports (premises `hS`, `hS₁`).

* `OddCover.isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC`: the polymer level.

Not compiled here (owed for theorem F): the summability premises at the chain. They follow from
the bounds `‖∑_k P_k‖ ≤ C`, `‖∑_k T_k‖ ≤ q < 1` in one weighted row norm on EACH torus
(`Matrix.summable_polymerKernel`); `exists_perturbedPolymerKernel_spec` gives such bounds with
constants uniform in the volume, under its smallness hypotheses at the data of each torus.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] {Jc sc : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq Bc] [Finite Bc] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₂]
  [Finite Bc₂] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **Theorem F at the polymer level, at the chain's operators** (REDUCTION, premises first:
`hS`, `hS₁`, the summability of the walk series of the cover at every support and of the smaller
torus at `Z₁`; ROUTE NOTE: theorem F is not in the print; ALTERNATIVE PROOF of the fermion half of
prop:rgcov-projected-system, narrower than the print). At the data of
`isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC` (the deeper window included)
and for cube supports `X₂` of the corners of the cover and `X₁` of the corners of the smaller
torus with `X₁ (p k) = q '' X₂ k` (at singletons, `p = q = siteProj`, by `Finset.image_singleton`),
the sum of the polymer kernels `S'₂(Z)` of the cover over the supports `Z` with `q '' Z = Z₁` is the
`fermionSign`-weighted image of the polymer kernel `S'₁(Z₁)` of the smaller torus
(`IsWeightedImage.sum_polymerPart_image` with the walk level
`isWeightedImage_sum_walkProd_penalizedOperatorC`; the supports of a lifted walk project onto the
supports of the walk, `Parametrix.image_union_walkSupport`). -/
theorem isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    {κ₂ κ₁ : Type*} [Fintype κ₂] [DecidableEq κ₂] [DecidableEq κ₁]
    (X₂ : (Fin (n + 1) → ZMod (J * K)) → Finset κ₂) (X₁ : (Fin (n + 1) → ZMod K) → Finset κ₁)
    (q : κ₂ → κ₁) (hX : ∀ k, X₁ (siteProj J K k) = (X₂ k).image q) (Z₁ : Finset κ₁)
    (hS : ∀ Z, Summable fun ω : (m : ℕ) × (Fin (m + 1) → Fin (n + 1) → ZMod (J * K)) ↦
      if X₂ (ω.2 0) ∪ walkSupport X₂ ω.2 = Z then
        walkProd
          (perturbedParametrixPiece L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf))
          (perturbedParametrixDefect L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)) ω.2
      else 0)
    (hS₁ : Summable fun ω : (m : ℕ) × (Fin (m + 1) → Fin (n + 1) → ZMod K) ↦
      if X₁ (ω.2 0) ∪ walkSupport X₁ ω.2 = Z₁ then
        walkProd
          (perturbedParametrixPiece L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf))
          (perturbedParametrixDefect L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)) ω.2
      else 0) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
        perturbedPolymerKernel L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
          ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
              (linkEquiv.symm c).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
              (linkEquiv.symm c).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) X₂ Z)
      (perturbedPolymerKernel L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁) := by
  unfold perturbedPolymerKernel Matrix.polymerKernel
  refine IsWeightedImage.sum_polymerPart_image (siteProj J K) q _ _
    (fun m ω ↦ image_union_walkSupport (siteProj J K) q hX ω) (fun m ω₁ ↦ ?_) Z₁
    (fun Z ↦ by simpa only [Matrix.one_mul] using hS Z) (by simpa only [Matrix.one_mul] using hS₁)
  simpa only [Matrix.one_mul] using isWeightedImage_sum_walkProd_penalizedOperatorC γ w ρ M Γ hβ₁
    hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf m ω₁

end AbelianGauge.OddCover
