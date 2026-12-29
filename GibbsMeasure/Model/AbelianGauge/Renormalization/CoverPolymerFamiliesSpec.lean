/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPolymerFamilies
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverProjectedFermion

/-!
# The local Dirac primitives on odd covers polymer by polymer, on the walk majorants

QED3.tex 31a47c5 sets `M̃(X) = ∑_{p X' = X} M₂(X')` for the polymer families of the projected
system (l.12965–12972) and states that "the polymer sum identities give the exact polymer
operators" (l.12982–12984). `sum_image_weakenedDiracPrimitive_mulVec_comp_signedPullback` proves
this for the local Dirac primitives `M(X)` (eq:local-coarse-families, l.7752) as a REDUCTION on the
polymer image of theorem F. Here that premise is discharged: the four walk summabilities
of theorem F follow from the majorants of the pieces and defects of the right and left walk
expansions on each torus (`summable_walkProd_perturbedParametrix_of_le` and its left form), which
are conjuncts of `exists_perturbedPolymerKernelSym_spec` on each torus, and the two window
conditions of theorem F hold at FBM1's window `J_c = ⌊3 (s_c / (L ℓ₁)) / 2⌋`
(`two_mul_mul_three_mul_div_two_add_one`, `window_range_three_mul_div_two`).

* `sum_image_weakenedDiracPrimitive_mulVec_comp_signedPullback_of_le`.

ROUTE NOTE: theorem F is not in the print.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {J N : ℕ} [NeZero J] [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {L ℓ₁ : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (Γ : Matrix s s ℂ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [DecidableEq Bc] [DecidableEq B₂]
  [DecidableEq Bc₂] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **REDUCTION (premises first: the majorants of the pieces and of the defects of the right and
left walk expansions on BOTH tori, `hP₁ hT₁ hPL₁ hTL₁` on the smaller torus and `hP₂ hT₂ hPL₂
hTL₂` on the cover, with the defect majorant `q' < 1` — the conjuncts of
`exists_perturbedPolymerKernelSym_spec` on each torus, whose smallness gives
`q' = 2^(n+3) (C_C / s_c + v) C ℓ₁ ≤ 1/2`). `M̃_k(X)` on covers** (QED3.tex 31a47c5
l.12965–12972, `M̃(X, A) = ∑_{p X' = X} M₂(X', p^* A)`, and l.12982–12984, "the polymer sum
identities give the exact polymer operators"; eq:local-coarse-families l.7752): the sum of the
local Dirac primitives of the cover over the supports `Z` with `q '' Z = X`, applied to the
pullback `g ∘ bp` of a block field along the block map, is the pullback of the local Dirac
primitive of the smaller torus at `X` applied to `g`, at the signed pullback data `z₂`, `ψ₂` and
aligned torus blocks, at FBM1's window `J_c = ⌊3 (s_c / (L ℓ₁)) / 2⌋`. WEAKER THAN THE PRINT: the
majorants on both tori are premises (the print obtains the cover's bounds by pullback,
l.12941–12944); the support map `q` is any map with `X₁ (p k) = q '' X₂ k`. ROUTE NOTE: theorem F
is not in the print. GENERALISATION: `2 L ℓ₁ < s_c` (the spec has `4 L ℓ₁ < s_c`). -/
theorem sum_image_weakenedDiracPrimitive_mulVec_comp_signedPullback_of_le [NeZero L] [NeZero ℓ₁]
    [Fintype B₁] [Finite Bc] [Fintype B₂] [Finite Bc₂] {sc K : ℕ} [NeZero K] {κ₁ κ₂ : Type*}
    [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (X₁ : (Fin (n + 1) → ZMod K) → Finset κ₁) (X₂ : (Fin (n + 1) → ZMod (J * K)) → Finset κ₂)
    (q : κ₂ → κ₁) (hX : ∀ k, X₁ (siteProj J K k) = (X₂ k).image q) (X : Finset κ₁) (a b : ℝ)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ N) (hsc : 2 * (L * ℓ₁) < sc)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → ℂ}
    (hz₂ : z₂ = (fun l ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm l).1,
        (linkEquiv.symm l).2))) *
      fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N)) l : ℂ))
    {ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hψ₂ : ψ₂ = fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
      Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1))
    {ϑ A q' : ℝ} (hϑ : 0 ≤ ϑ) (hq : q' < 1)
    (hP₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ q')
    (hPL₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ A)
    (hTL₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod K, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ q')
    (hP₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ A)
    (hT₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ q')
    (hPL₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ A)
    (hTL₂ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (∑ k : Fin (n + 1) → ZMod (J * K),
        (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ))
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂ z₂ ψ₂
          fun _ ↦ ((a * b : ℝ) : ℂ)) k).map (‖·‖)) : ℝ) ≤ q')
    {bp : B₂ → B₁} (hbp : ∀ x, β₁ (siteProj J N x) = bp (β₂ x)) (g : B₁ × s → ℂ) :
    (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = X),
        weakenedDiracPrimitive γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M sc Γ X₂ π₂ ψL₂ a b z₂ ψ₂
          Z) *ᵥ (fun e ↦ g (bp e.1, e.2)) =
      fun e ↦ (weakenedDiracPrimitive γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ X₁ π₁ ψL₁ a b z₁ ψ₁
        X *ᵥ g) (bp e.1, e.2) := by
  subst hz₂ hψ₂
  have hE : 2 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) :=
    window_range_three_mul_div_two hdvd hodd hsc
  refine sum_image_weakenedDiracPrimitive_mulVec_comp_signedPullback γ w ρ M Γ X₁ X₂ q X a b hβ₁
    hβ₂ hs₂ z₁ ψ₁ ?_ hbp g
  exact isWeightedImage_sum_perturbedPolymerKernelSym_penalizedOperatorC γ w ρ M Γ hβ₁ hβ₂ hs₁
    hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ _ X₂ X₁ q hX X
    (fun Z ↦ summable_walkProd_perturbedParametrix_of_le hϑ hP₂ hT₂ hq X₂ Z)
    (summable_walkProd_perturbedParametrix_of_le hϑ hP₁ hT₁ hq X₁ X)
    (fun Z ↦ summable_walkProdLeft_perturbedParametrixLeft_of_le hϑ hPL₂ hTL₂ hq X₂ Z)
    (summable_walkProdLeft_perturbedParametrixLeft_of_le hϑ hPL₁ hTL₁ hq X₁ X)

end AbelianGauge.OddCover
