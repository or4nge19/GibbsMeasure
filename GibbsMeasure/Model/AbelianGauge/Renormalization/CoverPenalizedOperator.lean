/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.PenalizedOperatorChart
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverChartMeans

/-!
# Theorem F at the operators of the chain: the single factor

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054, the exact intertwining
l.12941–12952). This file proves the premise `hF` of `isWeightedImage_sum_perturbedParametrixPiece`
at the chain's operator `penalizedOperatorC` and with it the single factor at the chain's
operators, without premise.

* `penalizedOperatorC_signedPullback_chartIndex_eq`: `hF`. At the signed pullback data of the
  cover, at a row over the cutoff of the projected corner and a column over the chamber, the entry
  of the penalized operator of the cover along the chart of a lift `k` is the entry of the
  penalized operator of the smaller torus along the chart of `p k`, conjugated by the antiperiodic
  sign. The row lies in the interior of the chamber (the cutoff is deep), which does not depend on
  the torus; both entries are those of the local operators
  (`penalizedOperatorC_chartIndex_eq_chartPenalizedOperatorC`), which are conjugate
  (`chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks`).
* `isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC`: the sum over the lifts of a
  corner of the pieces `h_k S_k h_k` of the chain's operators of the cover is the
  `fermionSign`-weighted image of the piece of the smaller torus.

Not compiled here (owed for theorem F): the defects (their rows reach one range of the operator
beyond the cutoff), the walk products, the polymer parts (a `tsum` over walks, which needs the
summability of the walk expansion).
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

/-- **`hF` of theorem F at the chain's operator** (ROUTE NOTE: theorem F is not in the print):
for `sc K = N`, `2 L ℓ₁ (J_c + 1) ≤ N`, the deep cutoff `3 s_c + 3 ≤ 4 L ℓ₁ J_c`, surjective
aligned unit blocks of side `ℓ₁` and coarse blocks of side `L ℓ₁` of each torus and coarse phases
with `ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p`, at the signed pullback link field `(z₁ ∘ p) · dσ` and the signed
phases `(ψ₁ ∘ p) σ` of the cover: for a lift `k` of a corner `k₁`, a row `x` over the cutoff of
`k₁` and a column `y` over the chamber, the entry of the penalized operator of the cover at the
images of `x`, `y` under the chart of `k` is `σ̄(x) F₁(x, y) σ(y)`, `F₁` the penalized operator of
the smaller torus along the chart of `k₁`. -/
theorem penalizedOperatorC_signedPullback_chartIndex_eq (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁) (hs₂ : Surjective β₂)
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂))
    (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x))) (hN : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N) (hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k₁ : Fin (n + 1) → ZMod K) (k : Fin (n + 1) → ZMod (J * K)) (hk : siteProj J K k = k₁)
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x ∈ chartRows s N (L * ℓ₁) Jc sc k₁) (hy : y.1.1 ∈ chartWindow N (L * ℓ₁) Jc) :
    penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) y) =
      star (fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k x.1.1) :
          ℂ) *
        penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) y) *
        fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k y.1.1) := by
  subst hk
  have hx' := mem_chartRows.1 hx
  have hint : ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth (L * ℓ₁) Jc :=
    interior_of_deep (R := 0) (k := siteProj J K k) (by omega)
      (deep_of_cosCubePartition_ne_zero
        (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hN, h, zero_mul])) hE hx'.1 hx'.2)
  have hJN : 2 * (L * ℓ₁ * (Jc + 1)) ≤ J * N :=
    hE.trans (Nat.le_mul_of_pos_left N (NeZero.pos J))
  have hyJ : y.1.1 ∈ chartWindow (J * N) (L * ℓ₁) Jc :=
    (mem_chartWindow_iff_of_le (n := n) (J := Jc) hE hJN y.1.1).1 hy
  rw [penalizedOperatorC_chartIndex_eq_chartPenalizedOperatorC γ w ρ hπ₂ M hJN Γ ψL₂ _ _ cf k
      hint hyJ,
    chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂
      hψL hN hE z₁ ψ₁ cf k,
    penalizedOperatorC_chartIndex_eq_chartPenalizedOperatorC γ w ρ hπ₁ M hE Γ ψL₁ z₁ ψ₁ cf
      (siteProj J K k) hint hy]
  simp only [gaugeDiag, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply,
    Function.comp_apply, chartFold_of_mem hy, chartFold_of_mem hx'.1]

/-- **Theorem F, single factor, at the chain's operators** (ROUTE NOTE: theorem F is not in the
print; ALTERNATIVE PROOF of the fermion half of prop:rgcov-projected-system, narrower than the
print). NOT COMPILED: the defects, the walk products and the polymer parts with their
summability. For `sc K = N`, `2 L ℓ₁ (J_c + 1) ≤ N`, the deep cutoff `3 s_c + 3 ≤ 4 L ℓ₁ J_c`,
surjective aligned unit blocks of side `ℓ₁` and coarse blocks of side `L ℓ₁` of each torus and
coarse phases with `ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p`, at the signed pullback link field `(z₁ ∘ p) · dσ`
and the signed phases `(ψ₁ ∘ p) σ` of the cover: the sum over the lifts of a corner `k₁` of the
pieces `h_k S_k h_k` of the penalized operator of the cover with its local operators is the
`fermionSign`-weighted image of the piece of the penalized operator of the smaller torus at
`k₁`. The premises `hR`, `hF` of `isWeightedImage_sum_perturbedParametrixPiece` are
`chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks` and
`penalizedOperatorC_signedPullback_chartIndex_eq`. -/
theorem isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N) (hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k₁ : Fin (n + 1) → ZMod K) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ k ∈ univ.filter (fun k ↦ siteProj J K k = k₁),
        perturbedParametrixPiece L ℓ₁ Jc sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) k)
      (perturbedParametrixPiece L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) k₁) :=
  isWeightedImage_sum_perturbedParametrixPiece hN hπ₁.1 hE k₁
    (fun k hk ↦ by
      subst hk
      exact chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
        hπ₁ hπ₂ hψL hN hE z₁ ψ₁ cf k)
    fun k hk _ hx _ hy ↦ penalizedOperatorC_signedPullback_chartIndex_eq γ w ρ M Γ hβ₁ hβ₂ hs₁
      hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf k₁ k hk hx hy

end AbelianGauge.OddCover
