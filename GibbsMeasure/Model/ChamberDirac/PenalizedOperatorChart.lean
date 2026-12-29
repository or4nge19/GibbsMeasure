/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseCovarianceComplex

/-!
# The entries of the penalized operator along a chart

At a complex connection, the entries of the penalized operator `F_y(A) = penalizedOperatorC` at
two chamber spinors read along the chart of a corner, the row over the interior of the chamber and
the column over the chamber, are the entries of its local operator `F_y(A^W) =
chartPenalizedOperatorC` (FBM1 (local-right-identity) at complex data, entrywise): the rows of
`chartBlockedChamberDiracC_row_eq` with the column read through
`mul_toMatrix_symm_chartPEquiv_apply`, for the means of aligned blocks whose labels are the
aligned blocks of side `L ℓ₁`.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N : ℕ} [NeZero N] {B₁ Bc : Type*}
  [DecidableEq B₁] [DecidableEq Bc]

/-- **The penalized operator along a chart is its local operator** (FBM1 (local-right-identity)
at complex data, entrywise): if the labels `π ∘ β₁` of the unit blocks are the aligned blocks of
side `L ℓ₁` and the chamber embeds (`2 L ℓ₁ (J + 1) ≤ N`), then at a spinor `x` over the interior
of the chamber and a spinor `y` over the chamber the entry of `penalizedOperatorC` at their images
under the chart of a corner `k` is the entry of `chartPenalizedOperatorC` at `k`. -/
theorem penalizedOperatorC_chartIndex_eq_chartPenalizedOperatorC (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {K : ℕ} [Fintype B₁] {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {π : B₁ → Bc} (hπ : IsTorusBlocks (L * ℓ₁) (π ∘ β₁))
    (M : ℝ) {J sc : ℕ} (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N) (Γ : Matrix s s ℂ) (ψL : B₁ → ℂˣ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod K)
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hint : ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth (L * ℓ₁) J)
    (hy : y.1.1 ∈ chartWindow N (L * ℓ₁) J) :
    penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x)
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) =
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf k x y := by
  unfold chartPenalizedOperatorC
  refine Eq.symm (Eq.trans (chartBlockedChamberDiracC_row_eq γ w ρ hπ M hE z Γ
    (fun a b h ↦ congrArg π (eq_of_blockLiftUnits_mul_blockAverageUnits_ne_zero β₁ ψ h))
    (fun a b h ↦ eq_of_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits_ne_zero β₁ π ψL ψ
      h) cf hint y) ?_)
  rw [cornerChart, mul_toMatrix_symm_chartPEquiv_apply, ite_eq_left hy]
  rfl

end AffineSignedPerm
