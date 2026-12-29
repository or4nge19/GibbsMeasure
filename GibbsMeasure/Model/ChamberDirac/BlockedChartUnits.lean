/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedLocalInverse

/-!
# Block pullbacks of block means with complex phases

The block pullback of a block mean along a site map is the block mean of the pulled back phases,
for complex phases `φ : V → ℂˣ` (the means `Q♯(ψ) Q(ψ)` of the penalized operator at a complex
connection); the `U(1)` forms are `blockPullback_blockMean` and `blockPullback_chartFold_blockMean`.

* `blockPullback_blockMeanUnits`: the general site map, blocks refined within a block.
* `blockPullback_chartFold_blockMeanUnits`: along the folded chart `chartSite ∘ chartFold` of a
  corner, an aligned block mean of side `b ∣ L ℓ₁` pulls back to the aligned block mean of side
  `b` of the auxiliary torus at the phases read along the folded chart.
* `IsTorusBlocks.card_filter_fst_eq`: the blocks of a surjective aligned block map have equal size.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell

namespace AffineSignedPerm

section Pullback

variable {n : ℕ} {X Y : Type*} {s : Type*} {B : Type*} [DecidableEq B]

/-- **The block pullback of a block mean with complex phases is the block mean of the pulled back
phases**: if the blocks `β₁` refine `β`, within a block of `β` the site map carries the blocks of
`β₁` to those of `β'`, and the blocks have as many chamber sites (the `U(1)` form is
`blockPullback_blockMean`). -/
theorem blockPullback_blockMeanUnits [DecidableEq s] [Fintype X] [Fintype Y] {B₁ B' : Type*}
    [DecidableEq B₁] [DecidableEq B'] {e : Y → X} {β : Y → B} {β₁ : Y → B₁} {β' : X → B'}
    (hsub : ∀ y y', β₁ y = β₁ y' → β y = β y')
    (hβ : ∀ y y', β y = β y' → (β₁ y = β₁ y' ↔ β' (e y) = β' (e y')))
    (hcard : ∀ y, #({v | β₁ v.1 = β₁ y} : Finset (Y × SignedPerm (Fin (n + 1)))) =
      #({v | β' v.1 = β' (e y)} : Finset (X × SignedPerm (Fin (n + 1)))))
    (φ : X × SignedPerm (Fin (n + 1)) → ℂˣ) :
    blockPullback e β (blockMeanUnits (s := s) (fun v ↦ β' v.1) φ) =
      blockMeanUnits (fun v ↦ β₁ v.1) fun v ↦ φ (e v.1, v.2) := by
  ext i j
  rw [blockPullback_apply, blockMeanUnits_apply]
  split_ifs with h h'
  · rw [blockMeanUnits_apply,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨(hβ _ _ h).2 h'.1, h'.2⟩), hcard]
    rfl
  · rw [blockMeanUnits_apply]
    exact (ite_eq_right_iff.2 fun hc ↦ (h' ⟨(hβ _ _ h).1 hc.1, hc.2⟩).elim).symm
  · rw [blockMeanUnits_apply]
    exact (ite_eq_right_iff.2 fun hc ↦ (h (hsub _ _ hc.1)).elim).symm

end Pullback

section Fold

variable {n N K : ℕ} [NeZero N] {J sc : ℕ} {k : Fin (n + 1) → ZMod K} {s : Type*}
  [DecidableEq s]

/-- **The block pullback of an aligned block mean with complex phases along the folded chart** is
the aligned block mean of the auxiliary torus at the phases read along the folded chart (the
`U(1)` form is `blockPullback_chartFold_blockMean`). -/
theorem blockPullback_chartFold_blockMeanUnits {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] {b : ℕ}
    {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks b β)
    (hb : 0 < b) (hbL : b ∣ L * ℓ₁) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (φ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) :
    blockPullback (s := s) (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)
        (fun y ν ↦ (y ν).val / (L * ℓ₁)) (blockMeanUnits (fun v ↦ β v.1) φ) =
      blockMeanUnits (fun v ↦ fun ν ↦ (v.1 ν).val / b)
        (fun v ↦ φ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1),
          v.2)) :=
  blockPullback_blockMeanUnits (β₁ := fun y ν ↦ (y ν).val / b)
    (fun y y' h ↦ funext fun ν ↦ by
      obtain ⟨c, hc⟩ := hbL
      have e : ∀ x : ℕ, x / (L * ℓ₁) = x / b / c := fun x ↦ by rw [Nat.div_div_eq_div_mul, hc]
      rw [e, e, congrFun h ν])
    (fun y y' h ↦ chart_block_iff_chartFold hβ hb hbL hE fun ν ↦ congrFun h ν)
    (fun y ↦ card_chart_block hβ hb hbL y _) φ

end Fold

section Count

variable {n T : ℕ} [NeZero T]

/-- **The unit blocks of a surjective aligned block map have equal size**: every block of an
aligned block map `β` of side `a` of `(ℤ/T)^{n+1}` onto `B` has `a^{n+1} |SP|` chamber sites (the
premise `hN` of `blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits`). -/
theorem IsTorusBlocks.card_filter_fst_eq {a : ℕ} {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod T) → B} (hβ : IsTorusBlocks a β) (ha : 0 < a)
    (hs : Surjective β) (e : B) :
    #({v | β v.1 = e} : Finset ((Fin (n + 1) → ZMod T) × SignedPerm (Fin (n + 1)))) =
      a ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1))) := by
  obtain ⟨x, rfl⟩ := hs e
  rw [card_filter_fst_eq_mul (fun x' ↦ β x' = β x),
    hβ.card_filter ha (ZMod.torusCast_single T) x]

end Count

end AffineSignedPerm
