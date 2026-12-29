/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedChartUnits
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverChartOperator
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSubvolume

/-!
# Theorem F at the local operators of the chain: the folded means of the cover

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054). This file discharges the premises
`hP₁`, `hPL` of `chartPenalizedOperatorC_signedPullback_eq` at the block structure of the cover:
the unit blocks of the cover are its OWN aligned blocks of side `ℓ₁` (not the pullback of those of
the smaller torus, which would merge the `J` lifts of a block), the coarse blocks its own aligned
blocks of side `L ℓ₁`, the fine phases the pullback `ψ₁ ∘ p`, the coarse phases a pullback.

* `blockPullback_cover_blockMeanUnits_eq`: along the folded charts of a corner `k` of the cover and
  of `p k`, the aligned block means of side `b ∣ L ℓ₁` of the two tori pull back to the same
  matrix (both are the aligned block mean of side `b` of the auxiliary torus,
  `blockPullback_chartFold_blockMeanUnits`; the phases agree by `siteProj_chartSite`).
* `blockPullback_cover_blockLiftUnits_mul_blockAverageUnits`: `hP₁`.
* `blockPullback_cover_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits`: `hPL`, for unit
  blocks indexed surjectively (the coarse mean normalises by the number of unit blocks).
* `chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks`: the premise `hR` of
  `isWeightedImage_sum_perturbedParametrixPiece` at the chain's local operators, without premise.
* `chartPenalizedOperatorC_signedPullback_eq_torusCoarse`: its instance at a cover with three
  sheets of `(ℤ/12)^{n+1}`, unit blocks of side `2` and coarse blocks of side `6` (witness).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K] {s : Type*} [DecidableEq s]
  {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] {Jc sc : ℕ}

/-- **The folded block means of the cover are those of the smaller torus**: for `sc K = N`,
`L ℓ₁ ∣ N`, charts embedded in the smaller torus (`2 L ℓ₁ (J_c + 1) ≤ N`), aligned blocks `β`
of side `b ∣ L ℓ₁` of `(ℤ/N)^{n+1}` and `β₂` of the same side of the cover `(ℤ/J N)^{n+1}`, and
cover phases `φ₂ = φ₁ ∘ p`, the block pullback along the folded chart of a corner `k` of the
cover of the block mean of `(β₂, φ₂)` is that along the folded chart of `p k` of the block mean
of `(β, φ₁)`. -/
theorem blockPullback_cover_blockMeanUnits_eq {b : ℕ} {B B₂ : Type*} [DecidableEq B]
    [DecidableEq B₂] {β : (Fin (n + 1) → ZMod N) → B} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
    (hβ : IsTorusBlocks b β) (hβ₂ : IsTorusBlocks b β₂) (hb : 0 < b) (hbL : b ∣ L * ℓ₁)
    (hN : sc * K = N) (ha : L * ℓ₁ ∣ N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (φ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (hφ : ∀ v, φ₂ v = φ₁ (siteProj J N v.1, v.2)) (k : Fin (n + 1) → ZMod (J * K)) :
    blockPullback (s := s)
        (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)
        (fun y ν ↦ (y ν).val / (L * ℓ₁)) (blockMeanUnits (fun v ↦ β₂ v.1) φ₂) =
      blockPullback (s := s)
        (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k) ∘ chartFold (L * ℓ₁) Jc)
        (fun y ν ↦ (y ν).val / (L * ℓ₁)) (blockMeanUnits (fun v ↦ β v.1) φ₁) := by
  have hJN : 2 * (L * ℓ₁ * (Jc + 1)) ≤ J * N :=
    hE.trans (Nat.le_mul_of_pos_left N (NeZero.pos J))
  rw [blockPullback_chartFold_blockMeanUnits hβ₂ hb hbL hJN,
    blockPullback_chartFold_blockMeanUnits hβ hb hbL hE]
  simp only [hφ, siteProj_chartSite Jc sc hN ha k]

/-- **`hP₁` of theorem F at the block structure of the cover** (ROUTE NOTE: theorem F is not in
the print): for `sc K = N`, `L ℓ₁ ∣ N`, `2 L ℓ₁ (J_c + 1) ≤ N`, the aligned unit blocks `β₁` of
side `ℓ₁` of `(ℤ/N)^{n+1}` and `β₂` of the same side of the cover, and the pulled back phases
`ψ₁ ∘ p`, the folded fine mean `Q♯ Q` of the cover at a corner `k` is that of the smaller torus
at `p k`. The unit blocks of the cover are its own: the pullback `β₁ ∘ p` merges the `J` lifts of
a block and changes the normalisation by `J`. -/
theorem blockPullback_cover_blockLiftUnits_mul_blockAverageUnits [Fintype s] {B₁ B₂ : Type*}
    [DecidableEq B₁] [Fintype B₁] [DecidableEq B₂] [Fintype B₂]
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hN : sc * K = N)
    (ha : L * ℓ₁ ∣ N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (k : Fin (n + 1) → ZMod (J * K)) :
    blockPullback (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘
        chartFold (L * ℓ₁) Jc) (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2))) =
      blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k) ∘
        chartFold (L * ℓ₁) Jc) (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁) := by
  rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits]
  exact blockPullback_cover_blockMeanUnits_eq hβ₁ hβ₂ (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))
    (dvd_mul_left ℓ₁ L) hN ha hE ψ₁ _ (fun _ ↦ rfl) k

/-- **`hPL` of theorem F at the block structure of the cover** (ROUTE NOTE: theorem F is not in
the print): for `sc K = N`, `2 L ℓ₁ (J_c + 1) ≤ N`, surjective aligned unit blocks `β₁`, `β₂` of
side `ℓ₁` of `(ℤ/N)^{n+1}` and of the cover, coarse labels `π₁`, `π₂` whose composites are the
aligned blocks of side `L ℓ₁` of each torus, coarse phases with `ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p` and the
pulled back fine phases `ψ₁ ∘ p`, the folded coarse mean `Q♯ P_L Q` of the cover at a corner `k`
is that of the smaller torus at `p k`. Surjectivity is used: `P_L` normalises by the number of
unit blocks in a coarse block, which a label outside the range of `β` would change. -/
theorem blockPullback_cover_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits [Fintype s]
    {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Finite Bc]
    [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₂] [Finite Bc₂]
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
    {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂)
    (hs₁ : Surjective β₁) (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x))) (hN : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (k : Fin (n + 1) → ZMod (J * K)) :
    blockPullback (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘
        chartFold (L * ℓ₁) Jc) (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) *
          blockMeanUnits (s := s) π₂ ψL₂ *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2))) =
      blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k) ∘
        chartFold (L * ℓ₁) Jc) (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
          blockMeanUnits (s := s) π₁ ψL₁ *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁) := by
  rw [blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits _
      (hβ₂.card_filter_fst_eq (Nat.pos_of_ne_zero (NeZero.ne ℓ₁)) hs₂) π₂,
    blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits _
      (hβ₁.card_filter_fst_eq (Nat.pos_of_ne_zero (NeZero.ne ℓ₁)) hs₁) π₁]
  exact blockPullback_cover_blockMeanUnits_eq hπ₁ hπ₂ (Nat.pos_of_ne_zero (NeZero.ne _)) dvd_rfl
    hN hπ₁.1 hE (fun w ↦ ψL₁ (β₁ w.1) * ψ₁ w) _ (fun v ↦ by rw [hψL]) k

/-- **`hR` of theorem F at the chain's local operators, at the block structure of the cover**
(ROUTE NOTE: theorem F is not in the print; this is the premise `hR` of
`isWeightedImage_sum_perturbedParametrixPiece` at `R₂ = chartPenalizedOperatorC` of the cover and
`R₁ = chartPenalizedOperatorC` of the smaller torus, with no premise left: `hP₁`, `hPL` of
`chartPenalizedOperatorC_signedPullback_eq` are
`blockPullback_cover_blockLiftUnits_mul_blockAverageUnits` and
`blockPullback_cover_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits`). For `sc K = N`,
`2 L ℓ₁ (J_c + 1) ≤ N`, surjective aligned unit blocks of side `ℓ₁` and coarse blocks of side
`L ℓ₁` of each torus, coarse phases with `ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p`, at the signed pullback link
field `(z₁ ∘ p) · dσ` and the signed phases `(ψ₁ ∘ p) σ`, the local operator of the cover at a
corner `k` is the local operator of the smaller torus at `p k` conjugated by the diagonal of the
antiperiodic sign `σ = fermionSignCircle` along the folded chart of `k`. -/
theorem chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Finite Bc]
    [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₂] [Finite Bc₂]
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
    {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂)
    (hs₁ : Surjective β₁) (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x))) (hN : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod (J * K)) :
    chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
        ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf k =
      (gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N) ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ *
        chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf (siteProj J K k) *
        gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N) ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)) :=
  chartPenalizedOperatorC_signedPullback_eq γ w ρ L ℓ₁ M Jc sc Γ β₁ π₁ ψL₁ z₁ ψ₁ β₂ π₂ ψL₂
    (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) cf k
    (blockPullback_cover_blockLiftUnits_mul_blockAverageUnits hβ₁ hβ₂ hN hπ₁.1 hE ψ₁ k)
    (blockPullback_cover_blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits hβ₁ hβ₂ hs₁ hs₂
      hπ₁ hπ₂ hψL hN hE ψ₁ k) hN hπ₁.1

/-- **Witness at a cover with three sheets** (the two tori differ, `J = 3`): on `(ℤ/12)^{n+1}`
with one corner (`s_c = 12`, `K = 1`), unit blocks of side `2` and coarse blocks of side `6`
(`torusCoarse`), and on its three-sheeted cover `(ℤ/36)^{n+1}` with the cover's own blocks of the
same sides, every hypothesis of `chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks` holds
for every link field, fine and coarse phases of the smaller torus (the coarse phases of the cover
read those of the smaller torus through the reduction `ℤ/18 → ℤ/6`). -/
theorem chartPenalizedOperatorC_signedPullback_eq_torusCoarse [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod 12) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod 12) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (ψL₁ : (Fin (n + 1) → ZMod 6) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod (3 * 1)) :
    chartPenalizedOperatorC γ w ρ 3 2
        (EuclideanSpace.torusCoarse 2 18 : (Fin (n + 1) → ZMod (3 * 12)) → Fin (n + 1) → ZMod 18)
        M 0 12 Γ
        (EuclideanSpace.torusCoarse 3 6 : (Fin (n + 1) → ZMod 18) → Fin (n + 1) → ZMod 6)
        (fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 6))
        ((fun c ↦ z₁ (linkEquiv (siteProj 3 12 (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (3 * 12))
            (fermionSignCircle (J := 3) (N := 12)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj 3 12 v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := 3) (N := 12) v.1)) cf k =
      (gaugeDiag (n := n) (s := s) (fermionSignCircle (J := 3) (N := 12) ∘
          (chartSite (ZMod.torusCast (3 * 12)) (3 * 2) 0 12 k ∘ chartFold (3 * 2) 0)))ᴴ *
        chartPenalizedOperatorC γ w ρ 3 2
          (EuclideanSpace.torusCoarse 2 6 : (Fin (n + 1) → ZMod 12) → Fin (n + 1) → ZMod 6)
          M 0 12 Γ
          (EuclideanSpace.torusCoarse 3 2 : (Fin (n + 1) → ZMod 6) → Fin (n + 1) → ZMod 2)
          ψL₁ z₁ ψ₁ cf (siteProj 3 1 k) *
        gaugeDiag (n := n) (s := s) (fermionSignCircle (J := 3) (N := 12) ∘
          (chartSite (ZMod.torusCast (3 * 12)) (3 * 2) 0 12 k ∘ chartFold (3 * 2) 0)) := by
  have hsurj : ∀ (a T : ℕ) [NeZero a] [NeZero T],
      Surjective (EuclideanSpace.torusCoarse (ι := Fin (n + 1)) a T) := fun a T _ _ e ↦ by
    refine ⟨fun i ↦ ((a * (e i).val : ℕ) : ZMod (a * T)), funext fun i ↦ ?_⟩
    have hlt : a * (e i).val < a * T :=
      Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (e i)) (NeZero.pos a)
    simp only [EuclideanSpace.torusCoarse]
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (NeZero.pos a),
      ZMod.natCast_zmod_val]
  refine chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks (J := 3) (N := 12) (K := 1)
    (L := 3) (ℓ₁ := 2) (Jc := 0) (sc := 12) γ w ρ M Γ
    (β₁ := EuclideanSpace.torusCoarse 2 6) (β₂ := EuclideanSpace.torusCoarse 2 18)
    (π₁ := EuclideanSpace.torusCoarse 3 2) (π₂ := EuclideanSpace.torusCoarse 3 6)
    (ψL₂ := fun e ↦ ψL₁ fun ν ↦ ((e ν).val : ZMod 6))
    (isTorusBlocks_torusCoarse 2 6) (isTorusBlocks_torusCoarse 2 18) (hsurj 2 6) (hsurj 2 18)
    (isTorusBlocks_torusCoarse_torusCoarse 2 3 2) (isTorusBlocks_torusCoarse_torusCoarse 2 3 6)
    (fun x ↦ congrArg ψL₁ (funext fun ν ↦ ?_)) rfl (by norm_num) z₁ ψ₁ cf k
  simp only [EuclideanSpace.torusCoarse, ZMod.val_natCast, val_siteProj]
  rw [ZMod.natCast_eq_natCast_iff']
  omega

end AbelianGauge.OddCover
