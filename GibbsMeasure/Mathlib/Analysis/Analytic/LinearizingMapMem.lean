/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMap

/-!
# The linearising map preserves closed invariant sets

A closed set containing `0` and invariant under `X ↦ C (B - h X)` contains `linearizingMap C h B`.
-/

@[expose] public section

open Metric Filter Topology

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- The linearising map stays in a closed invariant set once the approximations converge. -/
theorem linearizingMap_mem_of_isClosed {C : E → Y} {h : Y →L[ℂ] E} {B : E} {S : Set Y}
    (hS : IsClosed S) (h0 : (0 : Y) ∈ S) (hinv : ∀ X ∈ S, C (B - h X) ∈ S) {X : Y}
    (ht : Tendsto (fun n : ℕ ↦ (fun X ↦ C (B - h X))^[n] 0) atTop (𝓝 X)) :
    linearizingMap C h B ∈ S := by
  have hmem : ∀ n : ℕ, (fun X ↦ C (B - h X))^[n] 0 ∈ S := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ ih
  rw [linearizingMap, ht.limUnder_eq]
  exact hS.mem_of_tendsto ht (Eventually.of_forall hmem)

/-- The linearising map stays in a closed invariant set, in the contraction regime of
`linearizingMap_eq_of_contraction`. -/
theorem linearizingMap_mem_of_contraction [CompleteSpace Y] {C : E → Y} {h : Y →L[ℂ] E} {B : E}
    {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmaps : ∀ X ∈ closedBall (0 : Y) r, C (B - h X) ∈ closedBall (0 : Y) r)
    (hlip : ∀ X ∈ closedBall (0 : Y) r, ∀ X' ∈ closedBall (0 : Y) r,
      ‖C (B - h X) - C (B - h X')‖ ≤ θ * ‖X - X'‖)
    {X : Y} (hX : X ∈ closedBall (0 : Y) r) (hfix : X = C (B - h X)) {S : Set Y}
    (hS : IsClosed S) (h0 : (0 : Y) ∈ S) (hinv : ∀ X ∈ S, C (B - h X) ∈ S) :
    linearizingMap C h B ∈ S := by
  have hit := (linearizingMap_eq_of_contraction hr hθ0 hθ1 hmaps hlip hX hfix).2
  refine linearizingMap_mem_of_isClosed hS h0 hinv (X := X) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) hit ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const r

end
