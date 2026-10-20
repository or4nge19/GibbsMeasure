/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# One-dimensional Hausdorff measure of connected sets

The distance to a point `x` is `1`-Lipschitz, and it maps a preconnected set `s ∋ x` onto an
interval of `ℝ` starting at `0`. Hence, if `s` contains a point at distance `≥ r` from `x`, then
`s` has one-dimensional Hausdorff measure at least `r` inside the open ball `ball x r`
(`IsPreconnected.ofReal_le_hausdorffMeasure_inter_ball`). Consequences:

* `IsPreconnected.ediam_le_hausdorffMeasure`: the diameter of a preconnected set is at most its
  one-dimensional Hausdorff measure (its length);
* `IsPreconnected.card_mul_le_hausdorffMeasure` (packing bound): if `t ⊆ s` is a finite set of at
  least two points at mutual distance `≥ 2r`, the balls `ball x r`, `x ∈ t`, are disjoint and each
  carries measure `≥ r` of `s`, so `#t · r ≤ μH[1] s`;
* `IsPreconnected.card_mul_le_hausdorffMeasure_add`: `#t · r ≤ μH[1] s + r` for every such `t`.

The packing bound turns a length into a count: a connected set of length `ℓ` meets at most
`max(1, ℓ)` cells from any family of cells that are pairwise `≥ 2` apart (for the unit cubes of
`ℤᵈ`, the cubes whose corners are congruent mod `3`).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace IsPreconnected

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {s : Set X} {x y : X}

/-- A preconnected set through `x` that reaches distance `r` from `x` has one-dimensional
Hausdorff measure at least `r` inside the open ball of radius `r` about `x`. -/
theorem ofReal_le_hausdorffMeasure_inter_ball (hs : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s)
    {r : ℝ} (hr : r ≤ dist x y) : ENNReal.ofReal r ≤ μH[1] (s ∩ ball x r) := by
  have hf : LipschitzWith 1 (dist x) := LipschitzWith.dist_right x
  have hsub : Ico 0 r ⊆ dist x '' (s ∩ ball x r) := by
    rintro t ⟨ht₀, htr⟩
    obtain ⟨z, hz, rfl⟩ : t ∈ dist x '' s :=
      (hs.image _ hf.continuous.continuousOn).Icc_subset ⟨x, hx, dist_self x⟩ ⟨y, hy, rfl⟩
        ⟨ht₀, htr.le.trans hr⟩
    exact ⟨z, ⟨hz, by rwa [mem_ball, dist_comm]⟩, rfl⟩
  calc ENNReal.ofReal r = μH[1] (Ico 0 r) := by
        rw [hausdorffMeasure_real, Real.volume_Ico, sub_zero]
    _ ≤ μH[1] (dist x '' (s ∩ ball x r)) := measure_mono hsub
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (s ∩ ball x r) :=
        hf.hausdorffMeasure_image_le zero_le_one _
    _ = μH[1] (s ∩ ball x r) := by simp

/-- Two points of a preconnected set are at distance at most its one-dimensional Hausdorff
measure. -/
theorem edist_le_hausdorffMeasure (hs : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s) :
    edist x y ≤ μH[1] s := by
  rw [edist_dist]
  exact (hs.ofReal_le_hausdorffMeasure_inter_ball hx hy le_rfl).trans
    (measure_mono inter_subset_left)

/-- **The diameter of a preconnected set is at most its length** `μH[1] s`. -/
theorem ediam_le_hausdorffMeasure (hs : IsPreconnected s) : ediam s ≤ μH[1] s :=
  ediam_le fun _ hx _ hy => hs.edist_le_hausdorffMeasure hx hy

/-- **Packing bound for connected sets.** If a preconnected set `s` contains a finite set `t` of
at least two points at mutual distance `≥ 2r`, then `#t · r ≤ μH[1] s`: the balls `ball x r`,
`x ∈ t`, are disjoint, and `s` has measure `≥ r` in each. -/
theorem card_mul_le_hausdorffMeasure (hs : IsPreconnected s) {t : Finset X}
    (hts : (t : Set X) ⊆ s) (ht : 1 < t.card) {r : ℝ}
    (htr : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 2 * r ≤ dist x y) :
    t.card * ENNReal.ofReal r ≤ μH[1] s := by
  classical
  rcases lt_or_ge r 0 with hr | hr
  · simp [ENNReal.ofReal_of_nonpos hr.le]
  set u := toMeasurable μH[1] s
  have hdisj : (t : Set X).PairwiseDisjoint fun x => u ∩ ball x r := fun x hx y hy hxy =>
    (ball_disjoint_ball (by linarith [htr x hx y hy hxy])).mono inter_subset_right
      inter_subset_right
  calc (t.card : ℝ≥0∞) * ENNReal.ofReal r = ∑ x ∈ t, ENNReal.ofReal r := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ t, μH[1] (u ∩ ball x r) := Finset.sum_le_sum fun x hx => by
        obtain ⟨y, hy, hyx⟩ := t.exists_mem_ne ht x
        exact (hs.ofReal_le_hausdorffMeasure_inter_ball (hts hx) (hts hy)
          (by linarith [htr x hx y hy hyx.symm])).trans
          (measure_mono (inter_subset_inter_left _ (subset_toMeasurable _ _)))
    _ = μH[1] (⋃ x ∈ t, u ∩ ball x r) :=
        (measure_biUnion_finset hdisj fun _ _ =>
          (measurableSet_toMeasurable _ _).inter measurableSet_ball).symm
    _ ≤ μH[1] u := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
    _ = μH[1] s := measure_toMeasurable s

/-- **Packing bound for connected sets**, any number of points: if `t ⊆ s` has mutual distances
`≥ 2r`, then `#t · r ≤ μH[1] s + r`. -/
theorem card_mul_le_hausdorffMeasure_add (hs : IsPreconnected s) {t : Finset X}
    (hts : (t : Set X) ⊆ s) {r : ℝ} (htr : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 2 * r ≤ dist x y) :
    t.card * ENNReal.ofReal r ≤ μH[1] s + ENNReal.ofReal r := by
  rcases le_or_gt t.card 1 with h | h
  · calc (t.card : ℝ≥0∞) * ENNReal.ofReal r ≤ 1 * ENNReal.ofReal r := by
          gcongr
          exact_mod_cast h
      _ ≤ μH[1] s + ENNReal.ofReal r := by rw [one_mul]; exact le_add_self
  · exact (hs.card_mul_le_hausdorffMeasure hts h htr).trans le_self_add

end IsPreconnected
