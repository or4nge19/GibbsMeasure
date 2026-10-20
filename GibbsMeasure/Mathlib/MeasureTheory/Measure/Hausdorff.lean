/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.Connected.HausdorffMeasure

/-!
# A packing bound for connected sets

Let `s` be a preconnected set of an extended metric space and `t ⊆ s` a finite set of at least two
points at mutual distance `≥ 2r`. The balls `eball x r`, `x ∈ t`, are disjoint, and `s` has
one-dimensional Hausdorff measure `≥ r` in each of them
(`IsPreconnected.le_hausdorffMeasure_of_le_edist`, Mathlib PR #41839). Hence

* `IsPreconnected.card_mul_le_hausdorffMeasure`: `#t · r ≤ μH[1] s`;
* `IsPreconnected.card_mul_le_hausdorffMeasure_add`: `#t · r ≤ μH[1] s + r` for every such `t`,
  of any cardinality.

This is the estimate inlined in the PR's proof of
`IsPreconnected.totallyBounded_of_hausdorffMeasure_lt_top`, stated for a finite separated set. It
turns a length into a count: a connected set of length `ℓ` meets at most `max(1, ℓ)` cells from any
family of cells that are pairwise `≥ 2` apart (for the unit cubes of `ℤᵈ`, the cubes whose corners
are congruent mod `3`).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace IsPreconnected

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {s : Set X}

/-- **Packing bound for connected sets.** If a preconnected set `s` contains a finite set `t` of
at least two points at mutual distance `≥ 2r`, then `#t · r ≤ μH[1] s`: the balls `eball x r`,
`x ∈ t`, are disjoint, and `s` has measure `≥ r` in each. -/
theorem card_mul_le_hausdorffMeasure (hs : IsPreconnected s) {t : Finset X}
    (hts : (t : Set X) ⊆ s) (ht : 1 < t.card) {r : ℝ≥0∞}
    (htr : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 2 * r ≤ edist x y) :
    t.card * r ≤ μH[1] s := by
  classical
  set u := toMeasurable μH[1] s
  have hdisj : (t : Set X).PairwiseDisjoint fun x => u ∩ eball x r := fun x hx y hy hxy =>
    (eball_disjoint (by rw [← two_mul]; exact htr x hx y hy hxy)).mono inter_subset_right
      inter_subset_right
  calc (t.card : ℝ≥0∞) * r = ∑ x ∈ t, r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ t, μH[1] (u ∩ eball x r) := Finset.sum_le_sum fun x hx => by
        obtain ⟨y, hy, hyx⟩ := t.exists_mem_ne ht x
        have hr : r ≤ edist x y := by
          refine le_trans ?_ (htr x hx y hy hyx.symm)
          rw [two_mul]
          exact le_add_self
        exact (hs.le_hausdorffMeasure_of_le_edist (hts hx) (hts hy) hr).trans
          (measure_mono (inter_subset_inter_left _ (subset_toMeasurable _ _)))
    _ = μH[1] (⋃ x ∈ t, u ∩ eball x r) :=
        (measure_biUnion_finset hdisj fun _ _ =>
          (measurableSet_toMeasurable _ _).inter isOpen_eball.measurableSet).symm
    _ ≤ μH[1] u := measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
    _ = μH[1] s := measure_toMeasurable s

/-- **Packing bound for connected sets**, any number of points: if `t ⊆ s` has mutual distances
`≥ 2r`, then `#t · r ≤ μH[1] s + r`. -/
theorem card_mul_le_hausdorffMeasure_add (hs : IsPreconnected s) {t : Finset X}
    (hts : (t : Set X) ⊆ s) {r : ℝ≥0∞} (htr : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 2 * r ≤ edist x y) :
    t.card * r ≤ μH[1] s + r := by
  rcases le_or_gt t.card 1 with h | h
  · calc (t.card : ℝ≥0∞) * r ≤ 1 * r := by
          gcongr
          exact_mod_cast h
      _ ≤ μH[1] s + r := by rw [one_mul]; exact le_add_self
  · exact (hs.card_mul_le_hausdorffMeasure hts h htr).trans le_self_add

end IsPreconnected
