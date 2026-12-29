/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Neighbourhoods of cell hulls stay inside a margin

The geometric support theorem of the research note RS18 (round 2, §5.1, (5.1)–(5.3)), the support
bookkeeping C5 of the large-field step (T. Bałaban, CMP 122 (1989) 355; the companion account [CA]
I:21298–21306). On a pseudometric space, let the sets `H i` be hulls of `A i` by cells of diameter
at most `a i`: every point of `H i` is within `a i` of `A i`. With `A i ⊆ A`, `a i ≤ a`:

* `iUnion_thickening_subset_thickening` (5.1): `⋃ᵢ N_{aᵢ/4}(Hᵢ) ⊆ N_{5a/4}(A)`;
* `lt_dist_of_mem_iUnion_thickening` (5.2): if every point of `A` is at distance at least `10 a`
  from every point outside `Z`, the points of `⋃ᵢ N_{aᵢ/4}(Hᵢ)` are farther than `35 a / 4`;
* `lt_dist_of_dist_le_of_mem_iUnion_thickening` (5.3): so are the points read within `r ≤ 3a/4`
  of them, farther than `8 a` from the complement.

The physical realization (the ten-layer margin and the read cones of the actual histories,
harvest R5) is not proved here.
-/

@[expose] public section

open Metric Set

variable {X ι : Type*} [PseudoMetricSpace X]

/-- **(5.1)**: neighbourhoods of the cell hulls lie in the `5a/4` neighbourhood of `A`. -/
theorem iUnion_thickening_subset_thickening {A : Set X} {Ai H : ι → Set X} {a : ℝ}
    {ai : ι → ℝ} (hA : ∀ i, Ai i ⊆ A) (ha : ∀ i, ai i ≤ a)
    (hH : ∀ i, ∀ y ∈ H i, ∃ z ∈ Ai i, dist y z ≤ ai i) :
    (⋃ i, thickening (ai i / 4) (H i)) ⊆ thickening (5 * a / 4) A := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hi
  obtain ⟨z, hz, hyz⟩ := hH i y hy
  refine mem_thickening_iff.2 ⟨z, hA i hz, ?_⟩
  calc dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
    _ < ai i / 4 + ai i := by linarith
    _ ≤ 5 * a / 4 := by linarith [ha i]

/-- **(5.2)**: with the margin `10 a` between `A` and the complement of `Z`, the points of the
neighbourhoods of the cell hulls are farther than `35 a / 4` from the complement. -/
theorem lt_dist_of_mem_iUnion_thickening {A Z : Set X} {Ai H : ι → Set X} {a : ℝ}
    {ai : ι → ℝ} (hA : ∀ i, Ai i ⊆ A) (ha : ∀ i, ai i ≤ a)
    (hH : ∀ i, ∀ y ∈ H i, ∃ z ∈ Ai i, dist y z ≤ ai i)
    (hZ : ∀ z ∈ A, ∀ w ∉ Z, 10 * a ≤ dist z w) {x : X}
    (hx : x ∈ ⋃ i, thickening (ai i / 4) (H i)) {w : X} (hw : w ∉ Z) :
    35 * a / 4 < dist x w := by
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 (iUnion_thickening_subset_thickening hA ha hH hx)
  have h := hZ z hz w hw
  have ht := dist_triangle z x w
  rw [dist_comm z x] at ht
  linarith

/-- **(5.3)**: a point read within `r ≤ 3a/4` of a point of the neighbourhoods of the cell hulls
is farther than `8 a` from the complement of `Z`. -/
theorem lt_dist_of_dist_le_of_mem_iUnion_thickening {A Z : Set X} {Ai H : ι → Set X} {a r : ℝ}
    {ai : ι → ℝ} (hA : ∀ i, Ai i ⊆ A) (ha : ∀ i, ai i ≤ a)
    (hH : ∀ i, ∀ y ∈ H i, ∃ z ∈ Ai i, dist y z ≤ ai i)
    (hZ : ∀ z ∈ A, ∀ w ∉ Z, 10 * a ≤ dist z w) (hr : r ≤ 3 * a / 4) {x x' : X}
    (hx : x ∈ ⋃ i, thickening (ai i / 4) (H i)) (hxx' : dist x x' ≤ r) {w : X} (hw : w ∉ Z) :
    8 * a < dist x' w := by
  have h := lt_dist_of_mem_iUnion_thickening hA ha hH hZ hx hw
  have ht := dist_triangle x x' w
  linarith
