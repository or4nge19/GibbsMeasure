/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Count

/-!
# Counting measure along a measurable embedding

A measurable embedding `f` pushes counting measure forward to counting measure on its range:
`count.map f = count.restrict (range f)` (`MeasurableEmbedding.map_count`). Mathlib has the
inequality `Function.Injective.map_count_le`; for a measurable embedding the images of measurable
sets are measurable and `count` of an image is `count` of the set (`Set.InjOn.encard_image`).

## Searches

Mathlib `d13f23b7`, `MeasureTheory/Measure/Count.lean`: `count_apply`, `map_count_le`; no
equality for embeddings. The carrier's `MeasurableEquiv.map_count` is the surjective case.
-/

@[expose] public section

open MeasureTheory Set

namespace MeasurableEmbedding

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β}

/-- **A measurable embedding maps counting measure to counting measure on its range.** -/
theorem map_count (hf : MeasurableEmbedding f) :
    (Measure.count : Measure α).map f = Measure.count.restrict (range f) := by
  ext s hs
  rw [hf.map_apply, Measure.restrict_apply hs, Measure.count_apply (hf.measurable hs),
    Measure.count_apply (hs.inter hf.measurableSet_range), ← image_preimage_eq_inter_range,
    hf.injective.encard_image]

end MeasurableEmbedding
