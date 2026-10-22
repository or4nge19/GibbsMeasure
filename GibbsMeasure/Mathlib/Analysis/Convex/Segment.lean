/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Segment

/-!
# Open segments inside open segments

`openSegment_subset_openSegment_of_mem`: for `w` strictly between `x` and `y`, the open segment
from `x` to `w` lies in the open segment from `x` to `y`.
-/

@[expose] public section

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- An inner point of an inner segment is an inner point of the segment. -/
theorem openSegment_subset_openSegment_of_mem {x y w : E} (hw : w ∈ openSegment 𝕜 x y) :
    openSegment 𝕜 x w ⊆ openSegment 𝕜 x y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  rintro z ⟨c, d, hc, hd, hcd, rfl⟩
  refine ⟨c + d * a, d * b, by positivity, by positivity, ?_, ?_⟩
  · linear_combination d * hab + hcd
  · rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
