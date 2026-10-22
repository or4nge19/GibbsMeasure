/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Segments are compact

In a real topological vector space a segment is the image of `[0, 1]` under the continuous line
map, hence compact (`isCompact_segment`), and closed in a Hausdorff space (`isClosed_segment`).
-/

@[expose] public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- A segment is compact. -/
theorem isCompact_segment (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

/-- A segment of a Hausdorff space is closed. -/
theorem isClosed_segment [T2Space E] (x y : E) : IsClosed (segment ℝ x y) :=
  (isCompact_segment x y).isClosed
