/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Unitary
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Basic

/-!
# The special unitary group is a Polish space

A compact metrizable space is Polish (`PolishSpace.of_compactSpace_metrizableSpace`): under a
compatible metric it is complete and second countable. In particular `SU(n)` is Polish
(`Matrix.specialUnitaryGroup.instPolishSpace`), and with its Borel σ-algebra the fields
`links → SU(n)` of a finite lattice form a standard Borel space, where the Lusin–Souslin theorem
applies.
-/

@[expose] public section

open TopologicalSpace

/-- **A compact metrizable space is Polish.** -/
theorem PolishSpace.of_compactSpace_metrizableSpace (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] : PolishSpace X := by
  let := metrizableSpaceMetric X
  have : CompleteSpace X := complete_of_compact
  infer_instance

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

instance specialUnitaryGroup.instPolishSpace : PolishSpace (specialUnitaryGroup n 𝕜) :=
  have : MetrizableSpace (Matrix n n 𝕜) := inferInstanceAs (MetrizableSpace (n → n → 𝕜))
  have : MetrizableSpace (specialUnitaryGroup n 𝕜) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  .of_compactSpace_metrizableSpace _

end Matrix
