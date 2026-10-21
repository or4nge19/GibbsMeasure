/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# The self-adjoint part is closed

In a topological star additive group with continuous star and Hausdorff topology the
self-adjoint elements form a closed set (`isClosed_selfAdjoint`), hence a complete subspace of a
complete uniform additive group (`selfAdjoint.completeSpace`). Searched: Mathlib at the pin
(`Mathlib/Algebra/Star/SelfAdjoint`, `Mathlib/Topology/Algebra/Star`; no closedness or
completeness instance for `selfAdjoint`).
-/

@[expose] public section

variable {R : Type*} [AddGroup R] [StarAddMonoid R] [TopologicalSpace R] [ContinuousStar R]
  [T2Space R]

/-- **The self-adjoint elements form a closed set.** -/
theorem isClosed_selfAdjoint : IsClosed (selfAdjoint R : Set R) :=
  isClosed_eq continuous_star continuous_id

instance selfAdjoint.completeSpace {R : Type*} [AddGroup R] [StarAddMonoid R] [UniformSpace R]
    [ContinuousStar R] [T2Space R] [CompleteSpace R] : CompleteSpace (selfAdjoint R) :=
  isClosed_selfAdjoint.completeSpace_coe
