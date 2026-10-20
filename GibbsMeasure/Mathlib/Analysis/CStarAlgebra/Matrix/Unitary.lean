/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SpecialUnitary
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix

/-!
# The unitary and special unitary groups of matrices are compact

The unitary matrices are closed (`isClosed_unitary`) and have entries of norm at most `1`
(`Matrix.entry_norm_bound_of_unitary`), so they lie in a product of closed balls, a compact set:
`Matrix.isCompact_unitaryGroup`. The special unitary matrices are the closed subset where the
determinant is `1`: `Matrix.isCompact_specialUnitaryGroup`. Hence both groups are compact spaces,
and a Haar measure on them is a finite measure invariant on both sides. With
`Matrix.specialUnitaryGroup.instIsTopologicalGroup` (`GibbsMeasure.Mathlib.Topology.Algebra.Star.
SpecialUnitary`), `SU(n)` is a compact topological group.

Ported from LieDynamics `LieDynamics/ToMathlib/Analysis/CStarAlgebra/Matrix.lean` at `086a8cc`
(compactness part). The names match the open mathlib4#39146 (`CompactSpace` instances) and
mathlib4#39151 (topological group); delete this file when they merge.
-/

@[expose] public section

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

theorem isCompact_unitaryGroup : IsCompact (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : 𝕜) 1)
    isClosed_unitary fun _ hU i _ j _ ↦
      mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary hU i j)

instance unitaryGroup.instCompactSpace : CompactSpace (unitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

theorem isCompact_specialUnitaryGroup :
    IsCompact (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  isCompact_unitaryGroup.of_isClosed_subset
    (isClosed_unitary.inter (isClosed_eq continuous_id.matrix_det continuous_const))
    fun _ hU ↦ hU.1

instance specialUnitaryGroup.instCompactSpace : CompactSpace (specialUnitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.mp isCompact_specialUnitaryGroup

end Matrix
