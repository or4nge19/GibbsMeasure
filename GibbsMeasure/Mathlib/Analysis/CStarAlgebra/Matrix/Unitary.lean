/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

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
and a Haar measure on them is a finite measure invariant on both sides. Inversion on `SU(n)`, the
adjoint, is continuous, so `SU(n)` is a compact topological group.
-/

@[expose] public section

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The unitary group of matrices is compact.** -/
theorem isCompact_unitaryGroup : IsCompact (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have hK : IsCompact {U : Matrix n n 𝕜 | ∀ i j, ‖U i j‖ ≤ 1} := by
    have h : {U : Matrix n n 𝕜 | ∀ i j, ‖U i j‖ ≤ 1} =
        Set.pi Set.univ fun _ : n ↦ Set.pi Set.univ fun _ : n ↦ Metric.closedBall (0 : 𝕜) 1 := by
      ext U
      change (∀ i j, ‖U i j‖ ≤ 1) ↔ ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, U i j ∈ Metric.closedBall 0 1
      simp
    rw [h]
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  exact hK.of_isClosed_subset (isClosed_unitary (R := Matrix n n 𝕜)) fun U hU i j ↦
    entry_norm_bound_of_unitary hU i j

instance : CompactSpace (unitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.1 isCompact_unitaryGroup

/-- **The special unitary group of matrices is compact.** -/
theorem isCompact_specialUnitaryGroup :
    IsCompact (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  refine isCompact_unitaryGroup.of_isClosed_subset ?_ fun U hU ↦
    (mem_specialUnitaryGroup_iff.1 hU).1
  have h : (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) =
      (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) ∩ {U | U.det = 1} := by
    ext U
    exact mem_specialUnitaryGroup_iff
  rw [h]
  exact isClosed_unitary.inter (isClosed_eq (continuous_id.matrix_det) continuous_const)

instance : CompactSpace (specialUnitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.1 isCompact_specialUnitaryGroup

/-- Inversion on `SU(n)` is the adjoint, a continuous map. -/
instance : ContinuousInv (specialUnitaryGroup n 𝕜) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk fun A ↦ (A⁻¹).2⟩

instance : IsTopologicalGroup (specialUnitaryGroup n 𝕜) where

end Matrix
