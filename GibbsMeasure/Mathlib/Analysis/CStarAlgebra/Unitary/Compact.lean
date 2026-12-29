/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The unitary group of a proper C⋆-ring is compact

The unitaries of a C⋆-ring lie in the closed unit ball and form a closed set
(`isClosed_unitary`); in a proper C⋆-ring closed balls are compact, so the unitary group is
compact (`isCompact_unitary`). A finite-dimensional normed algebra over `ℂ` is proper
(`FiniteDimensional.proper`), so its unitary group is a compact space (`unitary.compactSpace`). For
matrices this is `Matrix.isCompact_unitaryGroup`. Searched: Mathlib at the pin (`isClosed_unitary`,
`Matrix.UnitaryGroup`; no compactness of `unitary A`).

## Provenance

`isCompact_unitary` has the statement of QuantumlibCore's (HEAD `6a7a0222`,
`QuantumlibCore/ToMathlib/Analysis/InnerProductSpace/OrthogonalGroup.lean`, Axiomatic AI: a proper
C⋆-ring), more general than the carrier's earlier finite-dimensional one; the proof is the
carrier's.
-/

@[expose] public section

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- **The unitary group of a proper C⋆-ring is compact.** -/
theorem isCompact_unitary [ProperSpace A] : IsCompact (unitary A : Set A) := by
  refine (isCompact_closedBall (0 : A) 1).of_isClosed_subset isClosed_unitary fun u hu ↦ ?_
  rw [mem_closedBall_zero_iff]
  rcases subsingleton_or_nontrivial A with h | h
  · simp [Subsingleton.elim u 0]
  · exact (CStarRing.norm_coe_unitary ⟨u, hu⟩).le

instance unitary.compactSpace [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] :
    CompactSpace (unitary A) :=
  have : ProperSpace A := FiniteDimensional.proper ℂ A
  isCompact_iff_compactSpace.mp isCompact_unitary
