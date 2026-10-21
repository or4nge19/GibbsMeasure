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
# The unitary group of a finite-dimensional C⋆-algebra is compact

The unitaries of a C⋆-ring lie in the closed unit ball and form a closed set
(`isClosed_unitary`); in a finite-dimensional normed algebra over `ℂ` closed balls are compact,
so the unitary group is compact (`isCompact_unitary`, `unitary.compactSpace`). For matrices this
is `Matrix.isCompact_unitaryGroup`. Searched: Mathlib at the pin (`isClosed_unitary`,
`Matrix.UnitaryGroup`; no compactness of `unitary A` for a finite-dimensional C⋆-algebra).
-/

@[expose] public section

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A]

/-- **The unitary group of a finite-dimensional C⋆-algebra is compact.** -/
theorem isCompact_unitary : IsCompact (unitary A : Set A) := by
  have : ProperSpace A := FiniteDimensional.proper ℂ A
  refine (isCompact_closedBall (0 : A) 1).of_isClosed_subset isClosed_unitary fun u hu ↦ ?_
  rw [mem_closedBall_zero_iff]
  rcases subsingleton_or_nontrivial A with h | h
  · simp [Subsingleton.elim u 0]
  · exact (CStarRing.norm_coe_unitary ⟨u, hu⟩).le

instance unitary.compactSpace : CompactSpace (unitary A) :=
  isCompact_iff_compactSpace.mp isCompact_unitary
