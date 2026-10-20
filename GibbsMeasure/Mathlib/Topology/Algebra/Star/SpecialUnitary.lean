/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Matrix

/-!
# `SU(n)` is a topological group

The special unitary group `Matrix.specialUnitaryGroup n α` is a submonoid of `Mₙ(α)`, with the
subspace topology; its inverse is `star`, which is continuous on matrices over a topological star
ring. So it is a topological group (`Matrix.specialUnitaryGroup.instIsTopologicalGroup`). For
`α = ℂ` it is second countable, as a subspace of `Mₙ(ℂ)`, so the multiplication and inversion are
measurable for its Borel σ-algebra (the trace of that of `Mₙ(ℂ)`, `Subtype.borelSpace`): the
setting of a Haar measure on `SU(n)`. The inclusion `Matrix.specialUnitaryGroup.toUnitary` into
`U(n)` is a topological embedding (`Matrix.specialUnitaryGroup.isEmbedding_toUnitary`).

Staged for `Mathlib.Topology.Algebra.Star.Unitary`, next to the topological group structure of
`unitary R`.
-/

@[expose] public section

namespace Matrix

variable {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α] [StarRing α] [TopologicalSpace α]
  [IsTopologicalRing α] [ContinuousStar α]

instance specialUnitaryGroup.instContinuousInv : ContinuousInv (specialUnitaryGroup n α) :=
  ⟨continuous_induced_rng.2 (continuous_star.comp continuous_subtype_val)⟩

instance specialUnitaryGroup.instIsTopologicalGroup :
    IsTopologicalGroup (specialUnitaryGroup n α) where

end Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `SU(n)` is second countable, as a subspace of `Mₙ(ℂ) = n → n → ℂ`. -/
instance specialUnitaryGroup.instSecondCountableTopology :
    SecondCountableTopology (specialUnitaryGroup n ℂ) :=
  have : SecondCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (SecondCountableTopology (n → n → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

/-- Multiplication on `SU(n)` is measurable: it is continuous, and `SU(n)` is second countable. -/
instance specialUnitaryGroup.instMeasurableMul₂ : MeasurableMul₂ (specialUnitaryGroup n ℂ) :=
  ContinuousMul.measurableMul₂

instance specialUnitaryGroup.instMeasurableInv : MeasurableInv (specialUnitaryGroup n ℂ) :=
  ContinuousInv.measurableInv

/-- The inclusion `SU(n) →* U(n)`. -/
noncomputable abbrev specialUnitaryGroup.toUnitary :
    specialUnitaryGroup n ℂ →* unitary (Matrix n n ℂ) :=
  Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup

@[simp]
theorem specialUnitaryGroup.coe_toUnitary (g : specialUnitaryGroup n ℂ) :
    ((specialUnitaryGroup.toUnitary g : unitary (Matrix n n ℂ)) : Matrix n n ℂ) = g :=
  rfl

/-- The inclusion `SU(n) →* U(n)` is a topological embedding. -/
theorem specialUnitaryGroup.isEmbedding_toUnitary :
    Topology.IsEmbedding (specialUnitaryGroup.toUnitary (n := n)) :=
  Topology.IsEmbedding.inclusion specialUnitaryGroup_le_unitaryGroup

end Matrix
