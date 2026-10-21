/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Countable products of countably generated measurable spaces

A countable supremum of countably generated σ-algebras is countably generated
(`MeasurableSpace.CountablyGenerated.iSup`), hence so is a countable product of countably
generated measurable spaces (the instance `MeasurableSpace.CountablyGenerated.pi`). Pinned Mathlib
has the binary product and the subtype instances, not the `∀ i, α i` one.
-/

@[expose] public section

open Set

namespace MeasurableSpace

/-- A countable supremum of countably generated σ-algebras is countably generated. -/
theorem CountablyGenerated.iSup {β ι : Type*} [Countable ι] {m : ι → MeasurableSpace β}
    (h : ∀ i, @CountablyGenerated β (m i)) : @CountablyGenerated β (⨆ i, m i) := by
  choose b hbc hb using fun i ↦ (h i).isCountablyGenerated
  refine @CountablyGenerated.mk _ (⨆ i, m i) ⟨⋃ i, b i, countable_iUnion hbc, ?_⟩
  simp_rw [hb]
  exact iSup_generateFrom b

/-- A countable product of countably generated measurable spaces is countably generated. -/
instance CountablyGenerated.pi {ι : Type*} [Countable ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, CountablyGenerated (α i)] :
    CountablyGenerated (∀ i, α i) :=
  .iSup fun _ ↦ .comap _

end MeasurableSpace
