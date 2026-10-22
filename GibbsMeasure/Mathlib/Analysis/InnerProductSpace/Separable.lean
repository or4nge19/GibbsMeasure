/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Separable Hilbert spaces have countable Hilbert bases

Every Hilbert space has a Hilbert basis (`exists_hilbertBasis`), and in a separable space its
index is countable (`Orthonormal.countable`).
-/

@[expose] public section

/-- **A separable Hilbert space has a countable Hilbert basis.** -/
theorem exists_countable_hilbertBasis (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] :
    ∃ (w : Set E) (_ : Countable w), Nonempty (HilbertBasis w 𝕜 E) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact ⟨w, b.orthonormal.countable, ⟨b⟩⟩
