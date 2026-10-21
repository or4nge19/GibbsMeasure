/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Bases

/-!
# Orthonormal families in separable inner product spaces are countable

Two distinct vectors of an orthonormal family are at distance `√2`, so the open balls of radius
`√2 / 2` around them are pairwise disjoint; in a separable space a family of pairwise disjoint
nonempty open sets is countable (`Pairwise.countable_of_isOpen_disjoint`). Hence every
orthonormal family of a separable inner product space is countable (`Orthonormal.countable`),
and a separable Hilbert space has a countable Hilbert basis (`exists_countable_hilbertBasis`).

Searched (pin `d13f23b7`): `Analysis/InnerProductSpace/{l2Space,Orthonormal,Basic}.lean` and
`Topology/Bases.lean` have no countability statement for orthonormal families or Hilbert bases.
-/

@[expose] public section

open TopologicalSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **An orthonormal family in a separable inner product space is countable.** -/
theorem Orthonormal.countable [SeparableSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v) :
    Countable ι := by
  have hd : ∀ i j, i ≠ j → dist (v i) (v j) = √2 := fun i j hij ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), @norm_sub_sq 𝕜,
      hv.inner_eq_zero hij]
    simp [hv.1 i, hv.1 j]
    norm_num
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (√2 / 2))
    (fun i j hij ↦ ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by positivity)⟩)
  refine Metric.ball_disjoint_ball ?_
  rw [hd i j hij]
  linarith

/-- **A separable Hilbert space has a countable Hilbert basis.** -/
theorem exists_countable_hilbertBasis (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [SeparableSpace E] :
    ∃ (w : Set E) (_ : Countable w), Nonempty (HilbertBasis w 𝕜 E) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  exact ⟨w, b.orthonormal.countable, ⟨b⟩⟩
