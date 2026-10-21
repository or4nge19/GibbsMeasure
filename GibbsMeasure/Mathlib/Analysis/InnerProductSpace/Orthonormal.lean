/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Orthonormal families in separable spaces are countable

The points of an orthonormal family are at distance `√2` from each other, so the open balls of
radius `1/2` about them are pairwise disjoint; in a separable space such a family of open sets is
countable (`Orthonormal.countable`). In particular a Hilbert basis `b` of a separable space has a
countable index (`b.orthonormal.countable`).
-/

@[expose] public section

open Metric

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Two distinct members of an orthonormal family are at distance at least `1`. -/
theorem Orthonormal.one_le_dist {v : ι → E} (hv : Orthonormal 𝕜 v) {i j : ι} (hij : i ≠ j) :
    1 ≤ dist (v i) (v j) := by
  have h := @norm_sub_sq 𝕜 E _ _ _ (v i) (v j)
  rw [hv.1 i, hv.1 j, hv.2 hij, map_zero, mul_zero, sub_zero] at h
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- **An orthonormal family in a separable space is countable.** -/
theorem Orthonormal.countable [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal 𝕜 v) : Countable ι :=
  Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ ball (v i) (1 / 2))
    (fun _ _ hij ↦ ball_disjoint_ball (by linarith [hv.one_le_dist hij])) (fun _ ↦ isOpen_ball)
    fun i ↦ ⟨v i, mem_ball_self (by norm_num)⟩
