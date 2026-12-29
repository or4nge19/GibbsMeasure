/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive

/-!
# Restricted Euclidean norms from dual pairings

A uniform bound on pairings with tests supported in a finite set bounds the Euclidean norm
on that set. This applies over both real and complex scalars and includes the empty set.
-/

@[expose] public section

open Finset RCLike

namespace Matrix

/-- A restricted Euclidean norm is bounded by its dual pairings against supported tests.
Nonnegativity of the bound is necessary when the set is empty. -/
theorem sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le
    {Z 𝕜 : Type*} [Fintype Z] [RCLike 𝕜] (S : Finset Z) {v : Z → 𝕜} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ g : Z → 𝕜, (∀ i, g i ≠ 0 → i ∈ S) →
      ‖star g ⬝ᵥ v‖ ≤ R * Real.sqrt (∑ i, ‖g i‖ ^ 2)) :
    Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) ≤ R := by
  classical
  let w : Z → 𝕜 := fun i ↦ if i ∈ S then v i else 0
  have hs : ∑ i, ‖w i‖ ^ 2 = ∑ i ∈ S, ‖v i‖ ^ 2 := by
    calc
      _ = ∑ i, if i ∈ S then ‖v i‖ ^ 2 else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S <;> simp [w, hi]
      _ = _ := by simp
  have hp : star w ⬝ᵥ v = star w ⬝ᵥ w := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [w, hi]
  have hw := h w (fun i hi ↦ by by_contra hn; exact hi (by simp [w, hn]))
  have he : ∑ i ∈ S, ‖v i‖ ^ 2 ≤ R * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) := by
    calc
      ∑ i ∈ S, ‖v i‖ ^ 2 = re (star w ⬝ᵥ w) := by rw [re_star_dotProduct_self w, hs]
      _ ≤ ‖star w ⬝ᵥ w‖ := re_le_norm _
      _ = ‖star w ⬝ᵥ v‖ := by rw [hp]
      _ ≤ _ := by simpa only [hs] using hw
  have hs0 : 0 ≤ ∑ i ∈ S, ‖v i‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  by_cases hz : Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) = 0
  · simpa only [hz] using hR
  · have ht : 0 < Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ ht).mp
    simpa only [← sq, Real.sq_sqrt hs0, mul_comm R] using he

/-- The triangle inequality for a finite sum in a restricted Euclidean norm. -/
theorem sqrt_sum_norm_sq_sum_le {I Z 𝕜 : Type*} [RCLike 𝕜]
    (s : Finset I) (P : Finset Z) (v : I → Z → 𝕜) :
    Real.sqrt (∑ z ∈ P, ‖∑ i ∈ s, v i z‖ ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∑ z ∈ P, ‖v i z‖ ^ 2) := by
  classical
  let w (i : I) : EuclideanSpace 𝕜 P := WithLp.toLp 2 fun z ↦ v i z
  have heq (f : Z → 𝕜) : ‖(WithLp.toLp 2 fun z : P ↦ f z : EuclideanSpace 𝕜 P)‖ =
      Real.sqrt (∑ z ∈ P, ‖f z‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_coe_sort P (fun z ↦ ‖f z‖ ^ 2)
  have hsum : ∑ i ∈ s, w i =
      (WithLp.toLp 2 fun z : P ↦ ∑ i ∈ s, v i z : EuclideanSpace 𝕜 P) := by
    ext z
    simp only [WithLp.ofLp_sum, Finset.sum_apply, w]
  calc
    _ = ‖∑ i ∈ s, w i‖ := by rw [hsum]; exact (heq (fun z ↦ ∑ i ∈ s, v i z)).symm
    _ ≤ ∑ i ∈ s, ‖w i‖ := norm_sum_le s w
    _ = _ := sum_congr rfl fun i _ ↦ heq (v i)

end Matrix
