/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Basis.Semilinear
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Coordinate bounds for semilinear maps between finite bases

A semilinear map between modules with finite bases over normed fields, twisted by an isometric
ring homomorphism, bounds every coordinate of its image by a fixed multiple of the `ℓ¹` norm of
the coordinates of its argument.

## Main results

* `Module.Basis.exists_norm_repr_semilinearMap_le`: `‖(f x)_i‖ ≤ C ∑_j ‖x_j‖` with `C ≥ 0`.
-/

@[expose] public section

namespace Module.Basis

/-- **Coordinate bound of a semilinear map**: for finite bases and an isometric twist, some
`C ≥ 0` bounds every coordinate `‖(f x)_i‖` by `C ∑_j ‖x_j‖`. -/
theorem exists_norm_repr_semilinearMap_le {𝕜 𝕜₂ M M₂ ι ι₂ : Type*} [NormedField 𝕜]
    [NormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ] [AddCommMonoid M] [AddCommMonoid M₂]
    [Module 𝕜 M] [Module 𝕜₂ M₂] [Fintype ι] [Finite ι₂] (b : Basis ι 𝕜 M)
    (b₂ : Basis ι₂ 𝕜₂ M₂) (f : M →ₛₗ[σ] M₂) :
    ∃ C, 0 ≤ C ∧ ∀ x i, ‖b₂.repr (f x) i‖ ≤ C * ∑ j, ‖b.repr x j‖ := by
  have := Fintype.ofFinite ι₂
  refine ⟨∑ i, ∑ j, ‖b₂.repr (f (b j)) i‖,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x i ↦ ?_⟩
  rw [repr_semilinearMap_apply b b₂ f x i, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, RingHomIsometric.norm_map, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (Finset.single_le_sum (f := fun j ↦ ‖b₂.repr (f (b j)) i‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖b₂.repr (f (b j)) i‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))

end Module.Basis
