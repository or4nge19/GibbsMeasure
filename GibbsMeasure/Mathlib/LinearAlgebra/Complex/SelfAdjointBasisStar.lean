/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Star.BigOperators

/-!
# Coordinates in a basis of self-adjoint vectors and the adjoint

For a real basis `b` of the self-adjoint part of a complex star module, the vectors of the complex
basis `Module.Basis.ofSelfAdjoint b` are self-adjoint (`Module.Basis.star_ofSelfAdjoint`), and
conjugating the coordinates is taking the adjoint
(`Module.Basis.ofSelfAdjoint_equivFun_symm_star`, the reading of
`Module.Basis.ofSelfAdjoint_repr_star` from the coordinates to the vector).

For complex modules with a `star`, a linear map that commutes with `star` has a real matrix in a
basis of the source fixed by `star` and a basis of the target whose coordinates are conjugated by
`star` (`LinearMap.toMatrix_map_starRingEnd_of_star`); a matrix `M` is real when
`M.map (starRingEnd ℂ) = M`.

Searched (pin `d13f23b7`): Mathlib has `Complex.toMatrix_conjAe` (the matrix of the conjugation
of `ℂ` in the real basis `1`, `i`) and no statement on the matrix of a map commuting with `star`.
-/

@[expose] public section

namespace Module.Basis

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
  {κ : Type*} [Fintype κ]

/-- **The vectors of the complex basis are self-adjoint.** -/
theorem star_ofSelfAdjoint (b : Module.Basis κ ℝ (selfAdjoint A)) (a : κ) :
    star (b.ofSelfAdjoint a) = b.ofSelfAdjoint a := by
  rw [ofSelfAdjoint_apply, selfAdjoint.star_val_eq]

/-- **Conjugating the coordinates is taking the adjoint**: the vector with the coordinates
`star x` in `Module.Basis.ofSelfAdjoint b` is the adjoint of the vector with the coordinates
`x`. -/
theorem ofSelfAdjoint_equivFun_symm_star (b : Module.Basis κ ℝ (selfAdjoint A)) (x : κ → ℂ) :
    b.ofSelfAdjoint.equivFun.symm (star x) = star (b.ofSelfAdjoint.equivFun.symm x) := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [star_smul, star_ofSelfAdjoint, Pi.star_apply]

end Module.Basis

namespace LinearMap

/-- **The matrix of a linear map that commutes with `star` is real**: for complex modules `M₁`,
`M₂` with a `star`, a basis `v₁` of `M₁` whose vectors are fixed by `star`, a basis `v₂` of `M₂`
whose coordinates are conjugated by `star`, and a linear map `f` with `f (star x) = star (f x)`,
the matrix of `f` in `v₁`, `v₂` is fixed by the entrywise conjugation. -/
theorem toMatrix_map_starRingEnd_of_star {m n M₁ M₂ : Type*} [Fintype n] [Finite m]
    [DecidableEq n] [AddCommMonoid M₁] [Module ℂ M₁] [Star M₁] [AddCommMonoid M₂] [Module ℂ M₂]
    [Star M₂] (v₁ : Module.Basis n ℂ M₁) (v₂ : Module.Basis m ℂ M₂)
    (h₁ : ∀ j, star (v₁ j) = v₁ j)
    (h₂ : ∀ x i, v₂.repr (star x) i = starRingEnd ℂ (v₂.repr x i)) (f : M₁ →ₗ[ℂ] M₂)
    (hf : ∀ x, f (star x) = star (f x)) :
    (LinearMap.toMatrix v₁ v₂ f).map (starRingEnd ℂ) = LinearMap.toMatrix v₁ v₂ f :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, ← h₂, ← hf, h₁]

end LinearMap
