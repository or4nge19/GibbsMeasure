/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coordinates of the image of a semilinear map

For bases `b` of `M` (finite index) and `b₂` of `M₂` and a semilinear map `f : M →ₛₗ[σ] M₂`, the
coordinates of `f x` are the `σ`-twisted combination of the coordinates of `x` with the matrix
coefficients `b₂.repr (f (b j)) i`.

## Main results

* `Module.Basis.repr_semilinearMap_apply`: `(f x)_i = ∑_j σ (x_j) (f b_j)_i`.
-/

@[expose] public section

namespace Module.Basis

/-- **The coordinates of the image of a semilinear map**: `(f x)_i = ∑_j σ (x_j) (f b_j)_i`. -/
theorem repr_semilinearMap_apply {R R₂ M M₂ ι ι₂ : Type*} [CommSemiring R] [CommSemiring R₂]
    {σ : R →+* R₂} [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] [Fintype ι]
    (b : Basis ι R M) (b₂ : Basis ι₂ R₂ M₂) (f : M →ₛₗ[σ] M₂) (x : M) (i : ι₂) :
    b₂.repr (f x) i = ∑ j, σ (b.repr x j) * b₂.repr (f (b j)) i := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, LinearMap.map_smulₛₗ, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]

end Module.Basis
