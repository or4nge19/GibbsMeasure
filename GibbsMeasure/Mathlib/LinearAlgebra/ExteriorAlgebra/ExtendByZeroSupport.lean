/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# The coefficient support of a Grassmann element pushed along an injection

An injection `g : I → J` of the generators sends a basis monomial `e_S` to a multiple of
`e_{g S}` (`map_extendByZero_basis`). Hence every nonzero coefficient of the image of `x` under
the extension by zero along `g` sits at the image `g S` of a set of generators:

* `exists_map_eq_of_basis_repr_map_extendByZero_ne_zero`.

## Searches

`repr_map_of_single` (the coefficient at `g S`) and `map_coeffRestrict_of_single` are in
`ExtendByZero.lean`; declaration search for the coefficients of a pushed element away from the
images (`map_extendByZero` with `repr` or `ne_zero`): no hit.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {I J : Type*} [Finite I] [LinearOrder I] [Finite J]
  [LinearOrder J] {g : I → J}

/-- **The coefficients of a pushed element sit on images of sets of generators**: if the image of
`x` under the extension by zero along the injection `g` has a nonzero coefficient at the ordered
monomial `e_U`, then `U = g S` for a set `S` of generators of `I`. -/
theorem exists_map_eq_of_basis_repr_map_extendByZero_ne_zero (hg : Function.Injective g)
    (x : ExteriorAlgebra R (I → R)) {U : Finset J}
    (hU : (Pi.basisFun R J).ExteriorAlgebra.repr
      (map (Function.ExtendByZero.linearMap R R g) x) U ≠ 0) :
    ∃ S : Finset I, S.map ⟨g, hg⟩ = U := by
  by_contra h
  push Not at h
  refine hU ?_
  have h0 : (Finsupp.lapply U).comp ((Pi.basisFun R J).ExteriorAlgebra.repr.toLinearMap.comp
      (map (Function.ExtendByZero.linearMap R R g)).toLinearMap) = 0 := by
    refine (Pi.basisFun R I).ExteriorAlgebra.ext fun S ↦ ?_
    obtain ⟨u, hu⟩ := map_extendByZero_basis (R := R) hg S
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe, Finsupp.lapply_apply, LinearMap.zero_apply]
    rw [hu, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (h S).symm, smul_zero]
  exact LinearMap.congr_fun h0 x

end ExteriorAlgebra
