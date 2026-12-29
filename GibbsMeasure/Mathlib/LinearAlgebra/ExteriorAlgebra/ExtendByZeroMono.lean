/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# Pushing a Grassmann element along a strictly increasing map of the generators

The extension by zero along an injection `g` of the generators sends an ordered basis monomial
`e_S` to a multiple of `e_{g S}` (`map_extendByZero_basis`). When `g` is strictly increasing the
order of the factors is kept, so the multiple is `1` and the coefficients are carried over
unchanged:

* `ExteriorAlgebra.map_extendByZero_basis_of_strictMono`: `map (extendByZero g) e_S = e_{g S}`;
* `ExteriorAlgebra.repr_map_extendByZero_of_strictMono`: the coefficient of the image of `x` at
  `g S` is the coefficient of `x` at `S`;
* `ExteriorAlgebra.strictMono_lexMap`, `ExteriorAlgebra.strictMono_lexMap_toLex`: the induced map of
  the generators `κ ×ₗ Fin 2` is strictly increasing, in particular for the copy maps
  `x ↦ (i, x)` into a lexicographic product.

## Searches

`map_basis_of_single`, `repr_map_of_single` (a signed injection) and `map_basis_eq_prod_sort` (the
ordered product of the images) are on this library; declaration search for a strictly increasing
or order-embedding version of the extension by zero (`StrictMono` with `extendByZero` or
`lexMap`, `strictMono_lexMap`): no hit.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

section Basis

variable {R : Type*} [CommRing R] {I J : Type*} [Finite I] [LinearOrder I] [Finite J]
  [LinearOrder J] {g : I → J}

/-- **A strictly increasing map of the generators maps ordered monomials to ordered monomials**:
the extension by zero along a strictly increasing `g` sends the basis monomial `e_S` to
`e_{g S}`. -/
theorem map_extendByZero_basis_of_strictMono (hg : StrictMono g) (S : Finset I) :
    map (Function.ExtendByZero.linearMap R R g) ((Pi.basisFun R I).ExteriorAlgebra S) =
      (Pi.basisFun R J).ExteriorAlgebra (S.map ⟨g, hg.injective⟩) := by
  induction S using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert a s ha ih =>
    have hlt : ∀ y ∈ s.map ⟨g, hg.injective⟩, g a < y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact hg (ha x hx)
    rw [← ι_mul_basis_of_forall_lt (Pi.basisFun R I) ha, map_mul, map_apply_ι, ih,
      Pi.basisFun_apply, extendByZero_single hg.injective, ← Pi.basisFun_apply,
      ι_mul_basis_of_forall_lt (Pi.basisFun R J) hlt, map_insert, Function.Embedding.coeFn_mk]

/-- **The coefficients along a strictly increasing map of the generators**: the coefficient of
the extension by zero of `x` along a strictly increasing `g` at `g S` is the coefficient of `x`
at `S`. -/
theorem repr_map_extendByZero_of_strictMono (hg : StrictMono g) (x : ExteriorAlgebra R (I → R))
    (S : Finset I) :
    (Pi.basisFun R J).ExteriorAlgebra.repr (map (Function.ExtendByZero.linearMap R R g) x)
        (S.map ⟨g, hg.injective⟩) = (Pi.basisFun R I).ExteriorAlgebra.repr x S := by
  rw [repr_map_of_single hg.injective (f := Function.ExtendByZero.linearMap R R g) (c := 1)
    (fun i ↦ by rw [extendByZero_single hg.injective, Pi.one_apply, one_smul]) (S := S)
    (u := 1) (by rw [map_extendByZero_basis_of_strictMono hg, one_smul]) x, one_mul]

end Basis

section Lex

variable {κ κ' : Type*} [LinearOrder κ] [LinearOrder κ']

/-- **The induced map of the generators is strictly increasing** for a strictly increasing map of
the modes, in the lexicographic order of `κ ×ₗ Fin 2`. -/
theorem strictMono_lexMap {g : κ → κ'} (hg : StrictMono g) : StrictMono (lexMap g) := by
  intro q q' h
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨a', c'⟩, rfl⟩ := toLex.surjective q'
  rw [Prod.Lex.toLex_lt_toLex] at h
  simp only [lexMap, ofLex_toLex, Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (hg h)
  · exact Or.inr ⟨congrArg g h1, h2⟩

/-- **The copy maps are strictly increasing**: for `i` in a linear order, the map of the
generators induced by `x ↦ (i, x)` into the lexicographic product is strictly increasing. -/
theorem strictMono_lexMap_toLex {ι : Type*} [LinearOrder ι] (i : ι) :
    StrictMono (lexMap fun x : κ ↦ (toLex (i, x) : ι ×ₗ κ)) :=
  strictMono_lexMap fun _ _ h ↦ Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)

end Lex

end ExteriorAlgebra
