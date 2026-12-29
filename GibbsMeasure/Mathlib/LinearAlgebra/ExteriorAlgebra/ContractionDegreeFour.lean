/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.CliffordAlgebra.ContractionLeibniz
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PairContractionCoeff
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.EvenNilpotent

/-!
# The scalar part of iterated left derivatives: coefficients of degree two and four

In the exterior algebra of a module with a basis `b` indexed by a linearly ordered type, the
scalar part of an iterated left derivative `∂_s ∂_r ∂_q ∂_p x`, `∂_i = contractLeft (b.coord i)`,
is the coefficient of `x` at the monomial `b_{{p, q, r, s}}` up to a sign that does not depend
on `x`. For an element `y` fixed by the grade involution and without scalar part, the scalar
part of four derivatives of `y * y` is twice the Pfaffian of the scalar parts of the second
derivatives of `y`. This file owns:

* `ExteriorAlgebra.algebraMapInv_involute`, `ExteriorAlgebra.algebraMapInv_eq_zero_of_involute`:
  the scalar part is invariant under the grade involution, and vanishes on the elements that
  the grade involution negates (`2` invertible);
* `ExteriorAlgebra.algebraMapInv_contractLeft_coord_coord`,
  `ExteriorAlgebra.exists_algebraMapInv_contractLeft_coord₄`: the scalar part of two and of four
  coordinate derivatives;
* `ExteriorAlgebra.algebraMapInv_contractLeft₄_mul_self`: for functionals `d₁, …, d₄`,
  `(∂₄ ∂₃ ∂₂ ∂₁ (y * y))_∅ = 2 (c₁₂ c₃₄ - c₁₃ c₂₄ + c₁₄ c₂₃)` with `c_{ij} = (∂_j ∂_i y)_∅`.

## Searches

`ExteriorAlgebra.basis_repr_contractLeft_coord` (this library, `PairContractionCoeff`) is the
coefficient of one derivative. Declaration search in pinned Mathlib, on Mathlib master and in
this library for `algebraMapInv` with `involute` and for a Pfaffian: no hit (this library's
`Wick` states Wick's theorem for Berezin integrals of products of generators).
-/

@[expose] public section

open Finset Module

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The scalar part is invariant under the grade involution.** -/
theorem algebraMapInv_involute (x : ExteriorAlgebra R M) :
    algebraMapInv (CliffordAlgebra.involute x) = algebraMapInv x := by
  have h : (algebraMapInv : ExteriorAlgebra R M →ₐ[R] R).comp CliffordAlgebra.involute =
      algebraMapInv := by
    ext m
    simp [algebraMapInv]
  exact AlgHom.congr_fun h x

/-- **The scalar part of an element negated by the grade involution is `0`**, `2` being
invertible. -/
theorem algebraMapInv_eq_zero_of_involute [Invertible (2 : R)] {x : ExteriorAlgebra R M}
    (hx : CliffordAlgebra.involute x = -x) : algebraMapInv x = 0 := by
  have h := algebraMapInv_involute x
  rw [hx, map_neg] at h
  have h2 : (2 : R) * algebraMapInv x = 0 := by linear_combination -h
  calc algebraMapInv x = ⅟(2 : R) * ((2 : R) * algebraMapInv x) := by
        rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = 0 := by rw [h2, mul_zero]

section Coord

variable {I : Type*} [Finite I] [LinearOrder I] (b : Basis I R M)

/-- **The scalar part of a coordinate derivative** is the coefficient at the generator. -/
theorem algebraMapInv_contractLeft_coord (s : I) (x : ExteriorAlgebra R M) :
    algebraMapInv (CliffordAlgebra.contractLeft (b.coord s) x) =
      b.ExteriorAlgebra.repr x {s} := by
  rw [← repr_empty_eq_algebraMapInv b, basis_repr_contractLeft_coord,
    ite_eq_right (Finset.notMem_empty s), Finset.filter_empty, Finset.card_empty, pow_zero, one_mul,
    insert_empty_eq]

/-- **The scalar part of two coordinate derivatives**: for `p ≠ q`,
`(∂_q ∂_p x)_∅ = (-1) ^ #{i ∈ {q} | i < p} x_{{p, q}}`. -/
theorem algebraMapInv_contractLeft_coord_coord {p q : I} (hpq : p ≠ q)
    (x : ExteriorAlgebra R M) :
    algebraMapInv (CliffordAlgebra.contractLeft (b.coord q)
        (CliffordAlgebra.contractLeft (b.coord p) x)) =
      (-1 : R) ^ #{i ∈ ({q} : Finset I) | i < p} * b.ExteriorAlgebra.repr x {p, q} := by
  rw [algebraMapInv_contractLeft_coord, basis_repr_contractLeft_coord,
    ite_eq_right (fun h ↦ hpq (Finset.mem_singleton.1 h))]

/-- **The scalar part of four coordinate derivatives**: for distinct `p, q, r, s` there is a
sign `σ = ±1` with `(∂_s ∂_r ∂_q ∂_p x)_∅ = σ x_{{p, q, r, s}}` for every `x`. -/
theorem exists_algebraMapInv_contractLeft_coord₄ {p q r s : I} (hpq : p ≠ q) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    ∃ σ : R, (σ = 1 ∨ σ = -1) ∧ ∀ x : ExteriorAlgebra R M,
      algebraMapInv (CliffordAlgebra.contractLeft (b.coord s)
        (CliffordAlgebra.contractLeft (b.coord r) (CliffordAlgebra.contractLeft (b.coord q)
          (CliffordAlgebra.contractLeft (b.coord p) x)))) =
        σ * b.ExteriorAlgebra.repr x {p, q, r, s} := by
  have hr : r ∉ ({s} : Finset I) := fun h ↦ hrs (Finset.mem_singleton.1 h)
  have hq : q ∉ ({r, s} : Finset I) := fun h ↦ by
    rcases Finset.mem_insert.1 h with h | h
    · exact hqr h
    · exact hqs (Finset.mem_singleton.1 h)
  have hp : p ∉ ({q, r, s} : Finset I) := fun h ↦ by
    rcases Finset.mem_insert.1 h with h | h
    · exact hpq h
    · rcases Finset.mem_insert.1 h with h | h
      · exact hpr h
      · exact hps (Finset.mem_singleton.1 h)
  refine ⟨(-1 : R) ^ (#{i ∈ ({s} : Finset I) | i < r} + #{i ∈ ({r, s} : Finset I) | i < q} +
    #{i ∈ ({q, r, s} : Finset I) | i < p}), neg_one_pow_eq_or R _, fun x ↦ ?_⟩
  rw [algebraMapInv_contractLeft_coord, basis_repr_contractLeft_coord, ite_eq_right hr,
    basis_repr_contractLeft_coord, ite_eq_right hq, basis_repr_contractLeft_coord, ite_eq_right hp,
    pow_add, pow_add]
  ring

end Coord

/-- **The scalar part of four derivatives of a square** (the Pfaffian of the second
derivatives): for functionals `d₁, d₂, d₃, d₄` and an element `y` fixed by the grade involution
and without scalar part, `2` being invertible,
`(∂₄ ∂₃ ∂₂ ∂₁ (y * y))_∅ = 2 (c₁₂ c₃₄ - c₁₃ c₂₄ + c₁₄ c₂₃)`, `c_{ij} = (∂_j ∂_i y)_∅`. -/
theorem algebraMapInv_contractLeft₄_mul_self [Invertible (2 : R)]
    (d₁ d₂ d₃ d₄ : Module.Dual R M) {y : ExteriorAlgebra R M}
    (hy : CliffordAlgebra.involute y = y) (h0 : algebraMapInv y = 0) :
    algebraMapInv (CliffordAlgebra.contractLeft d₄ (CliffordAlgebra.contractLeft d₃
        (CliffordAlgebra.contractLeft d₂ (CliffordAlgebra.contractLeft d₁ (y * y))))) =
      2 * (algebraMapInv (CliffordAlgebra.contractLeft d₂ (CliffordAlgebra.contractLeft d₁ y)) *
          algebraMapInv (CliffordAlgebra.contractLeft d₄ (CliffordAlgebra.contractLeft d₃ y)) -
        algebraMapInv (CliffordAlgebra.contractLeft d₃ (CliffordAlgebra.contractLeft d₁ y)) *
          algebraMapInv (CliffordAlgebra.contractLeft d₄ (CliffordAlgebra.contractLeft d₂ y)) +
        algebraMapInv (CliffordAlgebra.contractLeft d₄ (CliffordAlgebra.contractLeft d₁ y)) *
          algebraMapInv (CliffordAlgebra.contractLeft d₃
            (CliffordAlgebra.contractLeft d₂ y))) := by
  have e1 : ∀ d : Module.Dual R M, CliffordAlgebra.involute (CliffordAlgebra.contractLeft d y) =
      -CliffordAlgebra.contractLeft d y := fun d ↦ by
    rw [CliffordAlgebra.involute_contractLeft, hy]
  have e2 : ∀ d d' : Module.Dual R M, CliffordAlgebra.involute
      (CliffordAlgebra.contractLeft d' (CliffordAlgebra.contractLeft d y)) =
      CliffordAlgebra.contractLeft d' (CliffordAlgebra.contractLeft d y) := fun d d' ↦ by
    rw [CliffordAlgebra.involute_contractLeft, e1, map_neg, neg_neg]
  have e3 : ∀ d d' d'' : Module.Dual R M, CliffordAlgebra.involute
      (CliffordAlgebra.contractLeft d'' (CliffordAlgebra.contractLeft d'
        (CliffordAlgebra.contractLeft d y))) =
      -CliffordAlgebra.contractLeft d'' (CliffordAlgebra.contractLeft d'
        (CliffordAlgebra.contractLeft d y)) := fun d d' d'' ↦ by
    rw [CliffordAlgebra.involute_contractLeft, e2]
  have z1 : ∀ d : Module.Dual R M, algebraMapInv (CliffordAlgebra.contractLeft d y) = 0 :=
    fun d ↦ algebraMapInv_eq_zero_of_involute (e1 d)
  have z3 : ∀ d d' d'' : Module.Dual R M, algebraMapInv (CliffordAlgebra.contractLeft d''
      (CliffordAlgebra.contractLeft d' (CliffordAlgebra.contractLeft d y))) = 0 :=
    fun d d' d'' ↦ algebraMapInv_eq_zero_of_involute (e3 d d' d'')
  simp only [CliffordAlgebra.contractLeft_mul, map_add, map_neg, map_mul, hy, e1, e2, e3, h0, z1,
    z3, neg_mul, mul_zero, zero_mul, add_zero, zero_add, neg_zero]
  ring

end ExteriorAlgebra

/-! ### Axiom guards -/

/-- info:
'ExteriorAlgebra.algebraMapInv_involute' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.algebraMapInv_involute

/-- info:
'ExteriorAlgebra.algebraMapInv_eq_zero_of_involute' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.algebraMapInv_eq_zero_of_involute

/-- info:
'ExteriorAlgebra.algebraMapInv_contractLeft_coord' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.algebraMapInv_contractLeft_coord

/-- info:
'ExteriorAlgebra.algebraMapInv_contractLeft_coord_coord' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.algebraMapInv_contractLeft_coord_coord

/-- info:
'ExteriorAlgebra.exists_algebraMapInv_contractLeft_coord₄' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.exists_algebraMapInv_contractLeft_coord₄

/-- info:
'ExteriorAlgebra.algebraMapInv_contractLeft₄_mul_self' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.algebraMapInv_contractLeft₄_mul_self
