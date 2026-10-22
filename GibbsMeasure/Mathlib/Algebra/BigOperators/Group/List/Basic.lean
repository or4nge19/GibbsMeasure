/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Sums of mapped lists

* `List.sum_map_sub_sum_map`: `∑ f - ∑ g = ∑ (f - g)` over a list;
* `List.sum_map_flatMap`: `∑_{y ∈ l.flatMap g} f y = ∑_{x ∈ l} ∑_{y ∈ g x} f y`.

Intended home: `Mathlib/Algebra/BigOperators/Group/List/Basic.lean`.

## Searches

Mathlib `d13f23b7` has `List.sum_map_add` (additive `List.prod_map_mul`) and `List.sum_flatten`;
no difference form for lists (the multiset `Multiset.sum_map_tsub` is for ordered subtraction)
and no `flatMap` form of the sum.
-/

@[expose] public section

namespace List

theorem sum_map_sub_sum_map {ι M : Type*} [AddCommGroup M] (l : List ι) (f g : ι → M) :
    (l.map f).sum - (l.map g).sum = (l.map fun x ↦ f x - g x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih, add_sub_add_comm]

theorem sum_map_flatMap {ι κ M : Type*} [AddCommMonoid M] (l : List ι) (g : ι → List κ)
    (f : κ → M) : ((l.flatMap g).map f).sum = (l.map fun x ↦ ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

end List
