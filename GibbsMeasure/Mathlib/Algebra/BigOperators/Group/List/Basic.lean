/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sums and products of mapped lists

* `List.sum_map_sub_sum_map`: `∑ f - ∑ g = ∑ (f - g)` over a list;
* `List.sum_map_flatMap`: `∑_{y ∈ l.flatMap g} f y = ∑_{x ∈ l} ∑_{y ∈ g x} f y`;
* `List.sum_map_finsetSum`: a list sum and a `Finset` sum commute.
* `SemiconjBy.list_prod`: one intertwiner passes through an ordered product.

Intended home: `Mathlib/Algebra/BigOperators/Group/List/Basic.lean`.

## Searches

Mathlib `d13f23b7` has `List.sum_map_add` (additive `List.prod_map_mul`) and `List.sum_flatten`;
no difference form for lists (the multiset `Multiset.sum_map_tsub` is for ordered subtraction)
no `flatMap` form of the sum and no exchange with `Finset` sums.
-/

@[expose] public section

namespace List

/-- A fixed intertwiner passes through an ordered product, preserving its order. -/
theorem _root_.SemiconjBy.list_prod {ι M : Type*} [Monoid M] (a : M) (l : List ι)
    (f g : ι → M) (h : ∀ i ∈ l, SemiconjBy a (f i) (g i)) :
    SemiconjBy a (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => exact SemiconjBy.one_right a
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_right (ih fun j hj ↦ h j (by simp [hj]))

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

theorem sum_map_finsetSum {ι κ M : Type*} [AddCommMonoid M] (l : List ι) (s : Finset κ)
    (f : ι → κ → M) :
    (l.map fun x ↦ ∑ y ∈ s, f x y).sum = ∑ y ∈ s, (l.map fun x ↦ f x y).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

/-- A mapped product splits when each right factor commutes with the later left factors.
The left factors need not commute with each other. -/
theorem prod_map_mul_of_commute {ι M : Type*} [Monoid M] (l : List ι) (f g : ι → M)
    (h : l.Pairwise fun i j ↦ Commute (g i) (f j)) :
    (l.map fun i ↦ f i * g i).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h
    have hc : Commute (g a) (l.map f).prod :=
      Commute.list_prod_right _ _ fun _ hz ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
        exact ha b hb
    simp only [List.map_cons, List.prod_cons, ih hl]
    exact hc.mul_mul_mul_comm _ _

/-- Mutually commuting outer factors can be collected around an ordered product.
No commutation between the middle factors is required. -/
theorem prod_map_mul_mul_of_commute {ι M : Type*} [Monoid M] (l : List ι) (h x : ι → M)
    (hh : l.Pairwise fun i j ↦ Commute (h i) (h j))
    (hx : l.Pairwise fun i j ↦ Commute (h i) (x j))
    (xh : l.Pairwise fun i j ↦ Commute (x i) (h j)) :
    (l.map fun i ↦ h i * x i * h i).prod =
      (l.map h).prod * (l.map x).prod * (l.map h).prod := by
  rw [prod_map_mul_of_commute l (fun i ↦ h i * x i) h
    (hh.and hx |>.imp fun hc ↦ hc.1.mul_right hc.2),
    prod_map_mul_of_commute l h x xh]

end List
