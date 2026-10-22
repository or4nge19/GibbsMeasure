/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# A product of bounded nonnegative factors

`List.prod_map_le_pow_length`: if `0 ≤ f x ≤ C` on a list `l` in an ordered semiring, then
`∏_{x ∈ l} f x ≤ C ^ l.length`.

Intended home: `Mathlib/Algebra/Order/BigOperators/GroupWithZero/List.lean`.

## Searches

Mathlib `d13f23b7` has `List.prod_le_pow_length` for ordered monoids (`MulLeftMono`), which does
not apply to the multiplicative structure of `ℝ`, and `List.prod_nonneg`; no `C ^ length`
bound with nonnegative factors.
-/

@[expose] public section

namespace List

theorem prod_map_le_pow_length {ι R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (l : List ι) (f : ι → R) {C : R} (h0 : ∀ x ∈ l, 0 ≤ f x)
    (h : ∀ x ∈ l, f x ≤ C) : (l.map f).prod ≤ C ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have hC : 0 ≤ C := (h0 a (by simp)).trans (h a (by simp))
    exact mul_le_mul (h a (by simp)) (ih (fun x hx ↦ h0 x (by simp [hx]))
      fun x hx ↦ h x (by simp [hx])) (List.prod_nonneg fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h0 y (by simp [hy])) hC

end List
