/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

/-!
# The norm of the sum of a list

* `List.norm_sum_le_sum_map_norm`: `‖l.sum‖ ≤ (l.map ‖·‖).sum`, the list form of
  `norm_multiset_sum_le`.
* `List.norm_sum_map_le_length_mul`: if `‖f x‖ ≤ C` on a list `l`, then
  `‖∑_{x ∈ l} f x‖ ≤ l.length * C`.

Intended home: `Mathlib/Analysis/Normed/Group/Basic.lean`.

## Searches

Mathlib `d13f23b7` has `norm_sum_le` for `Finset` sums and `List.norm_prod_le` for products in
normed rings, and `norm_multiset_sum_le` for multisets; no list form.
-/

@[expose] public section

namespace List

/-- **The norm of the sum of a list is at most the sum of the norms.** -/
theorem norm_sum_le_sum_map_norm {E : Type*} [SeminormedAddCommGroup E] (l : List E) :
    ‖l.sum‖ ≤ (l.map (‖·‖)).sum := by
  simpa using norm_multiset_sum_le (l : Multiset E)

theorem norm_sum_map_le_length_mul {ι E : Type*} [SeminormedAddCommGroup E] (l : List ι)
    (f : ι → E) {C : ℝ} (h : ∀ x ∈ l, ‖f x‖ ≤ C) : ‖(l.map f).sum‖ ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun x hx ↦ h x (by simp [hx])
    calc ‖f a + (l.map f).sum‖ ≤ ‖f a‖ + ‖(l.map f).sum‖ := norm_add_le _ _
      _ ≤ C + l.length * C := add_le_add h1 h2
      _ = ((l.length + 1 : ℕ) : ℝ) * C := by push_cast; ring

end List
