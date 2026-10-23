/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.List.Permutation

/-!
# Lengths of the insertions of an element

`List.length_of_mem_permutations'Aux`: every list obtained by inserting `x` into `s` has length
`s.length + 1`.

Intended home: `Mathlib/Data/List/Permutation.lean`.

## Searches

Mathlib `d13f23b7` has `List.length_permutations'Aux` (the number of insertions) and
`List.getElem_permutations'Aux`; no length of the members.
-/

@[expose] public section

theorem List.length_of_mem_permutations'Aux {α : Type*} {x : α} {s l : List α}
    (h : l ∈ List.permutations'Aux x s) : l.length = s.length + 1 := by
  induction s generalizing l with
  | nil => simp [List.permutations'Aux] at h; simp [h]
  | cons y s ih =>
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨l', hl', rfl⟩
    · simp
    · simp [ih hl']
