/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.List.Destutter

/-!
# Destuttering a list with a repeated or a new head

Staged for `Mathlib.Data.List.Destutter`. `List.destutter (· ≠ ·)` merges runs of equal entries;
on a list of lattice steps it counts the straight pieces of a path.

* `List.destutter_cons_cons_of_not`: a second entry not related to the first is dropped.
* `List.length_destutter_ne_cons_le`: a new head adds at most one run.
* `List.length_destutter_ne_append_le`: the runs of a concatenation are at most those of the parts.
-/

@[expose] public section

namespace List

variable {α : Type*}

/-- A second entry not related to the head is dropped by `destutter`. -/
theorem destutter_cons_cons_of_not (R : α → α → Prop) [DecidableRel R] {a b : α} (l : List α)
    (h : ¬R a b) : (a :: b :: l).destutter R = (a :: l).destutter R := by
  rw [destutter_cons_cons, destutter_cons', ite_eq_right h]

/-- A new head adds at most one run of equal entries. -/
theorem length_destutter_ne_cons_le [DecidableEq α] (a : α) (l : List α) :
    ((a :: l).destutter (· ≠ ·)).length ≤ (l.destutter (· ≠ ·)).length + 1 := by
  cases l with
  | nil => simp
  | cons b l =>
    rw [destutter_cons_cons, destutter_cons']
    by_cases h : a = b
    · subst h
      simp
    · simp [h]

/-- The runs of `a :: (l₁ ++ l₂)` after the head `a` are at most those of `a :: l₁` and `l₂`. -/
theorem length_destutter'_ne_append_le [DecidableEq α] (a : α) (l₁ l₂ : List α) :
    ((l₁ ++ l₂).destutter' (· ≠ ·) a).length ≤
      (l₁.destutter' (· ≠ ·) a).length + (l₂.destutter (· ≠ ·)).length := by
  induction l₁ generalizing a with
  | nil =>
    rw [nil_append, destutter'_nil, ← destutter_cons', length_singleton, Nat.add_comm]
    exact length_destutter_ne_cons_le a l₂
  | cons b l ih =>
    rw [cons_append, destutter'_cons, destutter'_cons]
    split_ifs with h
    · have := ih b
      simp only [length_cons]
      omega
    · exact ih a

/-- **The runs of a concatenation** (`destutter (· ≠ ·)`) are at most those of the two parts. -/
theorem length_destutter_ne_append_le [DecidableEq α] (l₁ l₂ : List α) :
    ((l₁ ++ l₂).destutter (· ≠ ·)).length ≤
      (l₁.destutter (· ≠ ·)).length + (l₂.destutter (· ≠ ·)).length := by
  cases l₁ with
  | nil => simp
  | cons a l =>
    rw [cons_append, destutter_cons', destutter_cons']
    exact length_destutter'_ne_append_le a l l₂

end List
