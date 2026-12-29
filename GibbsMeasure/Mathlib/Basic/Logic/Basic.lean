/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Basic.Logic.Basic

/-!
# A dependent `if` on an existence condition at its unique witness

`dite_and_exists_choose_eq`: the dependent `if` on `P ∧ ∃ a, q a` whose positive branch applies
`g` to the chosen witness is `g a` when `P` holds and `a` is the only witness of `q`. It evaluates
a definition that is truncated outside a condition and picks its value by choice, without
restating the condition (the condition is read off the definition by unification).
-/

public section

/-- **A truncated choice at its unique witness**: if `P` holds and `a` is the only `a'` with
`q a'`, then `(if h : P ∧ ∃ a, q a then g h.2.choose else b) = g a`. -/
theorem dite_and_exists_choose_eq {α : Sort*} {β : Sort*} {P : Prop} {q : α → Prop}
    [Decidable (P ∧ ∃ a, q a)] (g : α → β) (b : β) {a : α} (hP : P) (ha : q a)
    (huniq : ∀ a', q a' → a' = a) :
    (if h : P ∧ ∃ a, q a then g h.2.choose else b) = g a := by
  have hc : P ∧ ∃ a, q a := ⟨hP, a, ha⟩
  rw [dite_eq_left hc]
  exact congrArg g (huniq _ hc.2.choose_spec)
