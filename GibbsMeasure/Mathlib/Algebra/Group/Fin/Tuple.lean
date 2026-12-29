/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.Fin.Tuple
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Adding a unit vector to a tuple built with `Fin.cons`

`Fin.cons x v + Pi.single 0 a = Fin.cons (x + a) v` and
`Fin.cons x v + Pi.single i.succ a = Fin.cons x (v + Pi.single i a)`: a step of `ℤ^{n+1}` in the
first direction moves the first coordinate, a step in the direction `i.succ` moves the tail.
-/

@[expose] public section

namespace Fin

variable {n : ℕ} {α : Type*} [AddZeroClass α]

theorem cons_add_single_zero (x : α) (v : Fin n → α) (a : α) :
    (Fin.cons x v : Fin (n + 1) → α) + Pi.single 0 a = Fin.cons (x + a) v := by
  funext j
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp

theorem cons_add_single_succ (x : α) (v : Fin n → α) (i : Fin n) (a : α) :
    (Fin.cons x v : Fin (n + 1) → α) + Pi.single i.succ a = Fin.cons x (v + Pi.single i a) := by
  funext j
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp [Pi.single_apply]

end Fin
