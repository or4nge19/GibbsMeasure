/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fintype.Defs

/-!
# Finiteness of the lexicographic synonym

Mathlib has `Lex.fintype` and `OrderDual.finite` but no `Finite (Lex α)`, so `Finite (α ×ₗ β)` is
not synthesized from `Finite α` and `Finite β`. This file adds the instance `Lex.finite`, the
`Finite` companion of `Lex.fintype`.
-/

@[expose] public section

instance Lex.finite (α : Type*) [Finite α] : Finite (Lex α) :=
  ‹Finite α›
