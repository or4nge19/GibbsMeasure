/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fintype.Powerset

/-!
# Finiteness of finite subsets

The type of finite subsets of a finite type is finite without a chosen enumeration.
-/

@[expose] public section

instance Finset.instFinite {α : Type*} [Finite α] : Finite (Finset α) :=
  Finite.of_injective (fun s : Finset α ↦ (s : Set α)) Finset.coe_injective
