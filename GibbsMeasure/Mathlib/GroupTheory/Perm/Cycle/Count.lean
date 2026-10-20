/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.GroupTheory.Perm.Centralizer
public import GibbsMeasure.Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Counting full-support cyclic permutations

This file specializes Mathlib's cycle-type counting theorem to cyclic permutations whose support is
all of a finite type.  The resulting count is `(Fintype.card α - 1)!`, the combinatorial factor
needed for the one-block partition-lattice Möbius term.

## Tags

permutation, cycle, cycle type, finite count

Ported from ManyBody `ManyBody/ToMathlib/GroupTheory/Perm/Cycle/Count.lean`
at `1a9977c0` (module patch `99c9a1fe`).
-/

@[expose] public section


open Equiv

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation is a full-support cycle iff its cycle type is the singleton containing
`Fintype.card α`. -/
theorem isCycle_and_support_eq_univ_iff_cycleType_eq_singleton_card (σ : Perm α) :
    (σ.IsCycle ∧ σ.support = Finset.univ) ↔ σ.cycleType = {Fintype.card α} := by
  constructor
  · intro h
    rw [h.1.cycleType, h.2]
    simp
  · intro h
    have hcycle : σ.IsCycle := by
      rw [← card_cycleType_eq_one, h]
      simp
    refine ⟨hcycle, ?_⟩
    apply Finset.eq_univ_of_card
    calc
      σ.support.card = σ.cycleType.sum := σ.sum_cycleType.symm
      _ = Fintype.card α := by simp [h]

/-- Count full-support cyclic permutations by the cycle-type singleton `{Fintype.card α}`. -/
theorem card_isCycle_support_univ_eq_card_cycleType_singleton_card :
    Fintype.card {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ} =
      ({g | g.cycleType = {Fintype.card α}} : Finset (Perm α)).card := by
  apply Fintype.card_of_subtype
  intro σ
  simp [isCycle_and_support_eq_univ_iff_cycleType_eq_singleton_card (α := α) σ]

/-- The number of full-support cyclic permutations of a finite type with at least two elements is
`(Fintype.card α - 1)!`. -/
theorem card_isCycle_support_univ_eq_factorial_pred (hα : 2 ≤ Fintype.card α) :
    Fintype.card {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ} =
      Nat.factorial (Fintype.card α - 1) := by
  rw [card_isCycle_support_univ_eq_card_cycleType_singleton_card (α := α)]
  rw [card_of_cycleType_singleton (α := α) hα le_rfl]
  simp

end Equiv.Perm
