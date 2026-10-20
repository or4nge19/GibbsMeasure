/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Full-support cyclic permutations

This file adds small reusable API around Mathlib's equivalence between cyclic permutations and
concrete `Cycle`s. The main point is the full-support restriction: cyclic permutations whose
support is all of `α` are equivalent to nontrivial nodup cycles whose `toFinset` is all of `α`.

## Tags

permutation, cycle, cyclic permutation, full support

Ported from ManyBody `ManyBody/ToMathlib/GroupTheory/Perm/Cycle/Concrete.lean`
at `1a9977c0` (module patch `99c9a1fe`).
-/

@[expose] public section


open Equiv

namespace Cycle

variable {α : Type*} [DecidableEq α] {s : Cycle α} {x : α}

/-- Membership in the finset attached to a `Cycle` is the same as membership in the cycle. -/
@[simp]
theorem mem_toFinset : x ∈ s.toFinset ↔ x ∈ s := by
  induction s using Quotient.inductionOn'
  simp [toFinset]

end Cycle

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Flatten the subtype of nodup nontrivial cycles with full `toFinset` support.

This keeps the public type pleasant while allowing `Fintype` to reuse Mathlib's existing finite
instance for `{s : Cycle α // s.Nodup ∧ s.Nontrivial}`. -/
def nodupNontrivialCycleSupportUnivEquiv :
    {s : Cycle α // s.Nodup ∧ s.Nontrivial ∧ s.toFinset = Finset.univ} ≃
      {s : {s : Cycle α // s.Nodup ∧ s.Nontrivial} // s.1.toFinset = Finset.univ} where
  toFun s := ⟨⟨s.1, s.2.1, s.2.2.1⟩, s.2.2.2⟩
  invFun s := ⟨s.1.1, s.1.2.1, s.1.2.2, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Full-support nontrivial nodup concrete cycles form a finite type. -/
noncomputable instance instFintypeNodupNontrivialCycleSupportUniv :
    Fintype {s : Cycle α // s.Nodup ∧ s.Nontrivial ∧ s.toFinset = Finset.univ} :=
  Fintype.ofEquiv {s : {s : Cycle α // s.Nodup ∧ s.Nontrivial} //
      s.1.toFinset = Finset.univ} (nodupNontrivialCycleSupportUnivEquiv (α := α)).symm

/-- Mathlib's `isoCycle`, restricted to cyclic permutations with full support.

This is the canonical bridge for counting full-support cycles by counting rotation classes of
nodup lists using every element of `α` exactly once. -/
def isoCycleSupportUniv :
    {f : Perm α // f.IsCycle ∧ f.support = Finset.univ} ≃
      {s : Cycle α // s.Nodup ∧ s.Nontrivial ∧ s.toFinset = Finset.univ} where
  toFun f := by
    refine ⟨(isoCycle ⟨f.1, f.2.1⟩).1, ?_, ?_, ?_⟩
    · exact (isoCycle ⟨f.1, f.2.1⟩).2.1
    · exact (isoCycle ⟨f.1, f.2.1⟩).2.2
    · ext x
      rw [Cycle.mem_toFinset]
      change x ∈ toCycle f.1 f.2.1 ↔ x ∈ Finset.univ
      rw [mem_toCycle_iff_support]
      have hmem : x ∈ f.1.support ↔ x ∈ Finset.univ := by
        rw [f.2.2]
      simpa [mem_support] using hmem
  invFun s := by
    refine ⟨((isoCycle (α := α)).symm ⟨s.1, s.2.1, s.2.2.1⟩).1,
      ((isoCycle (α := α)).symm ⟨s.1, s.2.1, s.2.2.1⟩).2, ?_⟩
    change ((s.1 : Cycle α).formPerm s.2.1).support = Finset.univ
    rw [Cycle.support_formPerm s.1 s.2.1 s.2.2.1]
    exact s.2.2.2
  left_inv f := by
    apply Subtype.ext
    change ((isoCycle (α := α)).symm (isoCycle ⟨f.1, f.2.1⟩)).1 = f.1
    exact congrArg Subtype.val ((isoCycle (α := α)).left_inv ⟨f.1, f.2.1⟩)
  right_inv s := by
    apply Subtype.ext
    change (isoCycle ((isoCycle (α := α)).symm ⟨s.1, s.2.1, s.2.2.1⟩)).1 = s.1
    exact congrArg Subtype.val ((isoCycle (α := α)).right_inv ⟨s.1, s.2.1, s.2.2.1⟩)

/-- Full-support cyclic permutations form a finite type. -/
noncomputable instance instFintypeIsCycleSupportUniv :
    Fintype {f : Perm α // f.IsCycle ∧ f.support = Finset.univ} :=
  Fintype.ofEquiv {s : Cycle α // s.Nodup ∧ s.Nontrivial ∧ s.toFinset = Finset.univ}
    (isoCycleSupportUniv (α := α)).symm

/-- Counting full-support cyclic permutations is the same as counting full-support concrete cycles.
-/
theorem card_isCycle_support_univ_eq_card_nodupNontrivialCycle_support_univ :
    Fintype.card {f : Perm α // f.IsCycle ∧ f.support = Finset.univ} =
      Fintype.card {s : Cycle α // s.Nodup ∧ s.Nontrivial ∧ s.toFinset = Finset.univ} :=
  Fintype.card_congr (isoCycleSupportUniv (α := α))

end Equiv.Perm
