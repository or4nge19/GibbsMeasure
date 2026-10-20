/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Finset intervals: splitting a finite bounded order at its endpoints

A finite sum over a finite bounded order splits into the bottom endpoint, the proper open interval
and the top endpoint (`Finset.sum_univ_eq_bot_add_sum_Ioo_add_top`).

## Tags

finite interval, bounded order, finset sum

Ported from ManyBody `ManyBody/ToMathlib/Order/Interval/Finset.lean` at `1a9977c0` (module patch
`99c9a1fe`): the two endpoint declarations only; the origin's interval hull `Finset.spanIcc` is not
ported.
Adapted to the Mathlib linter set: `[DecidableEq α]`, absent from the statement of
`sum_univ_eq_bot_add_sum_Ioo_add_top`, is dropped (`classical` in the proof).
-/

@[expose] public section


namespace Finset

variable {α M : Type*}

/-- Removing the bottom and top endpoints from a finite bounded order leaves the proper open
interval. -/
@[simp]
theorem univ_erase_bot_erase_top_eq_Ioo [Fintype α] [DecidableEq α] [PartialOrder α]
    [OrderBot α] [OrderTop α] [LocallyFiniteOrder α] :
    ((univ : Finset α).erase ⊥).erase ⊤ = Ioo (⊥ : α) ⊤ := by
  ext x
  simp [mem_Ioo, lt_iff_le_not_ge, and_comm]

/-- Split a sum over a finite bounded order into bottom, proper-open-interval, and top terms. -/
theorem sum_univ_eq_bot_add_sum_Ioo_add_top [Fintype α] [PartialOrder α]
    [OrderBot α] [OrderTop α] [LocallyFiniteOrder α] [AddCommMonoid M] (f : α → M)
    (h : (⊥ : α) ≠ ⊤) :
    (∑ x, f x) = f ⊥ + (∑ x ∈ Ioo (⊥ : α) ⊤, f x) + f ⊤ := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⊥ : α))]
  have htop_mem : (⊤ : α) ∈ ((Finset.univ : Finset α).erase (⊥ : α)) := by
    simp [h.symm]
  rw [← Finset.sum_erase_add _ _ htop_mem]
  rw [univ_erase_bot_erase_top_eq_Ioo]
  ac_rfl

end Finset
