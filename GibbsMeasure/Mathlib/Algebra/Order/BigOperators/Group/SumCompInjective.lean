/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# A sum through a map with labelled fibres

* `Fintype.sum_comp_le_card_nsmul_sum`
-/

@[expose] public section

namespace Fintype

variable {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
  [PartialOrder M] [IsOrderedAddMonoid M]

/-- If `a ↦ (g a, j a)` is injective and `F ≥ 0`, `∑ₐ F (g a) ≤ card γ • ∑_b F b`. -/
theorem sum_comp_le_card_nsmul_sum (g : α → β) (j : α → γ)
    (hinj : Function.Injective fun a ↦ (g a, j a)) {F : β → M} (hF : ∀ b, 0 ≤ F b) :
    ∑ a, F (g a) ≤ Fintype.card γ • ∑ b, F b := by
  classical
  calc ∑ a, F (g a) ≤ ∑ q : β × γ, F q.1 :=
        Finset.sum_le_sum_of_injOn (fun a ↦ (g a, j a)) hinj.injOn (Finset.subset_univ _)
          (fun a _ ↦ le_rfl) (fun q _ _ ↦ hF q.1)
    _ = Fintype.card γ • ∑ b, F b := by
        rw [Fintype.sum_prod_type, Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by simp only [Finset.sum_const, Finset.card_univ]

end Fintype

/-- info:
'Fintype.sum_comp_le_card_nsmul_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fintype.sum_comp_le_card_nsmul_sum
