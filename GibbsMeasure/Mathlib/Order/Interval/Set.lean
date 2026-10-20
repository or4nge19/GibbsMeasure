/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Hom.Basic

/-!
# Order structure on nonempty set intervals

This file records opt-in order constructors for set intervals whose endpoints are ordered.  They
are intentionally definitions, not global instances, because the `BoundedOrder` on `Set.Icc a b`
depends on a proof of `a ≤ b`.

## Tags

closed interval, bounded order, subtype order

Ported from ManyBody `ManyBody/ToMathlib/Order/Interval/Set.lean`
at `1a9977c0` (module patch `99c9a1fe`).
-/

@[expose] public section


namespace Set
namespace Icc

variable {α : Type*}

/-- A nonempty closed interval `Set.Icc a b` is a bounded order with endpoints `a` and `b`.

This is an opt-in constructor rather than an instance, since it depends on the proof `a ≤ b`.
-/
@[reducible]
def boundedOrder [Preorder α] {a b : α} (h : a ≤ b) : BoundedOrder (Set.Icc a b) where
  top := ⟨b, h, le_rfl⟩
  le_top x := x.2.2
  bot := ⟨a, le_rfl, h⟩
  bot_le x := x.2.1

end Icc
end Set

namespace OrderIso

variable {α β : Type*} [Preorder α] [Preorder β]

/-- The equivalence induced by an order isomorphism between corresponding closed intervals. -/
def setIccEquiv (e : α ≃o β) (a b : α) : Set.Icc a b ≃ Set.Icc (e a) (e b) where
  toFun x := ⟨e x.1, e.monotone x.2.1, e.monotone x.2.2⟩
  invFun y := ⟨e.symm y.1,
    (e.le_iff_le).mp (by simpa using y.2.1),
    (e.le_iff_le).mp (by simpa using y.2.2)⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

/-- An order isomorphism restricts to an order isomorphism between corresponding closed
intervals. -/
def setIcc (e : α ≃o β) (a b : α) : Set.Icc a b ≃o Set.Icc (e a) (e b) :=
  (setIccEquiv e a b).toOrderIso
    (by
      intro x y hxy
      change e x.1 ≤ e y.1
      exact e.monotone hxy)
    (by
      intro x y hxy
      change e.symm x.1 ≤ e.symm y.1
      exact e.symm.monotone hxy)

@[simp]
theorem coe_setIcc_apply (e : α ≃o β) (a b : α) (x : Set.Icc a b) :
    ((setIcc e a b x : Set.Icc (e a) (e b)) : β) = e x.1 :=
  rfl

@[simp]
theorem coe_setIcc_symm_apply (e : α ≃o β) (a b : α) (y : Set.Icc (e a) (e b)) :
    (((setIcc e a b).symm y : Set.Icc a b) : α) = e.symm y.1 :=
  rfl

section OrderBot

variable [OrderBot α]

/-- The closed interval from bottom to `a` is order-isomorphic to the lower interval below `a`.

The map forgets the redundant proof `⊥ ≤ x`. -/
def setIccBotIic (a : α) : Set.Icc (⊥ : α) a ≃o Set.Iic a :=
  ({ toFun := fun x => ⟨x.1, x.2.2⟩
     invFun := fun y => ⟨y.1, bot_le, y.2⟩
     left_inv := by
       intro x
       ext
       rfl
     right_inv := by
       intro y
       ext
       rfl } : Set.Icc (⊥ : α) a ≃ Set.Iic a).toOrderIso
    (by
      intro x y hxy
      exact hxy)
    (by
      intro x y hxy
      exact hxy)

@[simp]
theorem coe_setIccBotIic_apply (a : α) (x : Set.Icc (⊥ : α) a) :
    ((setIccBotIic a x : Set.Iic a) : α) = x.1 :=
  rfl

@[simp]
theorem coe_setIccBotIic_symm_apply (a : α) (x : Set.Iic a) :
    (((setIccBotIic a).symm x : Set.Icc (⊥ : α) a) : α) = x.1 :=
  rfl

end OrderBot

end OrderIso
