/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Locally finite order constructors for finite dependent products

This file records opt-in constructors for finite dependent product orders.  They are definitions,
not global instances, so downstream code can install them locally when incidence-algebra APIs need
`DecidableLE` or `LocallyFiniteOrder` on a Pi type.

## Tags

locally finite order, finite product, dependent product

Ported from ManyBody `ManyBody/ToMathlib/Order/LocallyFinite/Pi.lean`
at `1a9977c0` (module patch `99c9a1fe`).
Adapted to the Mathlib linter set: `Pi.locallyFiniteOrder` drops `[∀ i, LE (α i)]`, which
overlapped `[∀ i, Preorder (α i)]`.
-/

@[expose] public section


namespace Pi

variable {ι : Type*} {α : ι → Type*}

/-- Classical decidable order on a finite dependent product. -/
@[reducible]
noncomputable def decidableLE [Fintype ι] [∀ i, LE (α i)] :
    DecidableLE (∀ i, α i) := by
  exact Classical.decRel (· ≤ ·)

/-- A finite dependent product of finite preorders is locally finite. -/
@[reducible]
noncomputable def locallyFiniteOrder [Fintype ι] [∀ i, Preorder (α i)]
    [∀ i, Fintype (α i)] : LocallyFiniteOrder (∀ i, α i) := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-- Reindex a dependent product along an equivalence, as an order isomorphism. -/
noncomputable def orderIsoCongrLeft {ι κ : Type*} {β : κ → Type*} (e : ι ≃ κ)
    [∀ j, Preorder (β j)] : ((i : ι) → β (e i)) ≃o ((j : κ) → β j) :=
  (Equiv.piCongrLeft β e).toOrderIso
    (by
      intro x y hxy j
      rcases e.surjective j with ⟨i, rfl⟩
      rw [Equiv.piCongrLeft_apply_apply]
      rw [Equiv.piCongrLeft_apply_apply]
      exact hxy i)
    (by
      intro x y hxy i
      rw [Equiv.piCongrLeft_symm_apply]
      rw [Equiv.piCongrLeft_symm_apply]
      exact hxy (e i))

@[simp]
theorem orderIsoCongrLeft_apply_apply {ι κ : Type*} {β : κ → Type*} (e : ι ≃ κ)
    [∀ j, Preorder (β j)] (x : (i : ι) → β (e i)) (i : ι) :
    orderIsoCongrLeft (β := β) e x (e i) = x i :=
  Equiv.piCongrLeft_apply_apply β e x i

@[simp]
theorem orderIsoCongrLeft_symm_apply {ι κ : Type*} {β : κ → Type*} (e : ι ≃ κ)
    [∀ j, Preorder (β j)] (x : (j : κ) → β j) (i : ι) :
    (orderIsoCongrLeft (β := β) e).symm x i = x (e i) :=
  Equiv.piCongrLeft_symm_apply β e x i

/-- Split an `Option`-indexed dependent product as a binary product, as an order isomorphism. -/
noncomputable def optionOrderIsoProd {ι : Type*} {β : Option ι → Type*} [∀ i, Preorder (β i)] :
    ((i : Option ι) → β i) ≃o β none × ((i : ι) → β (some i)) :=
  (Equiv.piOptionEquivProd (β := β)).toOrderIso
    (by
      intro x y hxy
      rw [Prod.le_def]
      exact ⟨hxy none, fun i => hxy (some i)⟩)
    (by
      intro x y hxy i
      cases i with
      | none => exact hxy.1
      | some i => exact hxy.2 i)

@[simp]
theorem optionOrderIsoProd_apply_fst {ι : Type*} {β : Option ι → Type*}
    [∀ i, Preorder (β i)] (x : (i : Option ι) → β i) :
    (optionOrderIsoProd x).1 = x none :=
  rfl

@[simp]
theorem optionOrderIsoProd_apply_snd {ι : Type*} {β : Option ι → Type*}
    [∀ i, Preorder (β i)] (x : (i : Option ι) → β i) (i : ι) :
    (optionOrderIsoProd x).2 i = x (some i) :=
  rfl

end Pi
