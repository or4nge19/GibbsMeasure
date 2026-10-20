/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Setoid.Partition
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Interval.Finset.Defs
public import GibbsMeasure.Mathlib.Data.Setoid.Basic

/-!
# Finiteness of equivalence relations on a finite type

This file records the finite-type bridge for the partition lattice represented by `Setoid α`.
For finite `α`, an equivalence relation is determined by its underlying binary relation
`α → α → Prop`, so `Setoid α` is finite.  The locally finite order constructor is the
incidence-algebra substrate needed for partition-lattice Möbius calculations.

## Tags

setoid, partition lattice, finite type, incidence algebra

Ported from ManyBody `ManyBody/ToMathlib/Data/Setoid/Finite.lean`
at `1a9977c0` (module patch `99c9a1fe`).
Adapted to the Mathlib linter set: proof-local instances by `let`/`have`; the
`Fintype (Quotient _)` arguments absent from the statements of the class-count lemmas are dropped
(`Fintype.ofEquiv` along `Setoid.quotientEquivClasses` in the proofs).
-/

@[expose] public section


namespace Setoid

variable {α : Type*}

/-- The type of equivalence relations on a finite type is finite. -/
noncomputable instance instFintype [Fintype α] [DecidableEq α] : Fintype (Setoid α) :=
  Fintype.ofInjective (fun r : Setoid α => (r : α → α → Prop)) <| by
    intro r s h
    exact Setoid.eq_iff_rel_eq.mpr h

/-- Classical decidable equality for equivalence relations on a finite type.

This is opt-in rather than a global instance; install it locally with
`letI := Setoid.decidableEq` when an API, such as incidence algebras, requires `DecidableEq`. -/
@[reducible]
noncomputable def decidableEq [Fintype α] [DecidableEq α] : DecidableEq (Setoid α) := by
  classical
  infer_instance

/-- Classical decidable order for equivalence relations on a finite type.

This is opt-in rather than a global instance; install it locally with
`letI := Setoid.decidableLE` when a locally finite order API requires decidable order. -/
@[reducible]
noncomputable def decidableLE [Fintype α] [DecidableEq α] : DecidableLE (Setoid α) := by
  classical
  infer_instance

/-- The equivalence-relation lattice on a finite type is locally finite.

This is intentionally a definition rather than a global instance: `Fintype.toLocallyFiniteOrder`
also needs classical decidability of the order relations, and downstream incidence-algebra proofs
can install it locally with `letI := Setoid.locallyFiniteOrder`. -/
@[reducible]
noncomputable def locallyFiniteOrder [Fintype α] [DecidableEq α] :
    LocallyFiniteOrder (Setoid α) := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-- The quotient of a finite type by an equivalence relation is finite.

This is opt-in because Mathlib's quotient `Fintype` instance requires decidability of the relation;
install it locally with `letI := Setoid.quotientFintype r` in classical finite arguments. -/
@[reducible]
noncomputable def quotientFintype [Fintype α] (r : Setoid α) : Fintype (Quotient r) := by
  classical
  infer_instance

/-- Classical decidable equality on a quotient by an equivalence relation. -/
@[reducible]
noncomputable def quotientDecidableEq (r : Setoid α) : DecidableEq (Quotient r) := by
  classical
  infer_instance

/-- The set of equivalence classes is finite when the quotient is finite. -/
@[reducible]
noncomputable def classesFintype (r : Setoid α) [Fintype (Quotient r)] :
    Fintype r.classes :=
  Fintype.ofEquiv (Quotient r) (Setoid.quotientEquivClasses r)

/-- The number of equivalence classes is the cardinality of the quotient. -/
theorem card_classes_eq_card_quotient (r : Setoid α)
    [Fintype (Quotient r)] [Fintype r.classes] :
    Fintype.card r.classes = Fintype.card (Quotient r) :=
  Fintype.card_congr (Setoid.quotientEquivClasses r).symm

/-- On a nonempty type, a quotient has one class exactly when the relation is indiscrete. -/
theorem card_quotient_eq_one_iff [Nonempty α] (r : Setoid α) [Fintype (Quotient r)] :
    Fintype.card (Quotient r) = 1 ↔ r = ⊤ := by
  constructor
  · intro h
    rw [← Quotient.subsingleton_iff]
    rw [Fintype.card_eq_one_iff] at h
    rcases h with ⟨x, hx⟩
    exact ⟨fun y z => by rw [hx y, hx z]⟩
  · intro h
    have : Subsingleton (Quotient r) := by
      rw [Quotient.subsingleton_iff]
      exact h
    exact Fintype.card_eq_one_of_forall_eq
      (i := Quotient.mk r (Classical.choice (inferInstance : Nonempty α)))
      (fun y => Subsingleton.elim y _)

/-- On a nonempty type, an equivalence relation has one class exactly when it is indiscrete. -/
theorem card_classes_eq_one_iff [Nonempty α] (r : Setoid α) [Fintype r.classes] :
    Fintype.card r.classes = 1 ↔ r = ⊤ := by
  let _ : Fintype (Quotient r) := Fintype.ofEquiv _ (Setoid.quotientEquivClasses r).symm
  rw [card_classes_eq_card_quotient, card_quotient_eq_one_iff]

/-- On a nonempty type, a quotient has more than one class exactly when the relation is not
indiscrete. -/
theorem one_lt_card_quotient_iff [Nonempty α] (r : Setoid α) [Fintype (Quotient r)] :
    1 < Fintype.card (Quotient r) ↔ r ≠ ⊤ := by
  have : Nonempty (Quotient r) :=
    ⟨Quotient.mk r (Classical.choice (inferInstance : Nonempty α))⟩
  rw [Nat.one_lt_iff_ne_zero_and_ne_one]
  constructor
  · rintro ⟨_, hne⟩ htop
    exact hne ((card_quotient_eq_one_iff r).mpr htop)
  · intro htop
    constructor
    · exact Fintype.card_ne_zero
    · intro hone
      exact htop ((card_quotient_eq_one_iff r).mp hone)

/-- On a nonempty type, an equivalence relation has more than one class exactly when it is not
indiscrete. -/
theorem one_lt_card_classes_iff [Nonempty α] (r : Setoid α) [Fintype r.classes] :
    1 < Fintype.card r.classes ↔ r ≠ ⊤ := by
  let _ : Fintype (Quotient r) := Fintype.ofEquiv _ (Setoid.quotientEquivClasses r).symm
  rw [card_classes_eq_card_quotient, one_lt_card_quotient_iff]

/-- Every equivalence class is nonempty, in cardinal form. -/
theorem card_class_pos {r : Setoid α} (c : r.classes) [Fintype (c : Set α)] :
    0 < Fintype.card (c : Set α) := by
  rcases c with ⟨c, z, rfl⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨z, r.refl' z⟩⟩

/-- If an equivalence relation is not indiscrete, each class is strictly smaller than the ambient
finite type. -/
theorem card_class_lt_card_of_ne_top [Fintype α] {r : Setoid α} (hr : r ≠ ⊤)
    (c : r.classes) [Fintype (c : Set α)] :
    Fintype.card (c : Set α) < Fintype.card α := by
  rcases c with ⟨c, z, rfl⟩
  have hnot : ∃ x, ¬ x ∈ ({x | r x z} : Set α) := by
    by_contra h
    rw [not_exists] at h
    apply hr
    ext x y
    constructor
    · intro _
      trivial
    · intro _
      exact r.trans' (by simpa using h x) (r.symm' (by simpa using h y))
  rcases hnot with ⟨x, hx⟩
  refine Fintype.card_lt_of_injective_of_notMem
    (f := ((↑) : ({x | r x z} : Set α) → α)) Subtype.coe_injective (b := x) ?_
  intro hxrange
  rcases hxrange with ⟨y, rfl⟩
  exact hx y.2

/-- Nonempty/proper cardinal range for classes of a non-indiscrete equivalence relation. -/
theorem card_class_range_of_ne_top [Fintype α] {r : Setoid α} (hr : r ≠ ⊤)
    (c : r.classes) [Fintype (c : Set α)] :
    0 < Fintype.card (c : Set α) ∧ Fintype.card (c : Set α) < Fintype.card α :=
  ⟨card_class_pos c, card_class_lt_card_of_ne_top hr c⟩

/-- The quotient map induced by a refinement of equivalence relations is surjective. -/
theorem map_of_le_surjective {s t : Setoid α} (h : s ≤ t) :
    Function.Surjective (Setoid.map_of_le h) := by
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact ⟨Quotient.mk s a, rfl⟩

/-- If `t` is not below `s`, then the quotient map induced by `s ≤ t` is not injective. -/
theorem not_injective_map_of_le_of_not_le {s t : Setoid α} (h : s ≤ t) (hnts : ¬ t ≤ s) :
    ¬ Function.Injective (Setoid.map_of_le h) := by
  intro hinj
  apply hnts
  intro x y hxy
  have himage :
      Setoid.map_of_le h (Quotient.mk s x) = Setoid.map_of_le h (Quotient.mk s y) := by
    change Quotient.mk t x = Quotient.mk t y
    exact Quotient.sound hxy
  have hsource : Quotient.mk s x = Quotient.mk s y := hinj himage
  exact (Quotient.eq).mp hsource

/-- Refining an equivalence relation weakly increases the number of quotient classes. -/
theorem card_quotient_le_of_le {s t : Setoid α}
    [Fintype (Quotient s)] [Fintype (Quotient t)] (h : s ≤ t) :
    Fintype.card (Quotient t) ≤ Fintype.card (Quotient s) :=
  Fintype.card_le_of_surjective (Setoid.map_of_le h) (map_of_le_surjective h)

/-- Strictly coarsening an equivalence relation strictly decreases the number of quotient
classes. -/
theorem card_quotient_lt_of_lt {s t : Setoid α}
    [Fintype (Quotient s)] [Fintype (Quotient t)] (hst : s < t) :
    Fintype.card (Quotient t) < Fintype.card (Quotient s) :=
  Fintype.card_lt_of_surjective_not_injective (Setoid.map_of_le hst.le)
    (map_of_le_surjective hst.le) (not_injective_map_of_le_of_not_le hst.le hst.not_ge)

/-- Refining an equivalence relation weakly increases the number of equivalence classes. -/
theorem card_classes_le_of_le {s t : Setoid α} [Fintype s.classes] [Fintype t.classes]
    (h : s ≤ t) :
    Fintype.card t.classes ≤ Fintype.card s.classes := by
  let _ : Fintype (Quotient s) := Fintype.ofEquiv _ (Setoid.quotientEquivClasses s).symm
  let _ : Fintype (Quotient t) := Fintype.ofEquiv _ (Setoid.quotientEquivClasses t).symm
  rw [card_classes_eq_card_quotient, card_classes_eq_card_quotient]
  exact card_quotient_le_of_le h

/-- Strictly coarsening an equivalence relation strictly decreases the number of equivalence
classes. -/
theorem card_classes_lt_of_lt {s t : Setoid α} [Fintype s.classes] [Fintype t.classes]
    (hst : s < t) :
    Fintype.card t.classes < Fintype.card s.classes := by
  let _ : Fintype (Quotient s) := Fintype.ofEquiv _ (Setoid.quotientEquivClasses s).symm
  let _ : Fintype (Quotient t) := Fintype.ofEquiv _ (Setoid.quotientEquivClasses t).symm
  rw [card_classes_eq_card_quotient, card_classes_eq_card_quotient]
  exact card_quotient_lt_of_lt hst

/-- Any proper refinement in the upper interval above `r` has strictly smaller quotient cardinal
than `r`. -/
theorem card_quotient_lt_of_mem_upperInterval_Ioo {r : Setoid α} {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}]
    [Fintype (Quotient r)] [Fintype (Quotient s.1)]
    (hs : s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩) :
    Fintype.card (Quotient s.1) < Fintype.card (Quotient r) := by
  have hrs : r < s.1 := (Finset.mem_Ioo.mp hs).1
  exact card_quotient_lt_of_lt hrs

/-- Any proper refinement in the upper interval above `r` has nontrivial quotient cardinal. -/
theorem one_lt_card_quotient_of_mem_upperInterval_Ioo {r : Setoid α}
    {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] [Fintype (Quotient s.1)]
    (hs : s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩) :
    1 < Fintype.card (Quotient s.1) := by
  have hstop : s.1 < ⊤ := (Finset.mem_Ioo.mp hs).2
  have : Nonempty α := nonempty_of_ne_top hstop.ne
  exact (one_lt_card_quotient_iff s.1).mpr hstop.ne

/-- Quotient-cardinality range for proper refinements in the upper interval above `r`. -/
theorem card_quotient_mem_upperInterval_Ioo_range {r : Setoid α}
    {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}]
    [Fintype (Quotient r)] [Fintype (Quotient s.1)]
    (hs : s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩) :
    1 < Fintype.card (Quotient s.1) ∧
      Fintype.card (Quotient s.1) < Fintype.card (Quotient r) :=
  ⟨one_lt_card_quotient_of_mem_upperInterval_Ioo hs,
    card_quotient_lt_of_mem_upperInterval_Ioo hs⟩

/-- Class-count version of `Setoid.card_quotient_lt_of_mem_upperInterval_Ioo`. -/
theorem card_classes_lt_of_mem_upperInterval_Ioo {r : Setoid α} {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] [Fintype r.classes] [Fintype s.1.classes]
    (hs : s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩) :
    Fintype.card s.1.classes < Fintype.card r.classes := by
  have hrs : r < s.1 := (Finset.mem_Ioo.mp hs).1
  exact card_classes_lt_of_lt hrs

/-- Class-count version of `Setoid.one_lt_card_quotient_of_mem_upperInterval_Ioo`. -/
theorem one_lt_card_classes_of_mem_upperInterval_Ioo {r : Setoid α}
    {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] [Fintype s.1.classes]
    (hs : s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩) :
    1 < Fintype.card s.1.classes := by
  have hstop : s.1 < ⊤ := (Finset.mem_Ioo.mp hs).2
  have : Nonempty α := nonempty_of_ne_top hstop.ne
  exact (one_lt_card_classes_iff s.1).mpr hstop.ne

/-- Class-count range for proper refinements in the upper interval above `r`. -/
theorem card_classes_mem_upperInterval_Ioo_range {r : Setoid α}
    {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] [Fintype r.classes] [Fintype s.1.classes]
    (hs : s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩) :
    1 < Fintype.card s.1.classes ∧ Fintype.card s.1.classes < Fintype.card r.classes :=
  ⟨one_lt_card_classes_of_mem_upperInterval_Ioo hs,
    card_classes_lt_of_mem_upperInterval_Ioo hs⟩

/-- Membership in the closed upper interval of equivalence relations above `r`, expressed in the
ambient `Setoid α` order. -/
theorem mem_upperInterval_Icc_iff {r : Setoid α} {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] :
    s ∈ Finset.Icc (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩ ↔
      r ≤ s.1 ∧ s.1 ≤ ⊤ := by
  rw [Finset.mem_Icc]
  rfl

/-- Membership in the left-closed right-open upper interval of equivalence relations above `r`,
expressed in the ambient `Setoid α` order. -/
theorem mem_upperInterval_Ico_iff {r : Setoid α} {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] :
    s ∈ Finset.Ico (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩ ↔
      r ≤ s.1 ∧ s.1 < ⊤ := by
  rw [Finset.mem_Ico]
  rfl

/-- Membership in the left-open right-closed upper interval of equivalence relations above `r`,
expressed in the ambient `Setoid α` order. -/
theorem mem_upperInterval_Ioc_iff {r : Setoid α} {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] :
    s ∈ Finset.Ioc (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩ ↔
      r < s.1 ∧ s.1 ≤ ⊤ := by
  rw [Finset.mem_Ioc]
  rfl

/-- Membership in the proper upper interval of equivalence relations above `r`, expressed in the
ambient `Setoid α` order. -/
theorem mem_upperInterval_Ioo_iff {r : Setoid α} {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] :
    s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩ ↔
      r < s.1 ∧ s.1 < ⊤ := by
  rw [Finset.mem_Ioo]
  rfl

/-- Membership in the closed lower interval of equivalence relations below `r`, expressed in the
ambient `Setoid α` order. -/
theorem mem_lowerInterval_Icc_iff {r : Setoid α} {s : {t : Setoid α // t ≤ r}}
    [LocallyFiniteOrder {t : Setoid α // t ≤ r}] :
    s ∈ Finset.Icc (⟨⊥, bot_le⟩ : {t : Setoid α // t ≤ r}) ⟨r, le_rfl⟩ ↔
      ⊥ ≤ s.1 ∧ s.1 ≤ r := by
  rw [Finset.mem_Icc]
  rfl

/-- Membership in the left-closed right-open lower interval of equivalence relations below `r`,
expressed in the ambient `Setoid α` order. -/
theorem mem_lowerInterval_Ico_iff {r : Setoid α} {s : {t : Setoid α // t ≤ r}}
    [LocallyFiniteOrder {t : Setoid α // t ≤ r}] :
    s ∈ Finset.Ico (⟨⊥, bot_le⟩ : {t : Setoid α // t ≤ r}) ⟨r, le_rfl⟩ ↔
      ⊥ ≤ s.1 ∧ s.1 < r := by
  rw [Finset.mem_Ico]
  rfl

/-- Membership in the left-open right-closed lower interval of equivalence relations below `r`,
expressed in the ambient `Setoid α` order. -/
theorem mem_lowerInterval_Ioc_iff {r : Setoid α} {s : {t : Setoid α // t ≤ r}}
    [LocallyFiniteOrder {t : Setoid α // t ≤ r}] :
    s ∈ Finset.Ioc (⟨⊥, bot_le⟩ : {t : Setoid α // t ≤ r}) ⟨r, le_rfl⟩ ↔
      ⊥ < s.1 ∧ s.1 ≤ r := by
  rw [Finset.mem_Ioc]
  rfl

/-- Membership in the proper lower interval of equivalence relations below `r`, expressed in the
ambient `Setoid α` order. -/
theorem mem_lowerInterval_Ioo_iff {r : Setoid α} {s : {t : Setoid α // t ≤ r}}
    [LocallyFiniteOrder {t : Setoid α // t ≤ r}] :
    s ∈ Finset.Ioo (⟨⊥, bot_le⟩ : {t : Setoid α // t ≤ r}) ⟨r, le_rfl⟩ ↔
      ⊥ < s.1 ∧ s.1 < r := by
  rw [Finset.mem_Ioo]
  rfl

/-- The upper interval of equivalence relations above a fixed relation is bounded, with bottom the
base relation and top the indiscrete relation. -/
@[reducible]
def upperIntervalBoundedOrder (r : Setoid α) : BoundedOrder {s : Setoid α // r ≤ s} := by
  change BoundedOrder (Set.Ici r)
  infer_instance

/-- The upper interval of equivalence relations above a fixed relation is finite when the base type
is finite. -/
@[reducible]
noncomputable def upperIntervalFintype [Fintype α] [DecidableEq α] (r : Setoid α) :
    Fintype {s : Setoid α // r ≤ s} := by
  classical
  infer_instance

/-- Classical decidable equality on an upper interval of equivalence relations. -/
@[reducible]
noncomputable def upperIntervalDecidableEq [Fintype α] [DecidableEq α] (r : Setoid α) :
    DecidableEq {s : Setoid α // r ≤ s} := by
  classical
  infer_instance

/-- Classical decidable order on an upper interval of equivalence relations. -/
@[reducible]
noncomputable def upperIntervalDecidableLE [Fintype α] [DecidableEq α] (r : Setoid α) :
    DecidableLE {s : Setoid α // r ≤ s} := by
  classical
  infer_instance

/-- The upper interval of equivalence relations above a fixed relation is locally finite when the
base type is finite. -/
@[reducible]
noncomputable def upperIntervalLocallyFiniteOrder [Fintype α] [DecidableEq α]
    (r : Setoid α) : LocallyFiniteOrder {s : Setoid α // r ≤ s} := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-- The lower interval of equivalence relations below a fixed relation is bounded, with bottom the
equality relation and top the base relation. -/
@[reducible]
def lowerIntervalBoundedOrder (r : Setoid α) : BoundedOrder {s : Setoid α // s ≤ r} := by
  change BoundedOrder (Set.Iic r)
  infer_instance

/-- The lower interval of equivalence relations below a fixed relation is finite when the base type
is finite. -/
@[reducible]
noncomputable def lowerIntervalFintype [Fintype α] [DecidableEq α] (r : Setoid α) :
    Fintype {s : Setoid α // s ≤ r} := by
  classical
  infer_instance

/-- Classical decidable equality on a lower interval of equivalence relations. -/
@[reducible]
noncomputable def lowerIntervalDecidableEq [Fintype α] [DecidableEq α] (r : Setoid α) :
    DecidableEq {s : Setoid α // s ≤ r} := by
  classical
  infer_instance

/-- Classical decidable order on a lower interval of equivalence relations. -/
@[reducible]
noncomputable def lowerIntervalDecidableLE [Fintype α] [DecidableEq α] (r : Setoid α) :
    DecidableLE {s : Setoid α // s ≤ r} := by
  classical
  infer_instance

/-- The lower interval of equivalence relations below a fixed relation is locally finite when the
base type is finite. -/
@[reducible]
noncomputable def lowerIntervalLocallyFiniteOrder [Fintype α] [DecidableEq α]
    (r : Setoid α) : LocallyFiniteOrder {s : Setoid α // s ≤ r} := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-- Under `Setoid.correspondence`, the base relation `r` corresponds to equality on the quotient. -/
theorem correspondence_self (r : Setoid α) :
    r.correspondence ⟨r, le_rfl⟩ = (⊥ : Setoid (Quotient r)) := by
  ext x y
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
  change r x y ↔ (⟦x⟧ : Quotient r) = ⟦y⟧
  rw [Quotient.eq]

/-- Under `Setoid.correspondence`, the indiscrete relation corresponds to the indiscrete relation on
the quotient. -/
theorem correspondence_top (r : Setoid α) :
    r.correspondence ⟨⊤, le_top⟩ = (⊤ : Setoid (Quotient r)) := by
  rw [Setoid.eq_top_iff]
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
  change (⊤ : Setoid α) x y
  trivial

/-- `Setoid.correspondence` reflects the bottom endpoint: a refinement above `r` maps to bottom on
the quotient exactly when it is `r`. -/
theorem correspondence_eq_bot_iff {r s : Setoid α} (hrs : r ≤ s) :
    r.correspondence ⟨s, hrs⟩ = (⊥ : Setoid (Quotient r)) ↔ s = r := by
  constructor
  · intro h
    have hself := Setoid.correspondence_self r
    have hEq : r.correspondence ⟨s, hrs⟩ = r.correspondence ⟨r, le_rfl⟩ := by
      simpa [hself] using h
    have hSubtype : (⟨s, hrs⟩ : {t : Setoid α // r ≤ t}) = ⟨r, le_rfl⟩ :=
      r.correspondence.injective hEq
    exact congrArg Subtype.val hSubtype
  · intro hs
    subst s
    exact Setoid.correspondence_self r

/-- `Setoid.correspondence` reflects the top endpoint: a refinement above `r` maps to top on the
quotient exactly when it is the indiscrete relation. -/
theorem correspondence_eq_top_iff {r s : Setoid α} (hrs : r ≤ s) :
    r.correspondence ⟨s, hrs⟩ = (⊤ : Setoid (Quotient r)) ↔ s = ⊤ := by
  constructor
  · intro h
    have htop := Setoid.correspondence_top r
    have hEq : r.correspondence ⟨s, hrs⟩ = r.correspondence ⟨⊤, le_top⟩ := by
      simpa [htop] using h
    have hSubtype : (⟨s, hrs⟩ : {t : Setoid α // r ≤ t}) = ⟨⊤, le_top⟩ :=
      r.correspondence.injective hEq
    exact congrArg Subtype.val hSubtype
  · intro hs
    subst s
    exact Setoid.correspondence_top r

/-- Non-bottom form of `Setoid.correspondence_eq_bot_iff`. -/
theorem correspondence_ne_bot_iff {r s : Setoid α} (hrs : r ≤ s) :
    r.correspondence ⟨s, hrs⟩ ≠ (⊥ : Setoid (Quotient r)) ↔ s ≠ r :=
  (correspondence_eq_bot_iff hrs).not

/-- Non-top form of `Setoid.correspondence_eq_top_iff`. -/
theorem correspondence_ne_top_iff {r s : Setoid α} (hrs : r ≤ s) :
    r.correspondence ⟨s, hrs⟩ ≠ (⊤ : Setoid (Quotient r)) ↔ s ≠ ⊤ :=
  (correspondence_eq_top_iff hrs).not

/-- A refinement above `r` maps strictly above bottom under `Setoid.correspondence` exactly when it
is strictly finer than `r` in the interval direction. -/
theorem bot_lt_correspondence_iff {r s : Setoid α} (hrs : r ≤ s) :
    (⊥ : Setoid (Quotient r)) < r.correspondence ⟨s, hrs⟩ ↔ r < s := by
  rw [bot_lt_iff_ne_bot, lt_iff_le_not_ge]
  constructor
  · intro h
    exact ⟨hrs, fun hsr =>
      h ((correspondence_eq_bot_iff hrs).mpr (le_antisymm hsr hrs))⟩
  · rintro ⟨_, hnot⟩ hbot
    exact hnot (by rw [(correspondence_eq_bot_iff hrs).mp hbot])

/-- A refinement above `r` maps strictly below top under `Setoid.correspondence` exactly when it is
strictly below the indiscrete relation. -/
theorem correspondence_lt_top_iff {r s : Setoid α} (hrs : r ≤ s) :
    r.correspondence ⟨s, hrs⟩ < (⊤ : Setoid (Quotient r)) ↔ s < ⊤ := by
  rw [lt_top_iff_ne_top, lt_iff_le_not_ge]
  constructor
  · intro h
    exact ⟨le_top, fun htop =>
      h ((correspondence_eq_top_iff hrs).mpr (top_unique htop))⟩
  · rintro ⟨_, hnot⟩ htop
    exact hnot (by rw [(correspondence_eq_top_iff hrs).mp htop])

/-- Proper nontrivial refinements above `r` are exactly the relations whose correspondence image is
strictly between bottom and top on the quotient. -/
theorem bot_lt_correspondence_and_correspondence_lt_top_iff {r s : Setoid α} (hrs : r ≤ s) :
    (⊥ : Setoid (Quotient r)) < r.correspondence ⟨s, hrs⟩ ∧
        r.correspondence ⟨s, hrs⟩ < (⊤ : Setoid (Quotient r)) ↔
      r < s ∧ s < ⊤ := by
  rw [bot_lt_correspondence_iff hrs, correspondence_lt_top_iff hrs]

/-- Blocks of a proper quotient-side summand are nonempty and strictly smaller than the ambient
quotient.  This is the induction-measure fact used by the product-summand recurrence. -/
theorem card_quotient_correspondence_class_range_of_mem_upperInterval_Ioo {r : Setoid α}
    {s : {t : Setoid α // r ≤ t}}
    [LocallyFiniteOrder {t : Setoid α // r ≤ t}] [Fintype (Quotient r)]
    (hs : s ∈ Finset.Ioo (⟨r, le_rfl⟩ : {t : Setoid α // r ≤ t}) ⟨⊤, le_top⟩)
    (c : (r.correspondence s).classes) [Fintype (c : Set (Quotient r))] :
    0 < Fintype.card (c : Set (Quotient r)) ∧
      Fintype.card (c : Set (Quotient r)) < Fintype.card (Quotient r) := by
  have hstop : s.1 < ⊤ := (mem_upperInterval_Ioo_iff.mp hs).2
  have hq_ne_top : r.correspondence s ≠ (⊤ : Setoid (Quotient r)) :=
    ((correspondence_lt_top_iff s.2).mpr hstop).ne
  exact card_class_range_of_ne_top (α := Quotient r) hq_ne_top c

end Setoid
