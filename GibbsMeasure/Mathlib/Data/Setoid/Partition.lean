/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Setoid.Partition
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Hom.Basic

/-!
# Finite partitions of a finset as equivalence relations

A finite partition `P` of a finset `s` is the same thing as an equivalence relation on `s`: two
points are related when they lie in the same part (`Finpartition.toSetoid`), and conversely the
classes of an equivalence relation on `s` partition `s` (`Finpartition.ofSetoidOn`). Refinement
of partitions is the order of equivalence relations, so `Finpartition.orderIsoSetoid s` is an order
isomorphism `Finpartition s ≃o Setoid s`; the classes of `P.toSetoid` are the parts of `P`
(`Finpartition.nat_card_quotient_toSetoid`).

This is the bridge between Mathlib's two carriers of finite set partitions: `Finpartition s`,
whose parts are finsets of the ambient type, and the lattice `Setoid s` of equivalence relations,
which carries `Setoid.correspondence`.

## Main declarations

* `Finpartition.toSetoid`: the equivalence relation "same part".
* `Finpartition.ofSetoidOn`: the partition into classes.
* `Finpartition.orderIsoSetoid`: `Finpartition s ≃o Setoid s`.
* `Finpartition.nat_card_quotient_toSetoid`: `Nat.card (Quotient P.toSetoid) = #P.parts`.
-/

@[expose] public section

open Finset

namespace Finpartition

variable {α : Type*} {s : Finset α}

/-- The class of `x` under `r`, as a finset of the ambient type. -/
noncomputable def setoidClass (r : Setoid s) (x : s) : Finset α := by
  classical
  exact ((univ : Finset s).filter fun y ↦ r x y).map (Function.Embedding.subtype _)

theorem mem_setoidClass {r : Setoid s} {x : s} {a : α} :
    a ∈ setoidClass r x ↔ ∃ ha : a ∈ s, r x ⟨a, ha⟩ := by
  classical
  simp only [setoidClass, mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨ha, h⟩
    exact ⟨⟨a, ha⟩, h, rfl⟩

theorem setoidClass_subset (r : Setoid s) (x : s) : setoidClass r x ⊆ s := fun _ ha ↦
  (mem_setoidClass.1 ha).1

theorem self_mem_setoidClass (r : Setoid s) (x : s) : (x : α) ∈ setoidClass r x :=
  mem_setoidClass.2 ⟨x.2, r.refl x⟩

theorem setoidClass_eq_iff {r : Setoid s} {x y : s} :
    setoidClass r x = setoidClass r y ↔ r x y := by
  constructor
  · intro h
    have := self_mem_setoidClass r y
    rw [← h, mem_setoidClass] at this
    exact this.2
  · intro h
    ext a
    simp only [mem_setoidClass]
    exact exists_congr fun _ ↦ ⟨fun hx ↦ r.trans (r.symm h) hx, fun hy ↦ r.trans h hy⟩

variable [DecidableEq α]

/-- The equivalence relation on `s` of lying in the same part of `P`. -/
def toSetoid (P : Finpartition s) : Setoid s :=
  Setoid.ker fun x : s ↦ P.part x

theorem toSetoid_iff {P : Finpartition s} {x y : s} : P.toSetoid x y ↔ P.part x = P.part y :=
  Iff.rfl

/-- The partition of `s` into the classes of an equivalence relation on `s`. -/
noncomputable def ofSetoidOn (r : Setoid s) : Finpartition s := by
  classical
  exact ofExistsUnique ((univ : Finset s).image (setoidClass r))
    (fun p hp ↦ by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hp
      exact setoidClass_subset r x)
    (fun a ha ↦ ⟨setoidClass r ⟨a, ha⟩,
      ⟨mem_image_of_mem _ (mem_univ _), self_mem_setoidClass r ⟨a, ha⟩⟩, by
        rintro t ⟨ht, hat⟩
        obtain ⟨x, -, rfl⟩ := mem_image.1 ht
        exact setoidClass_eq_iff.2 (mem_setoidClass.1 hat).2⟩)
    (fun h ↦ by
      obtain ⟨x, -, hx⟩ := mem_image.1 h
      exact notMem_empty _ (hx ▸ self_mem_setoidClass r x))

theorem parts_ofSetoidOn (r : Setoid s) :
    (ofSetoidOn r).parts = (univ : Finset s).image (setoidClass r) := by
  rfl

theorem part_ofSetoidOn (r : Setoid s) (x : s) : (ofSetoidOn r).part x = setoidClass r x :=
  (ofSetoidOn r).part_eq_of_mem (by rw [parts_ofSetoidOn]; exact mem_image_of_mem _ (mem_univ _))
    (self_mem_setoidClass r x)

theorem setoidClass_toSetoid (P : Finpartition s) (x : s) :
    setoidClass P.toSetoid x = P.part x := by
  ext a
  rw [mem_setoidClass]
  constructor
  · rintro ⟨ha, h⟩
    rw [toSetoid_iff] at h
    exact (P.mem_part_iff_part_eq_part ha x.2).2 h.symm
  · intro ha
    have has : a ∈ s := P.part_subset _ ha
    exact ⟨has, ((P.mem_part_iff_part_eq_part has x.2).1 ha).symm⟩

theorem ofSetoidOn_toSetoid (P : Finpartition s) : ofSetoidOn P.toSetoid = P := by
  ext t
  rw [parts_ofSetoidOn, mem_image]
  simp only [mem_univ, true_and, setoidClass_toSetoid]
  constructor
  · rintro ⟨x, rfl⟩
    exact P.part_mem.2 x.2
  · intro ht
    obtain ⟨a, ha, hat⟩ := P.part_surjOn ht
    exact ⟨⟨a, ha⟩, hat⟩

theorem toSetoid_ofSetoidOn (r : Setoid s) : (ofSetoidOn r).toSetoid = r := by
  ext x y
  rw [toSetoid_iff, part_ofSetoidOn, part_ofSetoidOn, setoidClass_eq_iff]

theorem toSetoid_le_toSetoid_iff {P Q : Finpartition s} : P.toSetoid ≤ Q.toSetoid ↔ P ≤ Q := by
  constructor
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := P.part_surjOn hb
    refine ⟨Q.part a, Q.part_mem.2 ha, fun c hc ↦ ?_⟩
    have hcs : c ∈ s := P.part_subset _ hc
    have hPc : P.toSetoid ⟨c, hcs⟩ ⟨a, ha⟩ := (P.mem_part_iff_part_eq_part hcs ha).1 hc
    exact (Q.mem_part_iff_part_eq_part hcs ha).2 (Setoid.le_def.1 h hPc)
  · refine fun h ↦ Setoid.le_def.2 fun {x y} hxy ↦ ?_
    obtain ⟨c, hc, hxc⟩ := h (P.part_mem.2 x.2)
    have hy : (y : α) ∈ P.part x :=
      (P.mem_part_iff_part_eq_part y.2 x.2).2 (toSetoid_iff.1 hxy).symm
    rw [toSetoid_iff, Q.part_eq_of_mem hc (hxc (P.mem_part x.2)), Q.part_eq_of_mem hc (hxc hy)]

/-- **Finite partitions of `s` are the equivalence relations on `s`**, refinement being the order
of equivalence relations. -/
noncomputable def orderIsoSetoid (s : Finset α) : Finpartition s ≃o Setoid s where
  toFun := toSetoid
  invFun := ofSetoidOn
  left_inv := ofSetoidOn_toSetoid
  right_inv := toSetoid_ofSetoidOn
  map_rel_iff' := toSetoid_le_toSetoid_iff

@[simp]
theorem orderIsoSetoid_apply (P : Finpartition s) : orderIsoSetoid s P = P.toSetoid :=
  rfl

@[simp]
theorem orderIsoSetoid_symm_apply (r : Setoid s) : (orderIsoSetoid s).symm r = ofSetoidOn r :=
  rfl

/-- The classes of `P.toSetoid` are the parts of `P`. -/
theorem nat_card_quotient_toSetoid (P : Finpartition s) :
    Nat.card (Quotient P.toSetoid) = #P.parts := by
  have e : Quotient P.toSetoid ≃ Set.range (fun x : s ↦ P.part x) :=
    Setoid.quotientKerEquivRange _
  have hr : Set.range (fun x : s ↦ P.part x) = (P.parts : Set (Finset α)) := by
    ext t
    simp only [Set.mem_range, mem_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact P.part_mem.2 x.2
    · intro ht
      obtain ⟨a, ha, hat⟩ := P.part_surjOn ht
      exact ⟨⟨a, ha⟩, hat⟩
  rw [Nat.card_congr e, hr, Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

end Finpartition
