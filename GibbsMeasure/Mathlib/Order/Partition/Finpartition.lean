/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Finite partitions of a finset: the top, refinements and transport

* `Finpartition.parts_top`, `Finpartition.eq_top_of_mem_parts`: on a nonempty finset `s` the top
  partition has the single part `s`, and it is the only partition with `s` as a part; so the parts
  of any other partition are proper subsets (`Finpartition.card_lt_of_mem_parts`).
* `Finpartition.eq_top_of_card_eq_one`, `Finpartition.eq_top_or_eq_bot_of_card_eq_two`: the
  partitions of a singleton and of a pair.
* `Finpartition.bind_restrict`, `Finpartition.restrict_bind`: the refinements of `P` are exactly
  the partitions `P.bind Q` for families `Q` of partitions of the parts of `P`, and `Q` is
  recovered by restriction; hence a sum of products over the refinements of `P` factors over the
  parts of `P` (`Finpartition.sum_Iic_prod`).
* `Finpartition.mapEmbedding`: the image of a partition of `s` under an injective map `f`, a
  partition of `s.map f`; `Finpartition.mapEmbedding_bijective`.
-/

@[expose] public section

open Finset

namespace Finpartition

variable {ι : Type*} [DecidableEq ι] {s : Finset ι}

/-! ### The top and the parts of a non-top partition -/

theorem parts_top (hs : s.Nonempty) : (⊤ : Finpartition s).parts = {s} := by
  refine Subset.antisymm (parts_top_subset _) (singleton_subset_iff.2 ?_)
  obtain ⟨t, ht⟩ := (⊤ : Finpartition s).parts_nonempty (nonempty_iff_ne_empty.1 hs)
  rwa [mem_singleton.1 (parts_top_subset _ ht)] at ht

theorem eq_top_of_mem_parts {P : Finpartition s} (hs : s ∈ P.parts) : P = ⊤ := by
  have hne : s.Nonempty := P.nonempty_of_mem_parts hs
  ext t
  rw [parts_top hne, mem_singleton]
  refine ⟨fun ht ↦ ?_, fun h ↦ h ▸ hs⟩
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts ht
  exact P.eq_of_mem_parts ht hs ha (P.subset ht ha)

/-- The parts of a partition other than `⊤` are proper subsets. -/
theorem card_lt_of_mem_parts {P : Finpartition s} (hP : P ≠ ⊤) {B : Finset ι}
    (hB : B ∈ P.parts) : #B < #s := by
  refine (card_le_card (P.subset hB)).lt_of_ne fun h ↦ hP (eq_top_of_mem_parts ?_)
  exact eq_of_subset_of_card_le (P.subset hB) h.ge ▸ hB

theorem eq_top_of_card_eq_one {P : Finpartition s} (hs : #s = 1) : P = ⊤ := by
  obtain ⟨a, rfl⟩ := card_eq_one.1 hs
  obtain ⟨b, hb⟩ := P.parts_nonempty (singleton_ne_empty a)
  refine eq_top_of_mem_parts ?_
  exact (subset_singleton_iff.1 (P.subset hb)).resolve_left (P.ne_empty hb) ▸ hb

/-- A partition all of whose parts are singletons is the bottom. -/
theorem eq_bot_of_forall_card_eq_one {P : Finpartition s} (h : ∀ B ∈ P.parts, #B = 1) :
    P = ⊥ := by
  refine le_antisymm (fun B hB ↦ ?_) bot_le
  obtain ⟨a, rfl⟩ := card_eq_one.1 (h B hB)
  exact ⟨{a}, mem_bot_iff.2 ⟨a, P.subset hB (mem_singleton_self a), rfl⟩, le_rfl⟩

/-- The two partitions of a pair. -/
theorem eq_top_or_eq_bot_of_card_eq_two {P : Finpartition s} (hs : #s = 2) : P = ⊤ ∨ P = ⊥ := by
  by_cases hP : P = ⊤
  · exact .inl hP
  · refine .inr (eq_bot_of_forall_card_eq_one fun B hB ↦ ?_)
    have := card_lt_of_mem_parts hP hB
    have := (P.nonempty_of_mem_parts hB).card_pos
    omega

/-! ### Refinements of a partition are families of partitions of its parts -/

theorem bind_le (P : Finpartition s) (Q : ∀ B ∈ P.parts, Finpartition B) : P.bind Q ≤ P := by
  intro C hC
  obtain ⟨B, hB, hCB⟩ := mem_bind.1 hC
  exact ⟨B, hB, (Q B hB).le hCB⟩

theorem restrict_bind (P : Finpartition s) (Q : ∀ B ∈ P.parts, Finpartition B) {B : Finset ι}
    (hB : B ∈ P.parts) : (P.bind Q).restrict (P.le hB) = Q B hB := by
  ext C
  rw [parts_restrict, mem_erase, mem_image]
  constructor
  · rintro ⟨hC, D, hD, rfl⟩
    obtain ⟨A, hA, hDA⟩ := mem_bind.1 hD
    obtain rfl : A = B := by
      by_contra hAB
      refine hC (eq_bot_iff.2 ?_)
      exact (inf_le_inf_right B ((Q A hA).le hDA)).trans (P.disjoint hA hB hAB).le_bot
    rwa [inf_eq_left.2 ((Q A hA).le hDA)]
  · intro hC
    exact ⟨(Q B hB).ne_bot hC, C, mem_bind.2 ⟨B, hB, hC⟩, inf_eq_left.2 ((Q B hB).le hC)⟩

theorem bind_restrict {P Q : Finpartition s} (hQ : Q ≤ P) :
    P.bind (fun _ hB ↦ Q.restrict (P.le hB)) = Q := by
  ext C
  rw [mem_bind]
  constructor
  · rintro ⟨B, hB, hC⟩
    rw [parts_restrict, mem_erase, mem_image] at hC
    obtain ⟨hC, D, hD, rfl⟩ := hC
    obtain ⟨B', hB', hDB'⟩ := hQ hD
    obtain rfl : B' = B := by
      by_contra hBB
      exact hC (eq_bot_iff.2 ((inf_le_inf_right B hDB').trans (P.disjoint hB' hB hBB).le_bot))
    rwa [inf_eq_left.2 hDB']
  · intro hC
    obtain ⟨B, hB, hCB⟩ := hQ hC
    refine ⟨B, hB, ?_⟩
    rw [parts_restrict, mem_erase, mem_image]
    exact ⟨Q.ne_bot hC, C, hC, inf_eq_left.2 hCB⟩

theorem prod_bind_parts {M : Type*} [CommMonoid M] (P : Finpartition s)
    (Q : ∀ B ∈ P.parts, Finpartition B) (f : Finset ι → M) :
    ∏ C ∈ (P.bind Q).parts, f C = ∏ B ∈ P.parts.attach, ∏ C ∈ (Q B.1 B.2).parts, f C := by
  rw [bind_parts, prod_biUnion]
  rintro ⟨B, hB⟩ - ⟨B', hB'⟩ - hBB'
  rw [Function.onFun, Finset.disjoint_left]
  rintro C hC hC'
  rw [Ne, Subtype.mk_eq_mk] at hBB'
  exact (Q B hB).ne_bot hC (eq_bot_iff.2 <|
    (le_inf ((Q B hB).le hC) ((Q B' hB').le hC')).trans (P.disjoint hB hB' hBB').le_bot)

/-- **A sum of products over the refinements of `P` factors over the parts of `P`**: a refinement
of `P` is a choice of a partition of each part. -/
theorem sum_Iic_prod {M : Type*} [CommSemiring M] [LocallyFiniteOrder (Finpartition s)]
    (P : Finpartition s) (f : Finset ι → M) :
    ∑ Q ∈ Iic P, ∏ C ∈ Q.parts, f C =
      ∏ B ∈ P.parts, ∑ Q : Finpartition B, ∏ C ∈ Q.parts, f C := by
  classical
  rw [prod_sum P.parts (fun _ ↦ univ) fun B (Q : Finpartition B) ↦ ∏ C ∈ Q.parts, f C]
  refine (sum_nbij' (fun Q B _ ↦ Q.restrict (P.le ‹_›)) (fun q ↦ P.bind q) ?_ ?_ ?_ ?_ ?_)
  · exact fun _ _ ↦ mem_pi.2 fun _ _ ↦ mem_univ _
  · exact fun q _ ↦ mem_Iic.2 (bind_le P q)
  · exact fun Q hQ ↦ bind_restrict (mem_Iic.1 hQ)
  · exact fun q _ ↦ funext fun B ↦ funext fun hB ↦ restrict_bind P q hB
  · intro Q hQ
    conv_lhs => rw [← bind_restrict (mem_Iic.1 hQ)]
    rw [prod_bind_parts]


/-! ### Transport along an injective map -/

section MapEmbedding

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **The image of a partition under an injective map**: the parts of `P` mapped by `f`, a
partition of `s.map f`. -/
def mapEmbedding (f : α ↪ β) {s : Finset α} (P : Finpartition s) : Finpartition (s.map f) :=
  ofExistsUnique (P.parts.map (Finset.mapEmbedding f).toEmbedding)
    (fun p hp ↦ by
      obtain ⟨B, hB, rfl⟩ := mem_map.1 hp
      exact map_subset_map.2 (P.subset hB))
    (fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
      refine ⟨(P.part a).map f, ⟨mem_map_of_mem _ (P.part_mem.2 ha),
        mem_map_of_mem _ (P.mem_part ha)⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      obtain ⟨B, hB, rfl⟩ := mem_map.1 ht
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, mem_map' f] at hat ⊢
      rw [P.part_eq_of_mem hB hat])
    (fun h ↦ by
      obtain ⟨B, hB, hB0⟩ := mem_map.1 h
      exact P.ne_empty hB (map_eq_empty.1 hB0))

@[simp]
theorem parts_mapEmbedding (f : α ↪ β) {s : Finset α} (P : Finpartition s) :
    (P.mapEmbedding f).parts = P.parts.map (Finset.mapEmbedding f).toEmbedding :=
  rfl

theorem mapEmbedding_injective (f : α ↪ β) {s : Finset α} :
    Function.Injective (mapEmbedding f : Finpartition s → Finpartition (s.map f)) := by
  intro P Q h
  ext B
  have := congrArg (fun R : Finpartition (s.map f) ↦ B.map f ∈ R.parts) h
  simpa [mem_map' (Finset.mapEmbedding f).toEmbedding] using this

theorem mapEmbedding_surjective (f : α ↪ β) {s : Finset α} :
    Function.Surjective (mapEmbedding f : Finpartition s → Finpartition (s.map f)) := by
  intro Q
  have hQ {C : Finset β} (hC : C ∈ Q.parts) : (C.preimage f f.injective.injOn).map f = C := by
    ext b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
      exact mem_preimage.1 ha
    · intro hb
      obtain ⟨a, -, rfl⟩ := mem_map.1 (Q.subset hC hb)
      exact mem_map_of_mem f (mem_preimage.2 hb)
  refine ⟨ofExistsUnique (Q.parts.image fun C ↦ C.preimage f f.injective.injOn) ?_ ?_ ?_, ?_⟩
  · intro p hp a ha
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hp
    have := Q.subset hC (mem_preimage.1 ha)
    exact (mem_map' f).1 this
  · intro a ha
    have hfa : f a ∈ s.map f := mem_map_of_mem f ha
    refine ⟨(Q.part (f a)).preimage f f.injective.injOn,
      ⟨mem_image_of_mem _ (Q.part_mem.2 hfa), mem_preimage.2 (Q.mem_part hfa)⟩, ?_⟩
    rintro t ⟨ht, hat⟩
    obtain ⟨C, hC, rfl⟩ := mem_image.1 ht
    rw [Q.part_eq_of_mem hC (mem_preimage.1 hat)]
  · intro h
    obtain ⟨C, hC, hC0⟩ := mem_image.1 h
    refine Q.ne_empty hC ?_
    rw [← hQ hC, hC0, map_empty]
  · ext C
    rw [parts_mapEmbedding, mem_map]
    constructor
    · rintro ⟨D, hD, rfl⟩
      obtain ⟨C', hC', rfl⟩ := mem_image.1 hD
      change (C'.preimage f f.injective.injOn).map f ∈ Q.parts
      rwa [hQ hC']
    · intro hC
      exact ⟨C.preimage f f.injective.injOn, mem_image_of_mem _ hC, hQ hC⟩

theorem mapEmbedding_bijective (f : α ↪ β) {s : Finset α} :
    Function.Bijective (mapEmbedding f : Finpartition s → Finpartition (s.map f)) :=
  ⟨mapEmbedding_injective f, mapEmbedding_surjective f⟩

end MapEmbedding

end Finpartition
