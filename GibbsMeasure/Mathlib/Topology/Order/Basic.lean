/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Topology.Order.Basic

/-!
# `atTop` and `atBot` are countably generated on separable subtypes

For a subtype of a linearly ordered space with the order topology, the filters `atTop` and `atBot`
of the induced order are countably generated as soon as the subtype is separable
(`instIsCountablyGenerated_atTop_subtype`, `instIsCountablyGenerated_atBot_subtype`). This is
what lets measure-continuity arguments along `atTop` run inside an arbitrary set `A ⊆ ℝ`.

## Provenance

Staged from Mathlib PR #44802 (Weiyi Wang, Apache 2.0; head `4a2214d`, open; also part of Mathlib
PR #44928), where `instIsCountablyGenerated_atTop` of `Mathlib/Topology/Order/Basic.lean` is
generalized to subtypes and the original instance is recovered through `OrderIso.Set.univ`. Here
only the subtype instances are added, with the PR's proof; the pinned
`instIsCountablyGenerated_atTop` is left as it is. Delete this file at a pin that contains the PR.
-/

@[expose] public section

open Set Filter TopologicalSpace

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]

@[to_dual]
instance instIsCountablyGenerated_atTop_subtype {P : α → Prop} [SeparableSpace (Subtype P)] :
    IsCountablyGenerated (atTop : Filter (Subtype P)) := by
  obtain (h | ⟨x, hx⟩) := Set.eq_empty_or_nonempty {x : (Subtype P) | IsTop x}
  · obtain ⟨s, s_count, hs⟩ := exists_countable_dense (Subtype P)
    have : atTop = generate (Ici '' s) := by
      refine atTop_eq_generate_of_not_bddAbove fun ⟨x, hx⟩ ↦ ?_
      simp only [eq_empty_iff_forall_notMem, IsTop, mem_ofPred_eq, not_forall, not_le] at h
      obtain ⟨y, hy, hxy⟩ := hs.exists_mem_open isOpen_Ioi (h x)
      exact (hx hy).not_gt hxy
    rw [this]
    exact ⟨_, s_count.image _, rfl⟩
  · rw [atTop_eq_pure_of_isTop hx]
    exact isCountablyGenerated_pure x
