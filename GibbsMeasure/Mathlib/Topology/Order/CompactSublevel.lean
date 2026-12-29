/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Order.Compact

/-!
# Open neighbourhoods of a sublevel set in a compact space

In a compact space, an open set containing the sublevel set `{x | f x ≤ a}` of a continuous
function `f` into a linear order without maximum contains a strict sublevel set `{x | f x < b}`
for some `b > a` (`Continuous.exists_gt_forall_lt_imp_mem`): the complement of the open set is
compact, and `f` attains a minimum on it, which is `> a`.
-/

@[expose] public section

open Set

variable {X α : Type*} [TopologicalSpace X] [CompactSpace X] [LinearOrder α] [TopologicalSpace α]
  [ClosedIicTopology α] [NoMaxOrder α]

/-- **An open neighbourhood of a sublevel set contains a strict sublevel set above it**: in a
compact space, if an open set `O` contains every point with `f x ≤ a`, `f` continuous, there is
`b > a` with every point with `f x < b` in `O`. -/
theorem Continuous.exists_gt_forall_lt_imp_mem {f : X → α} (hf : Continuous f) {O : Set X}
    (hO : IsOpen O) {a : α} (h : ∀ x, f x ≤ a → x ∈ O) : ∃ b > a, ∀ x, f x < b → x ∈ O := by
  rcases (Oᶜ).eq_empty_or_nonempty with he | hne
  · obtain ⟨b, hb⟩ := exists_gt a
    refine ⟨b, hb, fun x _ ↦ ?_⟩
    by_contra hx
    exact (eq_empty_iff_forall_notMem.1 he x) hx
  · obtain ⟨x₀, hx₀, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn hne hf.continuousOn
    refine ⟨f x₀, lt_of_not_ge fun hle ↦ hx₀ (h x₀ hle), fun x hx ↦ ?_⟩
    by_contra hxO
    exact (isMinOn_iff.1 hmin x hxO).not_gt hx
