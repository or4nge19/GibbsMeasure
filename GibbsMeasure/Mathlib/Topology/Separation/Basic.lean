/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Separation.Basic

/-!
# Limits constrained to finite sets

A convergent map that eventually takes values in a finite subset of a T₁ space is
eventually equal to its limit.
-/

@[expose] public section

open Filter Topology

/-- A convergent map with eventually finite range is eventually equal to its limit. -/
theorem Filter.Tendsto.eventuallyEq_const_of_eventually_mem_finite
    {α β : Type*} [TopologicalSpace β] [T1Space β] {l : Filter α} {f : α → β} {b : β}
    (hf : Tendsto f l (𝓝 b)) {s : Set β} (hs : s.Finite)
    (hmem : ∀ᶠ a in l, f a ∈ s) : f =ᶠ[l] fun _ ↦ b := by
  have hclosed : IsClosed (s \ {b}) := (hs.subset Set.sdiff_subset).isClosed
  have hnb : (s \ {b})ᶜ ∈ 𝓝 b :=
    hclosed.isOpen_compl.mem_nhds (fun hb ↦ hb.2 rfl)
  filter_upwards [hf.eventually hnb, hmem] with a ha hma
  by_contra h
  exact ha ⟨hma, h⟩
