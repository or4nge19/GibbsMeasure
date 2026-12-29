/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Uniqueness from continuity of local selections

At an accumulation point the value of a continuous selection is determined
by its punctured germ. It suffices to check continuity after changing
that one value to each allowed value of the relation.
-/

@[expose] public section

open Filter Topology

/-- A second value could replace the value at the centre alone. Continuity
of that selection would then give two limits of the same punctured germ. -/
theorem AccPt.existsUnique_of_continuousWithinAt_selection
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} {x : X} (ha : AccPt x (𝓟 s)) (hx : x ∈ s)
    {R : X → Y → Prop} {f : X → Y} (hf : ∀ᶠ t in 𝓝[s] x, R t (f t))
    (hc : ∀ g : X → Y, (∀ t, t ≠ x → g t = f t) → R x (g x) → ContinuousWithinAt g s x) :
    ∃! y, R x y := by
  classical
  have hn := accPt_principal_iff_nhdsWithin.mp ha
  have hy : R x (f x) := hf.self_of_nhdsWithin hx
  refine ⟨f x, hy, fun z hz ↦ ?_⟩
  have hu := hc (Function.update f x z) (fun _ ht ↦ Function.update_of_ne ht _ _)
    (by simpa using hz)
  exact tendsto_nhds_unique (continuousWithinAt_update_same.mp hu)
    ((hc f (fun _ _ ↦ rfl) hy).mono Set.sdiff_subset)
