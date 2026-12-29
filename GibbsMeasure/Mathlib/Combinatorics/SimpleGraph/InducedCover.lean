/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InducedChain

/-!
# A preconnected set over a separated copy is the copy

Let `f` map the vertices of a graph `G` onto another type (a covering projection), and let `C`
be a set of vertices (a copy) on which `f` is injective and which is separated: a neighbour of a
vertex of `C` whose image lies in `f '' C` lies in `C`. Then every set `Z` on which `G` induces a
preconnected graph, which meets `C` and has the same image as `C`, is `C`: adjacent vertices
cannot cross the separation, connectedness propagates the copy, and the image fills it.

* `SimpleGraph.eq_of_preconnected_induce_of_image_eq`: the statement.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-- **Copy propagation**: for a map `f` injective on a separated set `C` (every `G`-neighbour of a
vertex of `C` with its image in `f '' C` lies in `C`), a set `Z` on which `G` induces a
preconnected graph, with `f '' Z = f '' C` and meeting `C`, is `C`. -/
theorem eq_of_preconnected_induce_of_image_eq (f : V → W) {C Z : Set V}
    (hsep : ∀ u ∈ C, ∀ v, G.Adj u v → f v ∈ f '' C → v ∈ C) (hinj : Set.InjOn f C)
    (hZ : (G.induce Z).Preconnected) (himg : f '' Z = f '' C) {u : V} (huZ : u ∈ Z)
    (huC : u ∈ C) : Z = C := by
  have hsub : Z ⊆ C := subset_of_preconnected_induce hZ
    (fun a ha v hv hav ↦ hsep a ha v hav (by rw [← himg]; exact Set.mem_image_of_mem f hv))
    huZ huC
  refine Set.Subset.antisymm hsub fun c hc ↦ ?_
  have hfc : f c ∈ f '' Z := by
    rw [himg]
    exact Set.mem_image_of_mem f hc
  obtain ⟨z, hz, hzc⟩ := hfc
  rw [← hinj (hsub hz) hc hzc]
  exact hz

end SimpleGraph
