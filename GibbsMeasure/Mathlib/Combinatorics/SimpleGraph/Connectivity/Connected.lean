/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The components of an induced subgraph as a partition of its vertex set

For a graph `G` on `V` and a set `s ⊆ V`, the components `C` of `G.induce s`, read in `V` as
`Subtype.val '' C.supp`, partition `s` into pieces no two of which contain adjacent vertices:

* `SimpleGraph.iUnion_image_val_supp_induce`: they cover `s`;
* `SimpleGraph.pairwise_disjoint_image_val_supp_induce`: distinct components are disjoint;
* `SimpleGraph.ConnectedComponent.eq_of_adj_induce`,
  `SimpleGraph.ConnectedComponent.not_adj_of_ne_induce`: vertices of distinct components are not
  adjacent in `G`;
* `SimpleGraph.natCard_connectedComponent_induce_le`: there are at most `|s|` of them (finitely
  many for finite `V`: Mathlib's `Finite G.ConnectedComponent`).

## Searches

Mathlib `d13f23b7` has `iUnion_connectedComponentSupp`, `pairwise_disjoint_supp_connectedComponent`
and `connectedComponentMk_eq_of_adj` for the components of a graph on its own vertex type (for
`G.induce s`: subsets of the subtype `s`). The carrier has `image_val_supp_connectedComponentMk_eq`
(`GibbsMeasure/Mathlib/Combinatorics/SimpleGraph/Connectivity.lean`: the image of a support is the
set of vertices reachable inside `s`). Neither reads the components of `G.induce s` as a partition
of `s ⊆ V` (searched `image_val` with `supp`, `induce` with `iUnion`, `Disjoint` and `card`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (s : Set V)

/-- **The components of `G.induce s` cover `s`.** -/
theorem iUnion_image_val_supp_induce :
    ⋃ C : (G.induce s).ConnectedComponent, Subtype.val '' C.supp = s := by
  rw [← Set.image_iUnion, iUnion_connectedComponentSupp, Set.image_univ, Subtype.range_coe]

/-- **Distinct components of `G.induce s` are disjoint** as subsets of `V`. -/
theorem pairwise_disjoint_image_val_supp_induce :
    Pairwise fun C D : (G.induce s).ConnectedComponent ↦
      Disjoint (Subtype.val '' C.supp) (Subtype.val '' D.supp) := fun _ _ h ↦
  (Set.disjoint_image_iff Subtype.val_injective).2 (pairwise_disjoint_supp_connectedComponent _ h)

/-- **There are at most `|s|` components of `G.induce s`** (each contains a vertex of `s`). -/
theorem natCard_connectedComponent_induce_le [Finite s] :
    Nat.card (G.induce s).ConnectedComponent ≤ Nat.card s :=
  Nat.card_le_card_of_surjective _ fun C ↦ C.exists_rep

variable {G s}

/-- **Vertices of `s` adjacent in `G` lie in the same component of `G.induce s`.** -/
theorem ConnectedComponent.eq_of_adj_induce {C D : (G.induce s).ConnectedComponent} {u v : V}
    (hu : u ∈ Subtype.val '' C.supp) (hv : v ∈ Subtype.val '' D.supp) (h : G.Adj u v) :
    C = D := by
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨v, hv, rfl⟩ := hv
  rw [← (C.mem_supp_iff u).1 hu, ← (D.mem_supp_iff v).1 hv]
  exact connectedComponentMk_eq_of_adj (induce_adj.2 h)

/-- **Distinct components of `G.induce s` contain no adjacent vertices.** -/
theorem ConnectedComponent.not_adj_of_ne_induce {C D : (G.induce s).ConnectedComponent}
    (hCD : C ≠ D) {u v : V} (hu : u ∈ Subtype.val '' C.supp) (hv : v ∈ Subtype.val '' D.supp) :
    ¬ G.Adj u v :=
  fun h ↦ hCD (eq_of_adj_induce hu hv h)

end SimpleGraph
