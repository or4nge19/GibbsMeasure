/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Connectivity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Connected finite vertex sets: removing a vertex, overlapping covers

Two facts about a finite set `s` of vertices on which `G` induces a connected graph, used to run
inductions over `s` and over covers of `s`:

* `SimpleGraph.Connected.exists_adj_connected_induce_erase`: if `#s ≥ 2`, some `v ∈ s`, adjacent to
  another vertex of `s`, can be removed keeping `s.erase v` connected (Mathlib's
  `Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`, for `Finset`s of `V`);
* `SimpleGraph.connected_induce_overlap`: if nonempty finite sets `Y ∈ D` cover a set on which `G`
  induces a connected graph, then `D` is connected for the *overlap graph* joining `Y ≠ Z` when
  they share a vertex or contain adjacent vertices. This is how a family of localization domains
  with connected union is chained (Bałaban, CMP 116 (2.27)).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A finite set `s` of at least two vertices on which `G` induces a connected graph has a vertex
`v`, adjacent to some other vertex `u ∈ s`, such that `G` induces a connected graph on
`s.erase v`. -/
lemma Connected.exists_adj_connected_induce_erase [DecidableEq V] {s : Finset V}
    (hs : (G.induce (s : Set V)).Connected) (h : 1 < s.card) :
    ∃ v ∈ s, ∃ u ∈ s.erase v, G.Adj u v ∧ (G.induce (s.erase v : Set V)).Connected := by
  have : Nontrivial (s : Set V) :=
    Set.nontrivial_coe_sort.2 (by simpa using Finset.one_lt_card_iff_nontrivial.1 h)
  obtain ⟨v, hv⟩ := hs.exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨u, hu⟩ := hs.preconnected.exists_adj_of_nontrivial v
  refine ⟨v.1, v.2, u.1, Finset.mem_erase.2 ⟨fun h => hu.ne (Subtype.ext h.symm), u.2⟩,
    hu.symm, ?_⟩
  refine hv.map ⟨fun x => ⟨x.1.1, Finset.mem_erase.2 ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩,
    fun h => h⟩ ?_
  rintro ⟨y, hy⟩
  exact ⟨⟨⟨y, Finset.mem_of_mem_erase hy⟩,
    fun h => (Finset.mem_erase.1 hy).1 (congrArg Subtype.val h)⟩, rfl⟩

/-- **Overlapping covers of a connected set are connected.** If nonempty finite vertex sets
`Y ∈ D` cover a set on which `G` induces a connected graph, then `D` is connected for the graph
joining `Y ≠ Z` when some `y ∈ Y`, `z ∈ Z` are equal or adjacent. -/
lemma connected_induce_overlap {D : Finset (Finset V)} (hD₀ : ∀ Y ∈ D, Y.Nonempty)
    (hD : (G.induce (⋃ Y ∈ D, (Y : Set V))).Connected) :
    ((fromRel fun Y Z : Finset V => ∃ y ∈ Y, ∃ z ∈ Z, y = z ∨ G.Adj y z).induce
      (D : Set (Finset V))).Connected := by
  set H := fromRel fun Y Z : Finset V => ∃ y ∈ Y, ∃ z ∈ Z, y = z ∨ G.Adj y z
  have hstep : ∀ {Y Z : Finset V} (hY : Y ∈ D) (hZ : Z ∈ D) {y z : V}, y ∈ Y → z ∈ Z →
      (y = z ∨ G.Adj y z) → (H.induce (D : Set (Finset V))).Reachable ⟨Y, hY⟩ ⟨Z, hZ⟩ := by
    intro Y Z hY hZ y z hy hz hyz
    by_cases hYZ : Y = Z
    · subst hYZ
      rfl
    · exact Adj.reachable (induce_adj.2 ((fromRel_adj _ _ _).2
        ⟨hYZ, Or.inl ⟨y, hy, z, hz, hyz⟩⟩))
  have key : ∀ {y z : V} (p : G.Walk y z), (∀ x ∈ p.support, x ∈ ⋃ Y ∈ D, (Y : Set V)) →
      ∀ {Y Z : Finset V} (hY : Y ∈ D) (hZ : Z ∈ D), y ∈ Y → z ∈ Z →
        (H.induce (D : Set (Finset V))).Reachable ⟨Y, hY⟩ ⟨Z, hZ⟩ := by
    intro y z p
    induction p with
    | nil => exact fun _ _ _ hY hZ hy hz => hstep hY hZ hy hz (Or.inl rfl)
    | @cons u v w hadj q ih =>
      intro hsupp Y Z hY hZ hu hw
      obtain ⟨W, hW, hvW⟩ : ∃ W ∈ D, v ∈ W := by
        simpa using hsupp v (by simp)
      exact (hstep hY hW hu hvW (Or.inr hadj)).trans
        (ih (fun x hx => hsupp x (by simp [hx])) hW hZ hvW hw)
  obtain ⟨⟨x, hx⟩⟩ := hD.nonempty
  obtain ⟨Y₀, hY₀, -⟩ : ∃ Y ∈ D, x ∈ Y := by simpa using hx
  refine (connected_iff _).2 ⟨fun ⟨Y, hY⟩ ⟨Z, hZ⟩ => ?_, ⟨⟨Y₀, hY₀⟩⟩⟩
  obtain ⟨y, hy⟩ := hD₀ Y hY
  obtain ⟨z, hz⟩ := hD₀ Z hZ
  obtain ⟨p, hp⟩ := hD.exists_walk_of_induce (Set.mem_biUnion hY hy) (Set.mem_biUnion hZ hz)
  exact key p hp hY hZ hy hz

end SimpleGraph
