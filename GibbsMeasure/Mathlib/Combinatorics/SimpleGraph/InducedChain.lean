/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Closed sets and chains of preconnected induced subgraphs

Two facts about vertex sets on which `G` induces a preconnected graph, used for the component
restriction of weakened walk sums (FBM1 Proposition 4.1: a face-connected walk support lies in
one component of the active cubes):

* `SimpleGraph.subset_of_preconnected_induce`: a set `Y` containing every vertex of `Z` adjacent
  to one of its own contains all of the preconnected `Z` as soon as it meets it;
* `SimpleGraph.preconnected_induce_iUnion_fin`: a chain `s 0, …, s n` of preconnected sets whose
  consecutive members meet has a preconnected union (Mathlib's `induce_union_connected`, iterated).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **A set closed under adjacency inside a preconnected set contains it once they meet**: if `G`
induces a preconnected graph on `Z` and every vertex of `Z` adjacent to a vertex of `Y` lies in
`Y`, then `Z ⊆ Y` as soon as `Z` and `Y` share a vertex. -/
lemma subset_of_preconnected_induce {Z Y : Set V} (hZ : (G.induce Z).Preconnected)
    (hY : ∀ u ∈ Y, ∀ v ∈ Z, G.Adj u v → v ∈ Y) {u : V} (huZ : u ∈ Z) (huY : u ∈ Y) :
    Z ⊆ Y := by
  intro v hv
  obtain ⟨p⟩ := hZ ⟨u, huZ⟩ ⟨v, hv⟩
  suffices h : ∀ a b : Z, (G.induce Z).Walk a b → (a : V) ∈ Y → (b : V) ∈ Y from h _ _ p huY
  intro a b q
  induction q with
  | nil => exact id
  | cons hadj _ ih => exact fun ha ↦ ih (hY _ ha _ (Subtype.prop _) (induce_adj.1 hadj))

/-- **A chain of overlapping preconnected sets is preconnected**: if `G` induces preconnected
graphs on `s 0, …, s n` and consecutive sets meet, it induces a preconnected graph on their
union. -/
lemma preconnected_induce_iUnion_fin {n : ℕ} (s : Fin (n + 1) → Set V)
    (hs : ∀ i, (G.induce (s i)).Preconnected)
    (hne : ∀ j : Fin n, (s j.castSucc ∩ s j.succ).Nonempty) :
    (G.induce (⋃ i, s i)).Preconnected := by
  induction n with
  | zero =>
    have h : (⋃ i, s i) = s 0 := by
      ext x
      simp [Fin.exists_fin_one]
    rw [h]
    exact hs 0
  | succ n ih =>
    have h : (⋃ i, s i) = s 0 ∪ ⋃ i : Fin (n + 1), s i.succ := by
      ext x
      simp [Fin.exists_fin_succ]
    rw [h]
    refine (induce_union_connected (hs 0)
      (ih (fun i ↦ s i.succ) (fun i ↦ hs _) fun j ↦ ?_) ?_).preconnected
    · have e : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      show (s j.castSucc.succ ∩ s j.succ.succ).Nonempty
      rw [e]
      exact hne j.succ
    · obtain ⟨x, hx0, hx1⟩ := hne 0
      exact ⟨x, by simpa using hx0, Set.mem_iUnion.2 ⟨0, hx1⟩⟩

end SimpleGraph
