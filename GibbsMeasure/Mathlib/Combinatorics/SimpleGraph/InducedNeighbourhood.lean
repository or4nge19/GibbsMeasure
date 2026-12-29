/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InducedChain
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Connected unions of neighbourhoods and the components they separate

For a graph `G` and neighbourhoods `N a ∋ a` on which `G` induces preconnected graphs:

* `SimpleGraph.connected_induce_biUnion_of_connected`: the union of the neighbourhoods of a set on
  which `G` induces a connected graph is connected;
* `SimpleGraph.exists_forall_not_reachable_of_not_connected_induce_biUnion`: if the union of the
  neighbourhoods of `X ∪ P` is not connected and `G` induces a connected graph on `X`, some `p ∈ P`
  is not reachable from `X` inside `X ∪ P`;
* `SimpleGraph.mem_compl_closure_of_adj`: the vertices that are neither reachable from `p` inside
  `A` nor adjacent to such a vertex form a set closed under stepping to adjacent vertices of `A`;
* `SimpleGraph.prod_eq_prod_of_preconnected_induce`, `subset_of_prod_ne_zero`: a product of
  parameters over a preconnected set meeting a set `Y` closed under the active adjacency only reads
  the parameters on `Y`, and a nonzero product lies in `Y` (the weakening products of MBM1 §5);
* `SimpleGraph.preconnected_induce_insert`: adding a neighbour keeps a set preconnected.

These are the combinatorics of the component argument of NLM1 prop:rgnl-finite-locality: the set
`Y'(X, P)` of cubes meeting `X ∪ P` is disconnected only if a parameter cube of `P` lies outside
the component of `X` among the active cubes, and the cubes away from that parameter's component
are closed under the active adjacency.

## References

* NLM1 (*The nonlinear renormalization step*), §5.2, Proposition 5.3 `prop:rgnl-finite-locality`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **The union of the neighbourhoods of a connected set is connected**: if `G` induces a connected
graph on `A`, and for `a ∈ A` the neighbourhood `N a` contains `a` and `G` induces a preconnected
graph on it, then `G` induces a connected graph on `⋃ a ∈ A, N a`. -/
lemma connected_induce_biUnion_of_connected {A : Set V} {N : V → Set V}
    (hA : (G.induce A).Connected) (hN : ∀ a ∈ A, a ∈ N a)
    (hNc : ∀ a ∈ A, (G.induce (N a)).Preconnected) :
    (G.induce (⋃ a ∈ A, N a)).Connected := by
  obtain ⟨⟨a₀, ha₀⟩⟩ := hA.nonempty
  have hsub : A ⊆ ⋃ a ∈ A, N a := fun a ha ↦ Set.mem_biUnion ha (hN a ha)
  refine induce_connected_of_patches a₀ (hsub ha₀) fun {v} hv ↦ ?_
  obtain ⟨a, ha, hva⟩ := Set.mem_iUnion₂.1 hv
  have hc := induce_union_connected hA.preconnected (hNc a ha) ⟨a, ha, hN a ha⟩
  exact ⟨A ∪ N a, Set.union_subset hsub (Set.subset_biUnion_of_mem ha), Or.inl ha₀, Or.inr hva,
    hc.preconnected _ _⟩

/-- **A disconnected union of neighbourhoods separates a vertex of `P` from `X`**: if `G` induces a
connected graph on `X`, every neighbourhood contains its centre and induces a preconnected graph,
and the union of the neighbourhoods of `X ∪ P` is not connected, then some `p ∈ P` is reachable
from no vertex of `X` inside `X ∪ P`. -/
lemma exists_forall_not_reachable_of_not_connected_induce_biUnion {X P : Set V} {N : V → Set V}
    (hX : (G.induce X).Connected) (hN : ∀ a, a ∈ N a) (hNc : ∀ a, (G.induce (N a)).Preconnected)
    (h : ¬ (G.induce (⋃ a ∈ X ∪ P, N a)).Connected) :
    ∃ p, ∃ hp : p ∈ P, ∀ x, ∀ hx : x ∈ X,
      ¬ (G.induce (X ∪ P)).Reachable ⟨x, Or.inl hx⟩ ⟨p, Or.inr hp⟩ := by
  by_contra hcon
  push Not at hcon
  refine h (connected_induce_biUnion_of_connected ?_ (fun a _ ↦ hN a) fun a _ ↦ hNc a)
  obtain ⟨⟨x₀, hx₀⟩⟩ := hX.nonempty
  have hXX : ∀ x (hx : x ∈ X), (G.induce (X ∪ P)).Reachable ⟨x₀, Or.inl hx₀⟩ ⟨x, Or.inl hx⟩ :=
    fun x hx ↦ (hX.preconnected ⟨x₀, hx₀⟩ ⟨x, hx⟩).map
      (induceHomOfLE G Set.subset_union_left).toHom
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x₀, Or.inl hx₀⟩, ?_⟩
  rintro ⟨v, hv | hv⟩
  · exact hXX v hv
  · obtain ⟨x, hx, hr⟩ := hcon v hv
    exact (hXX x hx).trans hr

/-- **The vertices away from a component are closed under adjacency inside `A`**: let `C` be the
set of vertices of `A` reachable from `p` inside `A`. If `c` is neither in `C` nor adjacent to a
vertex of `C`, then neither is any vertex `c' ∈ A` adjacent to `c`. -/
lemma mem_compl_closure_of_adj {A : Set V} {p : V} (hp : p ∈ A) {c c' : V}
    (hc : (∀ hc : c ∈ A, ¬ (G.induce A).Reachable ⟨p, hp⟩ ⟨c, hc⟩) ∧
      ∀ d (hd : d ∈ A), (G.induce A).Reachable ⟨p, hp⟩ ⟨d, hd⟩ → ¬ G.Adj c d)
    (hadj : G.Adj c c') (hc' : c' ∈ A) :
    (∀ hc' : c' ∈ A, ¬ (G.induce A).Reachable ⟨p, hp⟩ ⟨c', hc'⟩) ∧
      ∀ d (hd : d ∈ A), (G.induce A).Reachable ⟨p, hp⟩ ⟨d, hd⟩ → ¬ G.Adj c' d := by
  refine ⟨fun hc'' hr ↦ hc.2 c' hc'' hr hadj, fun d hd hr hadj' ↦ ?_⟩
  exact hc.2 c' hc' (hr.trans (Adj.reachable (induce_adj.2 hadj'.symm))) hadj

/-- **A product over a preconnected set only reads the parameters of a closed set it meets**: if
`G` induces a preconnected graph on `Z`, `Z` meets `Y` when it is nonempty and nonzero under `s`
or `s'`, `Y` contains every vertex adjacent to it with a nonzero parameter under `s` or `s'`, and
`s = s'` on `Y`, then the products of `s` and `s'` over `Z` agree. -/
theorem prod_eq_prod_of_preconnected_induce [DecidableEq V] {M : Type*} [CommMonoidWithZero M]
    {Z Y : Finset V}
    {s s' : V → M} (hZ : (G.induce (Z : Set V)).Preconnected)
    (hZY : ((∀ c ∈ Z, s c ≠ 0) ∨ ∀ c ∈ Z, s' c ≠ 0) → Z.Nonempty → (Z ∩ Y).Nonempty)
    (hY : ∀ c ∈ Y, ∀ c', G.Adj c c' → s c' ≠ 0 ∨ s' c' ≠ 0 → c' ∈ Y)
    (hss' : ∀ c ∈ Y, s c = s' c) : ∏ c ∈ Z, s c = ∏ c ∈ Z, s' c := by
  by_cases h : (∀ c ∈ Z, s c ≠ 0) ∨ ∀ c ∈ Z, s' c ≠ 0
  · rcases Z.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨u, hu⟩ := hZY h hne
    rw [Finset.mem_inter] at hu
    have hsub := subset_of_preconnected_induce hZ (Y := (Y : Set V))
      (fun a ha b hb hab ↦ hY a ha b hab (h.imp (fun h ↦ h b hb) fun h ↦ h b hb)) hu.1 hu.2
    exact Finset.prod_congr rfl fun c hc ↦ hss' c (hsub hc)
  · push Not at h
    obtain ⟨⟨c, hc, hs⟩, c', hc', hs'⟩ := h
    rw [Finset.prod_eq_zero hc hs, Finset.prod_eq_zero hc' hs']

/-- **A nonzero product over a preconnected set lies in a closed set it meets.** -/
theorem subset_of_prod_ne_zero [DecidableEq V] {M : Type*} [CommMonoidWithZero M]
    {Z Y : Finset V} {s : V → M} (hZ : (G.induce (Z : Set V)).Preconnected)
    (hZY : (∀ c ∈ Z, s c ≠ 0) → Z.Nonempty → (Z ∩ Y).Nonempty)
    (hY : ∀ c ∈ Y, ∀ c', G.Adj c c' → s c' ≠ 0 → c' ∈ Y) (h : ∏ c ∈ Z, s c ≠ 0) : Z ⊆ Y := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact Finset.empty_subset _
  have hs : ∀ c ∈ Z, s c ≠ 0 := fun c hc h0 ↦ h (Finset.prod_eq_zero hc h0)
  obtain ⟨u, hu⟩ := hZY hs hne
  rw [Finset.mem_inter] at hu
  exact fun c hc ↦ subset_of_preconnected_induce hZ (Y := (Y : Set V))
    (fun a ha b hb hab ↦ hY a ha b hab (hs b hb)) hu.1 hu.2 hc

/-- **Adding a neighbour keeps a set preconnected**: if `G` induces a preconnected graph on `A`
and `x ∈ A`, it induces a preconnected graph on `insert y A` for any `y` equal or adjacent to
`x`. -/
theorem preconnected_induce_insert {A : Set V} (hA : (G.induce A).Preconnected) {x y : V}
    (hx : x ∈ A) (hy : x = y ∨ G.Adj x y) : (G.induce (insert y A)).Preconnected := by
  rcases hy with rfl | hadj
  · rwa [Set.insert_eq_of_mem hx]
  have e : insert y A = A ∪ {x, y} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | hz)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl hz
    · rintro (hz | rfl | rfl)
      · exact Or.inr hz
      · exact Or.inr hx
      · exact Or.inl rfl
  rw [e]
  exact (induce_union_connected hA (induce_pair_connected_of_adj hadj).preconnected
    ⟨x, hx, Set.mem_insert x _⟩).preconnected

end SimpleGraph
