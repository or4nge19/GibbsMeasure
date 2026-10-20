/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The Ursell function of a finite graph

The **Ursell function** of a finite graph `G` is the signed count of its connected spanning
subgraphs, `G.ursellFunction = ∑_{E ⊆ E(G), (V, E) connected} (-1) ^ #E`. Evaluated on the
incompatibility graph of a tuple of polymers it is the coefficient `φᵀ = SimpleGraph.clusterCoeff`
of the cluster series `L` of a polymer partition function, `Z = exp L`
(`Mathlib/Combinatorics/SimpleGraph/ClusterExpansion/Series.lean`); Penrose's tree-graph
inequality bounds it by the number of spanning trees of `G`
(`Mathlib/Combinatorics/SimpleGraph/Penrose.lean`).

## Connected spanning edge sets and spanning trees

* `SimpleGraph.connectedSpanningEdgeSubsetFinset`: the edge sets `E' ⊆ E(G)` with
  `fromEdgeSet E'` connected, and `ursellFunction_eq_sum_connectedSpanningEdgeSubsetFinset`;
  `connectedSpanningSubgraphFinset`: their graphs.
* `SimpleGraph.spanningTreeEdgeSubsetFinset` and `spanningTreeEdgeSubsetCount`: those whose graph
  is a tree; the graph-level `spanningTreeSubgraphFinset`, `spanningTreeSubgraphCount`, identified
  by `spanningTreeEdgeSubsetCount_eq_spanningTreeSubgraphCount`.
  `mem_spanningTreeEdgeSubsetFinset_iff_mem_connectedSpanningEdgeSubsetFinset_and_card`: the
  spanning trees are the connected spanning edge sets with `#V - 1` edges;
  `spanningTreeEdgeSubsetCount_pos_iff`: there is one iff `G` is connected.
* `SimpleGraph.spanningTreeEdgeSubsetFinset_eq_filter_subset_of_le`: for `H ≤ G` the spanning
  trees of `H` are those of `G` inside `E(H)`.
* `SimpleGraph.ursellFunction_eq_zero_of_not_connected` (only connected graphs contribute),
  `ursellFunction_bot`, `ursellFunction_eq_pow_card_edgeFinset_of_isTree` (on a tree, `φ` is the
  sign `(-1) ^ #E(G)`).

## The working form on a vertex set

`G.ursellOn S` is the same signed count over the edge sets of `G` inside the finite vertex set `S`
that connect `S` (`SimpleGraph.IsConnectedBy`), for any vertex type. It is the Ursell function of
the induced graph, `G.ursellOn S = (G.induce S).ursellFunction` for nonempty `S`
(`SimpleGraph.ursellOn_eq_ursellFunction_induce`; on a nonempty finite type
`SimpleGraph.ursellOn_univ`), and `G.ursellOn ∅ = 1`.

* `SimpleGraph.ursellOn_insert`: the **vertex-removal recursion**: for `v ∉ U` and `u₀ ∈ U`,
  `φ(U ∪ {v}) = -∑_{u₀ ∈ T ⊆ U, T meets N(v)} φ(T) φ((U \ T) ∪ {v})`. A connected edge set on
  `U ∪ {v}` is cut along the component `T` of `u₀` once `v` is deleted into: a connected edge
  set on `T`, the nonempty set of edges from `v` into `T`, and a connected edge set on
  `(U \ T) ∪ {v}`; the middle factor sums to `-1` (namespace `SimpleGraph.UrsellDecomp`).
* `SimpleGraph.neg_one_pow_mul_ursellOn_nonneg`: the **sign**, `0 ≤ (-1) ^ n φ(S)` for
  `#S = n + 1`, by induction through the recursion.
* `SimpleGraph.ursellOn_comap` (relabelling along an embedding), `SimpleGraph.ursellOn_congr`
  (only the adjacency inside `S` matters), `SimpleGraph.ursellOn_singleton`,
  `SimpleGraph.ursellOn_empty`.

## Provenance

The Ursell function and the API of connected spanning edge sets and spanning trees are ported from
ManyBody `ManyBody/ToMathlib/Combinatorics/SimpleGraph/Ursell.lean` at `1a9977c0` (module patch
`99c9a1fe`), with its definitions verbatim (`open Classical in` on the declarations that need it,
in place of the origin's file-level `open scoped Classical`), keeping the declarations that
Penrose's inequality, the subgraph tree count and the basic values use; the two theorems on
spanning trees of a subgraph are ported from ManyBody
`ManyBody/ToMathlib/Combinatorics/SimpleGraph/SpanningTreeCount.lean` at the same commits. The
origin's partition-lattice evaluation of the Ursell function of a complete graph
(`ursellFunction_completeGraph_eq_mu_bot_top`, over its `Data/Setoid/IncidenceAlgebra`), its second
count `connectedSpanningSubgraphCount` of the connected spanning edge sets, and its variants of the
tree/overfull decomposition are not ported.

`ursellOn`, the recursion, the sign and the invariance are ported from
scottnarmstrong/balaban-lean (Apache 2.0, Scott Armstrong), `Balaban/Polymer/Ursell.lean` and
`ursell_sign` of `Balaban/Polymer/Cluster.lean`, at `7721834`: the origin's reachability `Rch` is
Mathlib's `Relation.ReflTransGen` of the edge relation (bridged to reachability in `fromEdgeSet`
by `SimpleGraph.isConnectedBy_iff_reachable`), its `sym2Emb` is `Function.Embedding.sym2Map`, and
the decomposition maps are renamed (`Tf` ↦ `component`, `H1f` ↦ `componentEdges`, `W1f` ↦
`attachments`, `Hrf` ↦ `restEdges`, `Hb` ↦ `assemble`, `Tgt` ↦ `IsSplit`).

## References

* D. Brydges, *A short course on cluster expansions*, Les Houches 1984.
* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Ch. 5.

## Tags

Ursell function, cluster expansion, connected subgraph, spanning tree, Mayer expansion,
Kotecký–Preiss
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-! ### The Ursell function of a finite graph -/

section UrsellFunction

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **Ursell function** of a finite graph `G`: the signed count of connected spanning subgraphs,
`ursellFunction G = ∑_{E' ⊆ E(G), (V, E') connected} (-1) ^ |E'|`.

The combinatorial weight attached to a cluster in the Mayer / Kotecký–Preiss expansion of
`log Ξ`, with `G` the incompatibility graph of the cluster's polymers. -/
def ursellFunction : ℤ :=
  ∑ E' ∈ G.edgeFinset.powerset,
    if (fromEdgeSet (E' : Set (Sym2 V))).Connected then (-1) ^ E'.card else 0

/-- The finite set of edge subsets `E' ⊆ E(G)` whose associated spanning graph
`fromEdgeSet ↑E'` is connected.  The natural finite domain for later Penrose/tree-count
maps. -/
def connectedSpanningEdgeSubsetFinset : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter fun E' : Finset (Sym2 V) ↦
    (fromEdgeSet (E' : Set (Sym2 V))).Connected

@[simp]
theorem mem_connectedSpanningEdgeSubsetFinset {E' : Finset (Sym2 V)} :
    E' ∈ G.connectedSpanningEdgeSubsetFinset ↔
      E' ⊆ G.edgeFinset ∧ (fromEdgeSet (E' : Set (Sym2 V))).Connected := by
  simp [connectedSpanningEdgeSubsetFinset]

/-- A member of `connectedSpanningEdgeSubsetFinset` is an edge subset of `G`. -/
theorem subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset {E' : Finset (Sym2 V)}
    (hE' : E' ∈ G.connectedSpanningEdgeSubsetFinset) :
    E' ⊆ G.edgeFinset :=
  (G.mem_connectedSpanningEdgeSubsetFinset.mp hE').1

/-- A member of `connectedSpanningEdgeSubsetFinset` gives a connected spanning graph. -/
theorem connected_fromEdgeSet_of_mem_connectedSpanningEdgeSubsetFinset {E' : Finset (Sym2 V)}
    (hE' : E' ∈ G.connectedSpanningEdgeSubsetFinset) :
    (fromEdgeSet (E' : Set (Sym2 V))).Connected :=
  (G.mem_connectedSpanningEdgeSubsetFinset.mp hE').2

/-- The Ursell function as a signed sum over the finite domain
`connectedSpanningEdgeSubsetFinset`, with the connectivity test already absorbed into the domain. -/
theorem ursellFunction_eq_sum_connectedSpanningEdgeSubsetFinset :
    G.ursellFunction =
      ∑ E' ∈ G.connectedSpanningEdgeSubsetFinset, (-1 : ℤ) ^ E'.card := by
  rw [ursellFunction, connectedSpanningEdgeSubsetFinset, ← Finset.sum_filter]

omit [DecidableEq V] in
/-- The graph built from an edge subset of `G.edgeFinset` is a subgraph of `G`. -/
theorem fromEdgeSet_coe_le_of_mem_powerset {E' : Finset (Sym2 V)}
    (hE' : E' ∈ G.edgeFinset.powerset) :
    fromEdgeSet (↑E' : Set (Sym2 V)) ≤ G := by
  rw [Finset.mem_powerset] at hE'
  have hsub : (↑E' : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [← coe_edgeFinset]
    exact Finset.coe_subset.mpr hE'
  have hmono := fromEdgeSet_mono hsub
  rwa [fromEdgeSet_edgeSet] at hmono

omit [DecidableEq V] in
/-- If `E'` is an edge subset of `G`, then `fromEdgeSet ↑E'` has exactly edge set `E'`. -/
theorem edgeSet_fromEdgeSet_coe_of_subset_edgeFinset {E' : Finset (Sym2 V)}
    (hE' : E' ⊆ G.edgeFinset) :
    (fromEdgeSet (E' : Set (Sym2 V))).edgeSet = E' := by
  ext e
  rw [edgeSet_fromEdgeSet]
  constructor
  · intro he
    exact he.1
  · intro he
    exact ⟨he, by simpa using G.not_isDiag_of_mem_edgeFinset (hE' he)⟩

/-- If `E'` is an edge subset of `G`, then `fromEdgeSet ↑E'` has exactly edge finset `E'`. -/
theorem edgeFinset_fromEdgeSet_coe_of_subset_edgeFinset {E' : Finset (Sym2 V)}
    (hE' : E' ⊆ G.edgeFinset) :
    (fromEdgeSet (E' : Set (Sym2 V))).edgeFinset = E' := by
  ext e
  rw [mem_edgeFinset, G.edgeSet_fromEdgeSet_coe_of_subset_edgeFinset hE']
  change e ∈ (E' : Set (Sym2 V)) ↔ e ∈ (E' : Set (Sym2 V))
  rfl

omit [DecidableEq V] in
/-- On edge subsets of `G`, `fromEdgeSet` is injective. -/
theorem fromEdgeSet_coe_injective_on_subset_edgeFinset {E₁ E₂ : Finset (Sym2 V)}
    (hE₁ : E₁ ⊆ G.edgeFinset) (hE₂ : E₂ ⊆ G.edgeFinset)
    (h : fromEdgeSet (E₁ : Set (Sym2 V)) = fromEdgeSet (E₂ : Set (Sym2 V))) :
    E₁ = E₂ := by
  have hset := congrArg SimpleGraph.edgeSet h
  rw [G.edgeSet_fromEdgeSet_coe_of_subset_edgeFinset hE₁,
    G.edgeSet_fromEdgeSet_coe_of_subset_edgeFinset hE₂] at hset
  ext e
  change e ∈ (E₁ : Set (Sym2 V)) ↔ e ∈ (E₂ : Set (Sym2 V))
  rw [hset]

/-- On connected spanning edge subsets of `G`, `fromEdgeSet` is injective. -/
theorem fromEdgeSet_coe_injective_on_connectedSpanningEdgeSubsetFinset
    {E₁ E₂ : Finset (Sym2 V)}
    (hE₁ : E₁ ∈ G.connectedSpanningEdgeSubsetFinset)
    (hE₂ : E₂ ∈ G.connectedSpanningEdgeSubsetFinset)
    (h : fromEdgeSet (E₁ : Set (Sym2 V)) = fromEdgeSet (E₂ : Set (Sym2 V))) :
    E₁ = E₂ :=
  G.fromEdgeSet_coe_injective_on_subset_edgeFinset
    (G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset hE₁)
    (G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset hE₂) h

open Classical in
/-- The finite set of connected spanning subgraphs of `G`, obtained by applying `fromEdgeSet` to
`connectedSpanningEdgeSubsetFinset`. -/
noncomputable def connectedSpanningSubgraphFinset : Finset (SimpleGraph V) :=
  G.connectedSpanningEdgeSubsetFinset.image fun E' : Finset (Sym2 V) ↦
    fromEdgeSet (E' : Set (Sym2 V))

/-- Membership in `connectedSpanningSubgraphFinset` is witnessed by a connected spanning edge
subset whose `fromEdgeSet` is the graph. -/
theorem mem_connectedSpanningSubgraphFinset {H : SimpleGraph V} :
    H ∈ G.connectedSpanningSubgraphFinset ↔
      ∃ E' ∈ G.connectedSpanningEdgeSubsetFinset,
        fromEdgeSet (E' : Set (Sym2 V)) = H := by
  simp [connectedSpanningSubgraphFinset]

open Classical in
/-- The finite set of spanning-tree subgraphs of `G`, using Mathlib's `SimpleGraph.IsTree`
predicate.  This is noncomputable only because Mathlib currently does not provide a finite
decidability instance for `IsTree`; the predicate itself is the ambient graph-theoretic one. -/
noncomputable def spanningTreeSubgraphFinset : Finset (SimpleGraph V) :=
  G.connectedSpanningSubgraphFinset.filter fun H ↦ H.IsTree

/-- The number of spanning-tree subgraphs of `G`, counted in the graph-level finite domain. -/
noncomputable def spanningTreeSubgraphCount : ℕ :=
  #G.spanningTreeSubgraphFinset

open Classical in
/-- The finite set of edge subsets whose associated spanning graph is a tree.  This is the
edge-subset version of `spanningTreeSubgraphFinset`, useful for future Penrose maps from connected
edge subsets to spanning trees. -/
noncomputable def spanningTreeEdgeSubsetFinset : Finset (Finset (Sym2 V)) :=
  G.connectedSpanningEdgeSubsetFinset.filter fun E' : Finset (Sym2 V) ↦
    (fromEdgeSet (E' : Set (Sym2 V))).IsTree

/-- The number of spanning-tree edge subsets of `G`. -/
noncomputable def spanningTreeEdgeSubsetCount : ℕ :=
  #G.spanningTreeEdgeSubsetFinset

/-- Membership in `spanningTreeSubgraphFinset`: a member is a connected spanning subgraph of `G`
which is a Mathlib tree. -/
theorem mem_spanningTreeSubgraphFinset {H : SimpleGraph V} :
    H ∈ G.spanningTreeSubgraphFinset ↔
      H ∈ G.connectedSpanningSubgraphFinset ∧ H.IsTree := by
  simp [spanningTreeSubgraphFinset]

/-- Membership in `spanningTreeEdgeSubsetFinset`: an edge subset belongs exactly when it is a
connected spanning edge subset and its associated graph is a tree. -/
theorem mem_spanningTreeEdgeSubsetFinset {E' : Finset (Sym2 V)} :
    E' ∈ G.spanningTreeEdgeSubsetFinset ↔
      E' ∈ G.connectedSpanningEdgeSubsetFinset ∧
        (fromEdgeSet (E' : Set (Sym2 V))).IsTree := by
  simp [spanningTreeEdgeSubsetFinset]

/-- Intrinsic membership in `spanningTreeEdgeSubsetFinset`: an edge subset belongs exactly when it
is an edge subset of `G` and its associated spanning graph is a Mathlib tree. -/
theorem mem_spanningTreeEdgeSubsetFinset_iff_subset_edgeFinset_and_isTree
    {E' : Finset (Sym2 V)} :
    E' ∈ G.spanningTreeEdgeSubsetFinset ↔
      E' ⊆ G.edgeFinset ∧ (fromEdgeSet (E' : Set (Sym2 V))).IsTree := by
  rw [G.mem_spanningTreeEdgeSubsetFinset, G.mem_connectedSpanningEdgeSubsetFinset]
  constructor
  · intro hE'
    exact ⟨hE'.1.1, hE'.2⟩
  · intro hE'
    exact ⟨⟨hE'.1, hE'.2.connected⟩, hE'.2⟩

/-- A spanning-tree subgraph is a graph-level connected spanning subgraph. -/
theorem mem_connectedSpanningSubgraphFinset_of_mem_spanningTreeSubgraphFinset
    {H : SimpleGraph V} (hH : H ∈ G.spanningTreeSubgraphFinset) :
    H ∈ G.connectedSpanningSubgraphFinset :=
  (G.mem_spanningTreeSubgraphFinset.mp hH).1

/-- A spanning-tree edge subset is a connected spanning edge subset. -/
theorem mem_connectedSpanningEdgeSubsetFinset_of_mem_spanningTreeEdgeSubsetFinset
    {E' : Finset (Sym2 V)} (hE' : E' ∈ G.spanningTreeEdgeSubsetFinset) :
    E' ∈ G.connectedSpanningEdgeSubsetFinset :=
  (G.mem_spanningTreeEdgeSubsetFinset.mp hE').1

/-- A member of `spanningTreeSubgraphFinset` is a tree. -/
theorem isTree_of_mem_spanningTreeSubgraphFinset {H : SimpleGraph V}
    (hH : H ∈ G.spanningTreeSubgraphFinset) :
    H.IsTree :=
  (G.mem_spanningTreeSubgraphFinset.mp hH).2

/-- A member of `spanningTreeEdgeSubsetFinset` gives a tree after applying `fromEdgeSet`. -/
theorem isTree_fromEdgeSet_of_mem_spanningTreeEdgeSubsetFinset {E' : Finset (Sym2 V)}
    (hE' : E' ∈ G.spanningTreeEdgeSubsetFinset) :
    (fromEdgeSet (E' : Set (Sym2 V))).IsTree :=
  (G.mem_spanningTreeEdgeSubsetFinset.mp hE').2

/-- A member of `spanningTreeSubgraphFinset` is connected. -/
theorem connected_of_mem_spanningTreeSubgraphFinset {H : SimpleGraph V}
    (hH : H ∈ G.spanningTreeSubgraphFinset) :
    H.Connected :=
  (G.isTree_of_mem_spanningTreeSubgraphFinset hH).connected

/-- A member of `spanningTreeEdgeSubsetFinset` gives a connected graph after applying
`fromEdgeSet`. -/
theorem connected_fromEdgeSet_of_mem_spanningTreeEdgeSubsetFinset {E' : Finset (Sym2 V)}
    (hE' : E' ∈ G.spanningTreeEdgeSubsetFinset) :
    (fromEdgeSet (E' : Set (Sym2 V))).Connected :=
  (G.isTree_fromEdgeSet_of_mem_spanningTreeEdgeSubsetFinset hE').connected

/-- A member of `spanningTreeEdgeSubsetFinset` is an edge subset of `G`. -/
theorem subset_edgeFinset_of_mem_spanningTreeEdgeSubsetFinset {E' : Finset (Sym2 V)}
    (hE' : E' ∈ G.spanningTreeEdgeSubsetFinset) :
    E' ⊆ G.edgeFinset :=
  G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset
    (G.mem_connectedSpanningEdgeSubsetFinset_of_mem_spanningTreeEdgeSubsetFinset hE')

open Classical in
/-- The graph-level spanning-tree domain is the image of the spanning-tree edge-subset domain under
`fromEdgeSet`. -/
theorem spanningTreeSubgraphFinset_eq_image_spanningTreeEdgeSubsetFinset :
    G.spanningTreeSubgraphFinset =
      G.spanningTreeEdgeSubsetFinset.image fun E' : Finset (Sym2 V) ↦
        fromEdgeSet (E' : Set (Sym2 V)) := by
  ext H
  constructor
  · intro hH
    rcases G.mem_connectedSpanningSubgraphFinset.mp
      (G.mem_spanningTreeSubgraphFinset.mp hH).1 with ⟨E', hE', hfrom⟩
    rw [Finset.mem_image]
    refine ⟨E', ?_, hfrom⟩
    rw [G.mem_spanningTreeEdgeSubsetFinset]
    exact ⟨hE', by simpa [hfrom] using (G.mem_spanningTreeSubgraphFinset.mp hH).2⟩
  · intro hH
    rw [Finset.mem_image] at hH
    rcases hH with ⟨E', hE', hfrom⟩
    rw [G.mem_spanningTreeSubgraphFinset]
    refine ⟨?_, ?_⟩
    · rw [G.mem_connectedSpanningSubgraphFinset]
      exact ⟨E', G.mem_connectedSpanningEdgeSubsetFinset_of_mem_spanningTreeEdgeSubsetFinset hE',
        hfrom⟩
    · simpa [← hfrom] using G.isTree_fromEdgeSet_of_mem_spanningTreeEdgeSubsetFinset hE'

/-- The edge-subset and graph-level spanning-tree counts agree. -/
theorem spanningTreeEdgeSubsetCount_eq_spanningTreeSubgraphCount :
    G.spanningTreeEdgeSubsetCount = G.spanningTreeSubgraphCount := by
  classical
  rw [spanningTreeEdgeSubsetCount, spanningTreeSubgraphCount,
    G.spanningTreeSubgraphFinset_eq_image_spanningTreeEdgeSubsetFinset]
  exact (Finset.card_image_of_injOn fun E₁ hE₁ E₂ hE₂ h ↦
    G.fromEdgeSet_coe_injective_on_connectedSpanningEdgeSubsetFinset
      (G.mem_connectedSpanningEdgeSubsetFinset_of_mem_spanningTreeEdgeSubsetFinset hE₁)
      (G.mem_connectedSpanningEdgeSubsetFinset_of_mem_spanningTreeEdgeSubsetFinset hE₂) h).symm

/-- A member of `connectedSpanningSubgraphFinset` is a spanning subgraph of `G`. -/
theorem le_of_mem_connectedSpanningSubgraphFinset {H : SimpleGraph V}
    (hH : H ∈ G.connectedSpanningSubgraphFinset) : H ≤ G := by
  rcases (G.mem_connectedSpanningSubgraphFinset.mp hH) with ⟨E', hE', rfl⟩
  exact fromEdgeSet_coe_le_of_mem_powerset (G := G)
    (Finset.mem_powerset.mpr (G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset hE'))

/-- A member of `spanningTreeSubgraphFinset` is a spanning subgraph of `G`. -/
theorem le_of_mem_spanningTreeSubgraphFinset {H : SimpleGraph V}
    (hH : H ∈ G.spanningTreeSubgraphFinset) :
    H ≤ G :=
  G.le_of_mem_connectedSpanningSubgraphFinset
    (G.mem_connectedSpanningSubgraphFinset_of_mem_spanningTreeSubgraphFinset hH)

/-- The spanning-tree subgraph domain is nonempty exactly when the host graph is connected.
The forward direction is monotonicity of connectedness; the reverse direction uses Mathlib's
`Connected.exists_isTree_le`, so this is a genuine spanning-tree existence bridge rather than a
new local assumption. -/
theorem spanningTreeSubgraphFinset_nonempty_iff :
    G.spanningTreeSubgraphFinset.Nonempty ↔ G.Connected := by
  constructor
  · rintro ⟨T, hT⟩
    exact (G.connected_of_mem_spanningTreeSubgraphFinset hT).mono
      (G.le_of_mem_spanningTreeSubgraphFinset hT)
  · intro hconn
    classical
    rcases hconn.exists_isTree_le with ⟨T, hTG, hTtree⟩
    refine ⟨T, ?_⟩
    rw [G.mem_spanningTreeSubgraphFinset]
    constructor
    · rw [G.mem_connectedSpanningSubgraphFinset]
      refine ⟨T.edgeFinset, ?_, ?_⟩
      · rw [G.mem_connectedSpanningEdgeSubsetFinset]
        exact ⟨edgeFinset_mono hTG,
          by simpa [coe_edgeFinset, fromEdgeSet_edgeSet] using hTtree.connected⟩
      · rw [coe_edgeFinset, fromEdgeSet_edgeSet]
    · exact hTtree

/-- The spanning-tree subgraph domain is empty exactly when the host graph is disconnected. -/
theorem spanningTreeSubgraphFinset_eq_empty_iff :
    G.spanningTreeSubgraphFinset = ∅ ↔ ¬ G.Connected := by
  constructor
  · intro hdomain hconn
    have hnonempty := (G.spanningTreeSubgraphFinset_nonempty_iff).mpr hconn
    rcases hnonempty with ⟨T, hT⟩
    simp [hdomain] at hT
  · intro hconn
    rw [← Finset.not_nonempty_iff_eq_empty]
    exact fun hnonempty ↦ hconn ((G.spanningTreeSubgraphFinset_nonempty_iff).mp hnonempty)

/-- The spanning-tree subgraph domain has positive cardinality exactly when the host graph is
connected. -/
theorem card_spanningTreeSubgraphFinset_pos_iff :
    0 < #G.spanningTreeSubgraphFinset ↔ G.Connected := by
  rw [Finset.card_pos, G.spanningTreeSubgraphFinset_nonempty_iff]

/-- The spanning-tree subgraph domain has cardinality zero exactly when the host graph is
disconnected. -/
theorem card_spanningTreeSubgraphFinset_eq_zero_iff :
    #G.spanningTreeSubgraphFinset = 0 ↔ ¬ G.Connected := by
  rw [Finset.card_eq_zero, G.spanningTreeSubgraphFinset_eq_empty_iff]

/-- The spanning-tree subgraph count is positive exactly when the host graph is connected. -/
theorem spanningTreeSubgraphCount_pos_iff :
    0 < G.spanningTreeSubgraphCount ↔ G.Connected := by
  rw [spanningTreeSubgraphCount, G.card_spanningTreeSubgraphFinset_pos_iff]

/-- The spanning-tree subgraph count vanishes exactly when the host graph is disconnected. -/
theorem spanningTreeSubgraphCount_eq_zero_iff :
    G.spanningTreeSubgraphCount = 0 ↔ ¬ G.Connected := by
  rw [spanningTreeSubgraphCount, G.card_spanningTreeSubgraphFinset_eq_zero_iff]

/-- The spanning-tree edge-subset domain is nonempty exactly when the host graph is connected. -/
theorem spanningTreeEdgeSubsetFinset_nonempty_iff :
    G.spanningTreeEdgeSubsetFinset.Nonempty ↔ G.Connected := by
  constructor
  · rintro ⟨E', hE'⟩
    exact (G.connected_fromEdgeSet_of_mem_spanningTreeEdgeSubsetFinset hE').mono
      (fromEdgeSet_coe_le_of_mem_powerset (G := G) (Finset.mem_powerset.mpr
        (G.subset_edgeFinset_of_mem_spanningTreeEdgeSubsetFinset hE')))
  · intro hconn
    classical
    rcases hconn.exists_isTree_le with ⟨T, hTG, hTtree⟩
    refine ⟨T.edgeFinset, ?_⟩
    rw [G.mem_spanningTreeEdgeSubsetFinset_iff_subset_edgeFinset_and_isTree]
    exact ⟨edgeFinset_mono hTG, by
      simpa [coe_edgeFinset, fromEdgeSet_edgeSet] using hTtree⟩

/-- The spanning-tree edge-subset domain is empty exactly when the host graph is disconnected. -/
theorem spanningTreeEdgeSubsetFinset_eq_empty_iff :
    G.spanningTreeEdgeSubsetFinset = ∅ ↔ ¬ G.Connected := by
  constructor
  · intro hdomain hconn
    have hnonempty := (G.spanningTreeEdgeSubsetFinset_nonempty_iff).mpr hconn
    rcases hnonempty with ⟨E', hE'⟩
    simp [hdomain] at hE'
  · intro hconn
    rw [← Finset.not_nonempty_iff_eq_empty]
    exact fun hnonempty ↦ hconn ((G.spanningTreeEdgeSubsetFinset_nonempty_iff).mp hnonempty)

/-- The spanning-tree edge-subset domain has positive cardinality exactly when the host graph is
connected. -/
theorem card_spanningTreeEdgeSubsetFinset_pos_iff :
    0 < #G.spanningTreeEdgeSubsetFinset ↔ G.Connected := by
  rw [Finset.card_pos, G.spanningTreeEdgeSubsetFinset_nonempty_iff]

/-- The spanning-tree edge-subset domain has cardinality zero exactly when the host graph is
disconnected. -/
theorem card_spanningTreeEdgeSubsetFinset_eq_zero_iff :
    #G.spanningTreeEdgeSubsetFinset = 0 ↔ ¬ G.Connected := by
  rw [Finset.card_eq_zero, G.spanningTreeEdgeSubsetFinset_eq_empty_iff]

/-- The spanning-tree edge-subset count is positive exactly when the host graph is connected. -/
theorem spanningTreeEdgeSubsetCount_pos_iff :
    0 < G.spanningTreeEdgeSubsetCount ↔ G.Connected := by
  rw [spanningTreeEdgeSubsetCount, G.card_spanningTreeEdgeSubsetFinset_pos_iff]

/-- The spanning-tree edge-subset count vanishes exactly when the host graph is disconnected. -/
theorem spanningTreeEdgeSubsetCount_eq_zero_iff :
    G.spanningTreeEdgeSubsetCount = 0 ↔ ¬ G.Connected := by
  rw [spanningTreeEdgeSubsetCount, G.card_spanningTreeEdgeSubsetFinset_eq_zero_iff]

/-- The spanning graph associated to a member of `connectedSpanningEdgeSubsetFinset` has edge finset
exactly that member. -/
theorem edgeFinset_fromEdgeSet_coe_of_mem_connectedSpanningEdgeSubsetFinset
    {E' : Finset (Sym2 V)} (hE' : E' ∈ G.connectedSpanningEdgeSubsetFinset) :
    (fromEdgeSet (E' : Set (Sym2 V))).edgeFinset = E' :=
  G.edgeFinset_fromEdgeSet_coe_of_subset_edgeFinset
    (G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset hE')

/-- A spanning-tree edge subset has the Mathlib tree edge-count normal form `#E' + 1 = #V`. -/
theorem card_add_one_of_mem_spanningTreeEdgeSubsetFinset {E' : Finset (Sym2 V)}
    (hE' : E' ∈ G.spanningTreeEdgeSubsetFinset) :
    #E' + 1 = Fintype.card V := by
  have hcard :=
    (G.isTree_fromEdgeSet_of_mem_spanningTreeEdgeSubsetFinset hE').card_edgeFinset
  rw [G.edgeFinset_fromEdgeSet_coe_of_mem_connectedSpanningEdgeSubsetFinset
    (G.mem_connectedSpanningEdgeSubsetFinset_of_mem_spanningTreeEdgeSubsetFinset hE')] at hcard
  exact hcard

/-- The spanning graph associated to a member of `connectedSpanningEdgeSubsetFinset` has edge-set
`Nat.card` equal to the cardinality of the selected edge subset. -/
theorem nat_card_edgeSet_fromEdgeSet_coe_of_mem_connectedSpanningEdgeSubsetFinset
    {E' : Finset (Sym2 V)} (hE' : E' ∈ G.connectedSpanningEdgeSubsetFinset) :
    Nat.card (fromEdgeSet (E' : Set (Sym2 V))).edgeSet = #E' := by
  have hsubset := G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset hE'
  rw [edgeSet_fromEdgeSet]
  have hdiff : ((E' : Set (Sym2 V)) \ Sym2.diagSet) = E' := by
    ext e
    constructor
    · intro he
      exact he.1
    · intro he
      exact ⟨he, by simpa using G.not_isDiag_of_mem_edgeFinset (hsubset he)⟩
  rw [hdiff]
  simp

/-- Every connected spanning edge subset has at least `#V - 1` edges, stated as
`#V ≤ #E' + 1`. -/
theorem card_vert_le_card_add_one_of_mem_connectedSpanningEdgeSubsetFinset
    {E' : Finset (Sym2 V)} (hE' : E' ∈ G.connectedSpanningEdgeSubsetFinset) :
    Fintype.card V ≤ #E' + 1 := by
  have hconn := G.connected_fromEdgeSet_of_mem_connectedSpanningEdgeSubsetFinset hE'
  have hbound := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,
    G.nat_card_edgeSet_fromEdgeSet_coe_of_mem_connectedSpanningEdgeSubsetFinset hE'] at hbound
  exact hbound

/-- Minimal-edge characterization of spanning-tree edge subsets: a connected spanning edge subset is
a tree exactly when it has `#V - 1` edges. -/
theorem mem_spanningTreeEdgeSubsetFinset_iff_mem_connectedSpanningEdgeSubsetFinset_and_card
    {E' : Finset (Sym2 V)} :
    E' ∈ G.spanningTreeEdgeSubsetFinset ↔
      E' ∈ G.connectedSpanningEdgeSubsetFinset ∧ #E' + 1 = Fintype.card V := by
  constructor
  · intro hE'
    exact ⟨G.mem_connectedSpanningEdgeSubsetFinset_of_mem_spanningTreeEdgeSubsetFinset hE',
      G.card_add_one_of_mem_spanningTreeEdgeSubsetFinset hE'⟩
  · rintro ⟨hE', hcard⟩
    rw [G.mem_spanningTreeEdgeSubsetFinset]
    refine ⟨hE', ?_⟩
    rw [isTree_iff_connected_and_card]
    exact ⟨G.connected_fromEdgeSet_of_mem_connectedSpanningEdgeSubsetFinset hE', by
      rw [G.nat_card_edgeSet_fromEdgeSet_coe_of_mem_connectedSpanningEdgeSubsetFinset hE',
        Nat.card_eq_fintype_card]
      exact hcard⟩

/-- A connected spanning edge subset with the minimum possible number of edges is a spanning-tree
edge subset. -/
theorem mem_spanningTreeEdgeSubsetFinset_of_mem_connectedSpanningEdgeSubsetFinset_of_card
    {E' : Finset (Sym2 V)}
    (hE' : E' ∈ G.connectedSpanningEdgeSubsetFinset)
    (hcard : #E' + 1 = Fintype.card V) :
    E' ∈ G.spanningTreeEdgeSubsetFinset :=
  (G.mem_spanningTreeEdgeSubsetFinset_iff_mem_connectedSpanningEdgeSubsetFinset_and_card).mpr
    ⟨hE', hcard⟩

/-- **The Ursell function vanishes on a disconnected graph.** Every spanning subgraph
`fromEdgeSet ↑E'` of a disconnected `G` is itself disconnected (connectivity is monotone under
`≤`, and `fromEdgeSet ↑E' ≤ G`), so each summand is `0`.  This is the structural fact that
confines the cluster expansion to connected clusters. -/
theorem ursellFunction_eq_zero_of_not_connected (h : ¬ G.Connected) :
    G.ursellFunction = 0 := by
  refine Finset.sum_eq_zero fun E' hE' => ?_
  have hle := fromEdgeSet_coe_le_of_mem_powerset (G := G) hE'
  exact ite_eq_right fun hconn => h (hconn.mono hle)

/-- A finite graph with nonzero Ursell function is connected. -/
theorem connected_of_ursellFunction_ne_zero (h : G.ursellFunction ≠ 0) :
    G.Connected := by
  by_contra hconn
  exact h (G.ursellFunction_eq_zero_of_not_connected hconn)

/-- The full edge set belongs to the connected-spanning edge-subset domain exactly when `G` is
connected. -/
theorem edgeFinset_mem_connectedSpanningEdgeSubsetFinset :
    G.edgeFinset ∈ G.connectedSpanningEdgeSubsetFinset ↔ G.Connected := by
  rw [mem_connectedSpanningEdgeSubsetFinset]
  constructor
  · intro h
    simpa [coe_edgeFinset, fromEdgeSet_edgeSet] using h.2
  · intro h
    exact ⟨Subset.rfl, by simpa [coe_edgeFinset, fromEdgeSet_edgeSet] using h⟩

/-- The Ursell function of the edgeless graph on a nontrivial vertex type is `0`, since the edgeless
graph is disconnected (no two distinct vertices are reachable). -/
theorem ursellFunction_bot [Nontrivial V] : (⊥ : SimpleGraph V).ursellFunction = 0 :=
  ursellFunction_eq_zero_of_not_connected ⊥ not_connected_bot

/-- The Ursell function of the edgeless graph on an empty vertex type is `0`: there is no
connected spanning graph because connected graphs are nonempty. -/
theorem ursellFunction_bot_of_isEmpty [IsEmpty V] :
    (⊥ : SimpleGraph V).ursellFunction = 0 :=
  ursellFunction_eq_zero_of_not_connected (⊥ : SimpleGraph V) (by
    rw [connected_bot_iff]
    rintro ⟨_, ⟨v⟩⟩
    exact isEmptyElim v)

/-- If the host graph is already a tree, then the only connected spanning edge subset is the full
edge set. -/
theorem connectedSpanningEdgeSubsetFinset_eq_singleton_edgeFinset_of_isTree
    (hG : G.IsTree) :
    G.connectedSpanningEdgeSubsetFinset = {G.edgeFinset} := by
  ext E'
  constructor
  · intro hE'
    rw [Finset.mem_singleton]
    have hsub := G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset hE'
    have hupper : #E' ≤ #G.edgeFinset := Finset.card_le_card hsub
    have hlower : Fintype.card V ≤ #E' + 1 :=
      G.card_vert_le_card_add_one_of_mem_connectedSpanningEdgeSubsetFinset hE'
    have hGcard : #G.edgeFinset + 1 = Fintype.card V := hG.card_edgeFinset
    have hlower' : #G.edgeFinset ≤ #E' := by
      apply Nat.succ_le_succ_iff.mp
      simpa [hGcard] using hlower
    exact Finset.eq_of_subset_of_card_le hsub hlower'
  · intro hE'
    rw [Finset.mem_singleton] at hE'
    rw [hE']
    exact (G.edgeFinset_mem_connectedSpanningEdgeSubsetFinset).mpr hG.connected

/-- If the host graph is already a tree, then its Ursell function is the single full-edge-set
summand. -/
theorem ursellFunction_eq_pow_card_edgeFinset_of_isTree (hG : G.IsTree) :
    G.ursellFunction = (-1 : ℤ) ^ #G.edgeFinset := by
  rw [G.ursellFunction_eq_sum_connectedSpanningEdgeSubsetFinset,
    G.connectedSpanningEdgeSubsetFinset_eq_singleton_edgeFinset_of_isTree hG]
  simp

/-- The Ursell function of the edgeless graph on a singleton vertex type is `1`: the empty edge
set is the unique connected spanning subgraph. -/
theorem ursellFunction_bot_of_subsingleton [Subsingleton V] [Nonempty V] :
    (⊥ : SimpleGraph V).ursellFunction = 1 := by
  rw [ursellFunction_eq_pow_card_edgeFinset_of_isTree _
    ⟨connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩, isAcyclic_bot⟩]
  rw [Finset.card_eq_zero.mpr (by ext e; simp), pow_zero]


end UrsellFunction

/-! ### Spanning trees of a subgraph -/

section SubgraphSpanningTrees

variable [Fintype V] [DecidableEq V]

/-- **Spanning trees of a subgraph are the ambient spanning trees lying inside it.**

For `H ≤ G`, `H.spanningTreeEdgeSubsetFinset = G.spanningTreeEdgeSubsetFinset.filter
(· ⊆ H.edgeFinset)`: a spanning-tree edge subset of `G` is one for `H` exactly when all of its
edges already lie in `H`, since the tree property of `fromEdgeSet E'` does not depend on the
ambient graph. -/
theorem spanningTreeEdgeSubsetFinset_eq_filter_subset_of_le
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.spanningTreeEdgeSubsetFinset =
      G.spanningTreeEdgeSubsetFinset.filter (· ⊆ H.edgeFinset) := by
  ext E'
  rw [Finset.mem_filter, mem_spanningTreeEdgeSubsetFinset_iff_subset_edgeFinset_and_isTree,
    mem_spanningTreeEdgeSubsetFinset_iff_subset_edgeFinset_and_isTree]
  constructor
  · rintro ⟨hsub, htree⟩
    exact ⟨⟨hsub.trans (edgeFinset_mono hHG), htree⟩, hsub⟩
  · rintro ⟨⟨_, htree⟩, hsub⟩
    exact ⟨hsub, htree⟩

/-- **Subgraph spanning-tree count as an indicator sum over ambient spanning trees.**

For `H ≤ G`, `H.spanningTreeEdgeSubsetCount = ∑_{T ∈ G.spanningTreeEdgeSubsetFinset}
𝟙[T ⊆ H.edgeFinset]`. With `G = ⊤`, this turns a tree count of a varying subgraph into a
fixed-domain sum over all spanning trees of the vertex set. -/
theorem spanningTreeEdgeSubsetCount_eq_sum_ite_of_le
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) :
    H.spanningTreeEdgeSubsetCount =
      ∑ E' ∈ G.spanningTreeEdgeSubsetFinset, if E' ⊆ H.edgeFinset then 1 else 0 := by
  rw [spanningTreeEdgeSubsetCount,
    spanningTreeEdgeSubsetFinset_eq_filter_subset_of_le G H hHG, Finset.card_filter]

end SubgraphSpanningTrees

/-! ### The working form: edge sets inside a vertex set -/

open Classical in
/-- The edges of `G` with both ends in `S`. -/
def edgesWithin (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter (· ∈ G.edgeSet)

/-- `IsConnectedBy S H`: any two vertices of `S` are joined by a chain of edges of `H` (the
reflexive-transitive closure of the edge relation of `H`; equivalently, reachable in
`fromEdgeSet H`, `isConnectedBy_iff_reachable`). -/
def IsConnectedBy (S : Finset V) (H : Finset (Sym2 V)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => s(a, b) ∈ H) x y

open Classical in
/-- The Ursell function of `G` on the vertex set `S`: the signed number `∑ (-1) ^ #H` of edge sets
`H` of `G` inside `S` that connect `S`. -/
def ursellOn (G : SimpleGraph V) (S : Finset V) : ℤ :=
  ∑ H ∈ (edgesWithin G S).powerset.filter (IsConnectedBy S), (-1 : ℤ) ^ H.card

local notation:max "Rch " H:max => Relation.ReflTransGen (fun a b => s(a, b) ∈ H)

theorem isConnectedBy_iff_reachable {S : Finset V} {H : Finset (Sym2 V)} :
    IsConnectedBy S H ↔ ∀ x ∈ S, ∀ y ∈ S, (fromEdgeSet (H : Set (Sym2 V))).Reachable x y := by
  classical
  simp only [IsConnectedBy, reachable_fromEdgeSet_eq_reflTransGen_toRel]
  rfl

theorem mem_edgesWithin {G : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ edgesWithin G S ↔ e ∈ G.edgeSet ∧ ∀ z ∈ e, z ∈ S := by
  classical
  simp only [edgesWithin, Finset.mem_filter, Finset.mem_sym2_iff]
  exact and_comm

theorem mk_mem_edgesWithin {G : SimpleGraph V} {S : Finset V} {a b : V} :
    s(a, b) ∈ edgesWithin G S ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  classical
  rw [mem_edgesWithin]
  simp [SimpleGraph.mem_edgeSet]

namespace UrsellDecomp

variable {H H' : Finset (Sym2 V)} {a b c : V}

theorem reach_symm (h : Rch H a b) : Rch H b a := by
  classical
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (by rwa [Sym2.eq_swap])).trans ih

theorem reach_mono (hH : H ⊆ H') (h : Rch H a b) : Rch H' a b := by
  classical
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (.single (hH hbc))

/-- A predicate closed under the edges of `H` propagates along `H`-chains. -/
theorem reach_closed {A : V → Prop} (hA : ∀ x y, s(x, y) ∈ H → A x → A y) (h : Rch H a b)
    (ha : A a) : A b := by
  classical
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hA _ _ hbc ih

open Classical in
/-- An `H`-chain from a point of an `H`-closed set only uses the edges inside that set. -/
theorem reach_filter {A : V → Prop} (hA : ∀ x y, s(x, y) ∈ H → A x → A y) (h : Rch H a b)
    (ha : A a) : Rch (H.filter (fun e => ∀ z ∈ e, A z)) a b := by
  classical
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hb : A b := reach_closed hA hab ha
    have hc : A c := hA _ _ hbc hb
    refine ih.trans (.single ?_)
    simp only [Finset.mem_filter]
    refine ⟨hbc, ?_⟩
    intro z hz
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hb
    · exact hc

end UrsellDecomp

open UrsellDecomp

/-- Signed count of the nonempty subsets of a finite set. -/
theorem sum_nonempty_powerset_neg_one_pow (s : Finset V) :
    ∑ W ∈ s.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ W.card =
      -(if s.Nonempty then 1 else 0) := by
  classical
  have h := Finset.sum_powerset_neg_one_pow_card (x := s)
  have h2 : ∑ W ∈ s.powerset, (-1 : ℤ) ^ W.card
      = (-1 : ℤ) ^ (∅ : Finset V).card +
        ∑ W ∈ s.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ W.card := by
    rw [← Finset.sum_filter_add_sum_filter_not s.powerset Finset.Nonempty]
    rw [add_comm]
    congr 1
    have : s.powerset.filter (fun W => ¬ W.Nonempty) = {∅} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    rw [this, Finset.sum_singleton]
  rw [h2] at h
  by_cases hs : s.Nonempty
  · have : s ≠ ∅ := hs.ne_empty
    simp only [this, ite_false] at h
    simp only [hs, ite_true]
    simp only [Finset.card_empty, pow_zero] at h
    linarith
  · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst this
    simp [Finset.filter_singleton]

/-! ### Decomposition along the component of `u₀` in the graph with `v` removed -/

namespace UrsellDecomp

section Decomposition

variable [DecidableEq V]

/-- The edges of `H` not touching `v`. -/
def avoiding (v : V) (H : Finset (Sym2 V)) : Finset (Sym2 V) := H.filter (fun e => v ∉ e)

open Classical in
/-- The component of `u₀` in `H` with `v` removed, inside `U`. -/
def component (v : V) (U : Finset V) (u0 : V) (H : Finset (Sym2 V)) : Finset V :=
  U.filter (fun x => Rch (avoiding v H) u0 x)

open Classical in
/-- The edges of `H` inside the component. -/
def componentEdges (v : V) (U : Finset V) (u0 : V) (H : Finset (Sym2 V)) : Finset (Sym2 V) :=
  H.filter (fun e => ∀ z ∈ e, z ∈ component v U u0 H)

/-- The neighbours of `v` in the component, through `H`. -/
def attachments (v : V) (U : Finset V) (u0 : V) (H : Finset (Sym2 V)) : Finset V :=
  (component v U u0 H).filter (fun w => s(v, w) ∈ H)

open Classical in
/-- The edges of `H` inside `v` together with the rest of `U`. -/
def restEdges (v : V) (U : Finset V) (u0 : V) (H : Finset (Sym2 V)) : Finset (Sym2 V) :=
  H.filter (fun e => ∀ z ∈ e, z ∈ insert v (U \ component v U u0 H))

/-- Reassembly of the three parts. -/
def assemble (v : V) (H1 : Finset (Sym2 V)) (W : Finset V) (Hr : Finset (Sym2 V)) :
    Finset (Sym2 V) :=
  H1 ∪ W.image (fun w => s(v, w)) ∪ Hr

variable {G : SimpleGraph V} {v : V} {U : Finset V} {u0 : V} {H : Finset (Sym2 V)}

theorem mem_component {x : V} : x ∈ component v U u0 H ↔ x ∈ U ∧ Rch (avoiding v H) u0 x := by
  classical
  simp [component]

theorem component_subset : component v U u0 H ⊆ U := fun _ hx => (mem_component.mp hx).1

theorem mem_avoiding {e : Sym2 V} : e ∈ avoiding v H ↔ e ∈ H ∧ v ∉ e := by simp [avoiding]

omit [DecidableEq V] in
/-- The ends of an edge cannot lie both in `T` and in a set disjoint from `T`. -/
theorem not_both {T R : Finset V} (hTR : Disjoint T R) (e : Sym2 V) (h1 : ∀ z ∈ e, z ∈ T)
    (h2 : ∀ z ∈ e, z ∈ R) : False := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
    exact Finset.disjoint_left.mp hTR (h1 a (Sym2.mem_mk_left a b)) (h2 a (Sym2.mem_mk_left a b))

theorem component_step (hv : v ∉ U) (hH : H ⊆ edgesWithin G (insert v U)) {a b : V}
    (hab : s(a, b) ∈ H) (ha : a ∈ component v U u0 H) (hvb : v ≠ b) :
    b ∈ component v U u0 H := by
  classical
  have hbU : b ∈ U := by
    have := (mk_mem_edgesWithin.mp (hH hab)).2.2
    rcases Finset.mem_insert.mp this with h | h
    · exact absurd h.symm hvb
    · exact h
  have hva : v ≠ a := fun h => hv (h ▸ component_subset ha)
  refine mem_component.mpr ⟨hbU, (mem_component.mp ha).2.trans (.single ?_)⟩
  refine mem_avoiding.mpr ⟨hab, ?_⟩
  rw [Sym2.mem_iff]
  rintro (h | h)
  · exact hva h
  · exact hvb h

/-- Every edge of `H` lies in the component, or joins `v` to it, or lies in the rest. -/
theorem classify (hv : v ∉ U) (hH : H ⊆ edgesWithin G (insert v U)) {e : Sym2 V} (he : e ∈ H) :
    (∀ z ∈ e, z ∈ component v U u0 H) ∨ (∃ w ∈ component v U u0 H, e = s(v, w)) ∨
      (∀ z ∈ e, z ∈ insert v (U \ component v U u0 H)) := by
  classical
  induction e using Sym2.ind with
  | _ a b =>
  obtain ⟨hab, ha, hb⟩ := mk_mem_edgesWithin.mp (hH he)
  have hne : a ≠ b := hab.ne
  by_cases hav : v = a
  · subst hav
    have hbU : b ∈ U := by
      rcases Finset.mem_insert.mp hb with h | h
      · exact absurd h.symm hne
      · exact h
    by_cases hbT : b ∈ component v U u0 H
    · exact Or.inr (Or.inl ⟨b, hbT, rfl⟩)
    · refine Or.inr (Or.inr ?_)
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hbU, hbT⟩)
  by_cases hbv : v = b
  · subst hbv
    have haU : a ∈ U := by
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd h.symm hav
      · exact h
    by_cases haT : a ∈ component v U u0 H
    · exact Or.inr (Or.inl ⟨a, haT, Sym2.eq_swap⟩)
    · refine Or.inr (Or.inr ?_)
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨haU, haT⟩)
      · exact Finset.mem_insert_self _ _
  by_cases haT : a ∈ component v U u0 H
  · refine Or.inl ?_
    have hbT : b ∈ component v U u0 H := component_step hv hH he haT hbv
    intro z hz
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact haT
    · exact hbT
  by_cases hbT : b ∈ component v U u0 H
  · exact absurd (component_step hv hH (by rwa [Sym2.eq_swap]) hbT hav) haT
  · refine Or.inr (Or.inr ?_)
    have haU : a ∈ U := by
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd h.symm hav
      · exact h
    have hbU : b ∈ U := by
      rcases Finset.mem_insert.mp hb with h | h
      · exact absurd h.symm hbv
      · exact h
    intro z hz
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨haU, haT⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hbU, hbT⟩)

theorem componentEdges_subset (hH : H ⊆ edgesWithin G (insert v U)) :
    componentEdges v U u0 H ⊆ edgesWithin G (component v U u0 H) := by
  classical
  intro e he
  rw [componentEdges, Finset.mem_filter] at he
  exact mem_edgesWithin.mpr ⟨(mem_edgesWithin.mp (hH he.1)).1, he.2⟩

theorem isConnectedBy_componentEdges (hv : v ∉ U) (hu0 : u0 ∈ U)
    (hH : H ⊆ edgesWithin G (insert v U)) :
    IsConnectedBy (component v U u0 H) (componentEdges v U u0 H) := by
  classical
  have u0T : u0 ∈ component v U u0 H := mem_component.mpr ⟨hu0, .refl⟩
  have key : ∀ z ∈ component v U u0 H, Rch (componentEdges v U u0 H) u0 z := by
    intro z hz
    have h1 := reach_filter (A := fun x => x ∈ component v U u0 H) (H := avoiding v H) ?_
      (mem_component.mp hz).2 u0T
    · refine reach_mono ?_ h1
      intro e he
      rw [Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨(mem_avoiding.mp he.1).1, he.2⟩
    · intro a b hab ha
      have hab' := mem_avoiding.mp hab
      refine component_step hv hH hab'.1 ha ?_
      intro h
      exact hab'.2 (h ▸ Sym2.mem_mk_right a b)
  intro x hx y hy
  exact (reach_symm (key x hx)).trans (key y hy)

theorem attachments_subset [DecidableRel G.Adj] (hH : H ⊆ edgesWithin G (insert v U)) :
    attachments v U u0 H ⊆ (component v U u0 H).filter (G.Adj v) := by
  classical
  intro w hw
  rw [attachments, Finset.mem_filter] at hw
  exact Finset.mem_filter.mpr ⟨hw.1, (mk_mem_edgesWithin.mp (hH hw.2)).1⟩

theorem attachments_nonempty (hv : v ∉ U) (hu0 : u0 ∈ U) (hH : H ⊆ edgesWithin G (insert v U))
    (hc : IsConnectedBy (insert v U) H) : (attachments v U u0 H).Nonempty := by
  classical
  have u0T : u0 ∈ component v U u0 H := mem_component.mpr ⟨hu0, .refl⟩
  have key : ∀ b, Rch H u0 b →
      b ∈ component v U u0 H ∨ ∃ w ∈ component v U u0 H, s(v, w) ∈ H := by
    intro b hb
    induction hb with
    | refl => exact Or.inl u0T
    | @tail b c _ hbc ih =>
      rcases ih with hbT | hw
      · by_cases hcv : v = c
        · subst hcv
          exact Or.inr ⟨b, hbT, by rwa [Sym2.eq_swap]⟩
        · exact Or.inl (component_step hv hH hbc hbT hcv)
      · exact Or.inr hw
  have := key v (hc u0 (Finset.mem_insert_of_mem hu0) v (Finset.mem_insert_self _ _))
  rcases this with hvT | ⟨w, hw, hwH⟩
  · exact absurd (component_subset hvT) hv
  · exact ⟨w, Finset.mem_filter.mpr ⟨hw, hwH⟩⟩

theorem restEdges_subset (hH : H ⊆ edgesWithin G (insert v U)) :
    restEdges v U u0 H ⊆ edgesWithin G (insert v (U \ component v U u0 H)) := by
  classical
  intro e he
  rw [restEdges, Finset.mem_filter] at he
  exact mem_edgesWithin.mpr ⟨(mem_edgesWithin.mp (hH he.1)).1, he.2⟩

theorem isConnectedBy_restEdges (hv : v ∉ U) (hH : H ⊆ edgesWithin G (insert v U))
    (hc : IsConnectedBy (insert v U) H) :
    IsConnectedBy (insert v (U \ component v U u0 H)) (restEdges v U u0 H) := by
  classical
  set T := component v U u0 H with hT
  have hRS : insert v (U \ T) ⊆ insert v U :=
    Finset.insert_subset_insert _ Finset.sdiff_subset
  have hTR : Disjoint T (insert v (U \ T)) := by
    rw [Finset.disjoint_left]
    intro x hxT hxR
    rcases Finset.mem_insert.mp hxR with h | h
    · exact hv (h ▸ component_subset hxT)
    · exact (Finset.mem_sdiff.mp h).2 hxT
  have hclosed : ∀ a b, s(a, b) ∈ restEdges v U u0 H → a ∈ insert v (U \ T) →
      b ∈ insert v (U \ T) := by
    intro a b hab _
    exact (Finset.mem_filter.mp hab).2 b (Sym2.mem_mk_right a b)
  have main : ∀ x ∈ insert v (U \ T), ∀ y, Rch H x y →
      Rch (restEdges v U u0 H) x y ∨ (y ∈ T ∧ Rch (restEdges v U u0 H) x v) := by
    intro x hx y hy
    induction hy with
    | refl => exact Or.inl .refl
    | @tail y z _ hyz ih =>
      have notboth : y ∈ T → Rch (restEdges v U u0 H) x y → False := fun hyT h =>
        Finset.disjoint_left.mp hTR hyT (reach_closed hclosed h hx)
      rcases classify hv hH hyz with hA | ⟨w, hwT, hw⟩ | hC
      · have hyT : y ∈ T := hA y (Sym2.mem_mk_left y z)
        have hzT : z ∈ T := hA z (Sym2.mem_mk_right y z)
        rcases ih with h | ⟨_, h⟩
        · exact absurd h (notboth hyT)
        · exact Or.inr ⟨hzT, h⟩
      · rcases Sym2.eq_iff.mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨hyT, _⟩
          · exact Or.inr ⟨hwT, h⟩
          · exact absurd (component_subset hyT) hv
        · rcases ih with h | ⟨_, h⟩
          · exact absurd h (notboth hwT)
          · exact Or.inl h
      · have hyz' : s(y, z) ∈ restEdges v U u0 H := Finset.mem_filter.mpr ⟨hyz, hC⟩
        have hyR : y ∈ insert v (U \ T) := hC y (Sym2.mem_mk_left y z)
        rcases ih with h | ⟨hyT, _⟩
        · exact Or.inl (h.trans (.single hyz'))
        · exact absurd hyR (fun h => Finset.disjoint_left.mp hTR hyT h)
  intro x hx y hy
  rcases main x hx y (hc x (hRS hx) y (hRS hy)) with h | ⟨hyT, _⟩
  · exact h
  · exact absurd hy (fun h => Finset.disjoint_left.mp hTR hyT h)

/-- The data of a decomposition: the component `T`, a connected spanning edge set inside it, the
attachment points `W` of `v`, and a connected spanning edge set on `v` and the rest. -/
structure IsSplit (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (U : Finset V) (u0 : V)
    (T : Finset V) (H1 : Finset (Sym2 V)) (W : Finset V) (Hr : Finset (Sym2 V)) : Prop where
  /-- The component lies in `U`. -/
  TU : T ⊆ U
  /-- The component contains `u₀`. -/
  u0T : u0 ∈ T
  /-- `H1` consists of edges of `G` inside `T`. -/
  sub1 : H1 ⊆ edgesWithin G T
  /-- `H1` connects `T`. -/
  conn1 : IsConnectedBy T H1
  /-- The attachment points are neighbours of `v` in `T`. -/
  subW : W ⊆ T.filter (G.Adj v)
  /-- `v` is attached to the component. -/
  neW : W.Nonempty
  /-- `Hr` consists of edges of `G` inside `v` and the rest. -/
  subr : Hr ⊆ edgesWithin G (insert v (U \ T))
  /-- `Hr` connects `v` and the rest. -/
  connr : IsConnectedBy (insert v (U \ T)) Hr

section Backward

variable [DecidableRel G.Adj] {T : Finset V} {H1 : Finset (Sym2 V)} {W : Finset V}
  {Hr : Finset (Sym2 V)}

theorem mem_assemble {e : Sym2 V} :
    e ∈ assemble v H1 W Hr ↔ e ∈ H1 ∨ (∃ w ∈ W, e = s(v, w)) ∨ e ∈ Hr := by
  classical
  simp only [assemble, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((h | ⟨w, hw, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨w, hw, rfl⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
    · exact Or.inr h

theorem IsSplit.vT (hv : v ∉ U) (h : IsSplit G v U u0 T H1 W Hr) : v ∉ T := fun hh =>
  hv (h.TU hh)

theorem IsSplit.disj (hv : v ∉ U) (h : IsSplit G v U u0 T H1 W Hr) :
    Disjoint T (insert v (U \ T)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxT hxR
  rcases Finset.mem_insert.mp hxR with hh | hh
  · exact hv (hh ▸ h.TU hxT)
  · exact (Finset.mem_sdiff.mp hh).2 hxT

theorem IsSplit.W_T (h : IsSplit G v U u0 T H1 W Hr) {w : V} (hw : w ∈ W) : w ∈ T :=
  (Finset.mem_filter.mp (h.subW hw)).1

theorem IsSplit.W_adj (h : IsSplit G v U u0 T H1 W Hr) {w : V} (hw : w ∈ W) : G.Adj v w :=
  (Finset.mem_filter.mp (h.subW hw)).2

theorem assemble_subset (h : IsSplit G v U u0 T H1 W Hr) :
    assemble v H1 W Hr ⊆ edgesWithin G (insert v U) := by
  classical
  intro e he
  rcases mem_assemble.mp he with h1 | ⟨w, hw, rfl⟩ | hr
  · obtain ⟨hg, hz⟩ := mem_edgesWithin.mp (h.sub1 h1)
    exact mem_edgesWithin.mpr ⟨hg, fun z hz' => Finset.mem_insert_of_mem (h.TU (hz z hz'))⟩
  · exact mk_mem_edgesWithin.mpr ⟨h.W_adj hw, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (h.TU (h.W_T hw))⟩
  · obtain ⟨hg, hz⟩ := mem_edgesWithin.mp (h.subr hr)
    refine mem_edgesWithin.mpr ⟨hg, fun z hz' => ?_⟩
    rcases Finset.mem_insert.mp (hz z hz') with rfl | hh
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hh).1

theorem isConnectedBy_assemble (h : IsSplit G v U u0 T H1 W Hr) :
    IsConnectedBy (insert v U) (assemble v H1 W Hr) := by
  classical
  have key : ∀ x ∈ insert v U, Rch (assemble v H1 W Hr) x v := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxU
    · exact .refl
    by_cases hxT : x ∈ T
    · obtain ⟨w, hw⟩ := h.neW
      have h1 : Rch H1 x w := h.conn1 x hxT w (h.W_T hw)
      refine (reach_mono ?_ h1).trans (.single ?_)
      · intro e he; exact mem_assemble.mpr (Or.inl he)
      · exact mem_assemble.mpr (Or.inr (Or.inl ⟨w, hw, Sym2.eq_swap⟩))
    · have h2 := h.connr x (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxU, hxT⟩)) v
        (Finset.mem_insert_self _ _)
      exact reach_mono (fun e he => mem_assemble.mpr (Or.inr (Or.inr he))) h2
  intro x hx y hy
  exact (key x hx).trans (reach_symm (key y hy))

theorem component_assemble (hv : v ∉ U) (h : IsSplit G v U u0 T H1 W Hr) :
    component v U u0 (assemble v H1 W Hr) = T := by
  classical
  have hdisj := h.disj hv
  ext x
  rw [mem_component]
  constructor
  · rintro ⟨hxU, hx⟩
    refine reach_closed (A := fun y => y ∈ T) ?_ hx h.u0T
    intro a b hab ha
    obtain ⟨habH, hvab⟩ := mem_avoiding.mp hab
    rcases mem_assemble.mp habH with h1 | ⟨w, hw, hew⟩ | hr
    · exact (mem_edgesWithin.mp (h.sub1 h1)).2 b (Sym2.mem_mk_right a b)
    · exact absurd (hew ▸ Sym2.mem_mk_left v w) hvab
    · exfalso
      exact Finset.disjoint_left.mp hdisj ha
        ((mem_edgesWithin.mp (h.subr hr)).2 a (Sym2.mem_mk_left a b))
  · intro hxT
    refine ⟨h.TU hxT, ?_⟩
    refine reach_mono ?_ (h.conn1 u0 h.u0T x hxT)
    intro e he
    refine mem_avoiding.mpr ⟨mem_assemble.mpr (Or.inl he), ?_⟩
    intro hve
    exact h.vT hv ((mem_edgesWithin.mp (h.sub1 he)).2 v hve)

theorem componentEdges_assemble (hv : v ∉ U) (h : IsSplit G v U u0 T H1 W Hr) :
    componentEdges v U u0 (assemble v H1 W Hr) = H1 := by
  classical
  have hdisj := h.disj hv
  ext e
  rw [componentEdges, Finset.mem_filter, component_assemble hv h]
  constructor
  · rintro ⟨he, hz⟩
    rcases mem_assemble.mp he with h1 | ⟨w, hw, rfl⟩ | hr
    · exact h1
    · exact absurd (hz v (Sym2.mem_mk_left v w)) (h.vT hv)
    · exact (not_both hdisj e hz (mem_edgesWithin.mp (h.subr hr)).2).elim
  · intro h1
    exact ⟨mem_assemble.mpr (Or.inl h1), (mem_edgesWithin.mp (h.sub1 h1)).2⟩

theorem attachments_assemble (hv : v ∉ U) (h : IsSplit G v U u0 T H1 W Hr) :
    attachments v U u0 (assemble v H1 W Hr) = W := by
  classical
  have hdisj := h.disj hv
  ext w
  rw [attachments, Finset.mem_filter, component_assemble hv h]
  constructor
  · rintro ⟨hwT, he⟩
    rcases mem_assemble.mp he with h1 | ⟨w', hw', hew⟩ | hr
    · exact absurd ((mem_edgesWithin.mp (h.sub1 h1)).2 v (Sym2.mem_mk_left v w)) (h.vT hv)
    · have := Sym2.eq_iff.mp hew
      rcases this with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw'
      · exact hw'
    · exact absurd hwT (fun hh => Finset.disjoint_left.mp hdisj hh
        ((mem_edgesWithin.mp (h.subr hr)).2 w (Sym2.mem_mk_right v w)))
  · intro hw
    exact ⟨h.W_T hw, mem_assemble.mpr (Or.inr (Or.inl ⟨w, hw, rfl⟩))⟩

theorem restEdges_assemble (hv : v ∉ U) (h : IsSplit G v U u0 T H1 W Hr) :
    restEdges v U u0 (assemble v H1 W Hr) = Hr := by
  classical
  have hdisj := h.disj hv
  ext e
  rw [restEdges, Finset.mem_filter, component_assemble hv h]
  constructor
  · rintro ⟨he, hz⟩
    rcases mem_assemble.mp he with h1 | ⟨w, hw, rfl⟩ | hr
    · exact (not_both hdisj e (mem_edgesWithin.mp (h.sub1 h1)).2 hz).elim
    · exact absurd (hz w (Sym2.mem_mk_right v w))
        (fun hh => Finset.disjoint_left.mp hdisj (h.W_T hw) hh)
    · exact hr
  · intro hr
    exact ⟨mem_assemble.mpr (Or.inr (Or.inr hr)), (mem_edgesWithin.mp (h.subr hr)).2⟩

theorem card_assemble (hv : v ∉ U) (h : IsSplit G v U u0 T H1 W Hr) :
    (assemble v H1 W Hr).card = H1.card + W.card + Hr.card := by
  classical
  have hdisj := h.disj hv
  have hinj : Function.Injective (fun w : V => s(v, w)) := fun a b hab =>
    (Sym2.congr_right.mp hab)
  have d1 : Disjoint H1 (W.image (fun w => s(v, w))) := by
    rw [Finset.disjoint_left]
    intro e he hew
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hew
    exact h.vT hv ((mem_edgesWithin.mp (h.sub1 he)).2 v (Sym2.mem_mk_left v w))
  have d2 : Disjoint (H1 ∪ W.image (fun w => s(v, w))) Hr := by
    rw [Finset.disjoint_left]
    intro e he her
    rcases Finset.mem_union.mp he with h1 | hew
    · exact not_both hdisj e (mem_edgesWithin.mp (h.sub1 h1)).2
        (mem_edgesWithin.mp (h.subr her)).2
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hew
      exact Finset.disjoint_left.mp hdisj (h.W_T hw)
        ((mem_edgesWithin.mp (h.subr her)).2 w (Sym2.mem_mk_right v w))
  rw [assemble, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
    Finset.card_image_of_injective _ hinj]

end Backward

section Forward

theorem isSplit_forward [DecidableRel G.Adj] (hv : v ∉ U) (hu0 : u0 ∈ U)
    (hH : H ⊆ edgesWithin G (insert v U))
    (hc : IsConnectedBy (insert v U) H) :
    IsSplit G v U u0 (component v U u0 H) (componentEdges v U u0 H) (attachments v U u0 H)
      (restEdges v U u0 H) where
  TU := component_subset
  u0T := mem_component.mpr ⟨hu0, .refl⟩
  sub1 := componentEdges_subset hH
  conn1 := isConnectedBy_componentEdges hv hu0 hH
  subW := attachments_subset hH
  neW := attachments_nonempty hv hu0 hH hc
  subr := restEdges_subset hH
  connr := isConnectedBy_restEdges hv hH hc

theorem assemble_forward (hv : v ∉ U) (hH : H ⊆ edgesWithin G (insert v U)) :
    assemble v (componentEdges v U u0 H) (attachments v U u0 H) (restEdges v U u0 H) = H := by
  classical
  ext e
  rw [mem_assemble]
  constructor
  · rintro (h1 | ⟨w, hw, rfl⟩ | hr)
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp hw).2
    · exact (Finset.mem_filter.mp hr).1
  · intro he
    rcases classify (u0 := u0) hv hH he with hA | ⟨w, hw, rfl⟩ | hC
    · exact Or.inl (Finset.mem_filter.mpr ⟨he, hA⟩)
    · exact Or.inr (Or.inl ⟨w, Finset.mem_filter.mpr ⟨hw, he⟩, rfl⟩)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨he, hC⟩))

end Forward

omit [DecidableEq V] in
theorem sum_mul_sum_mul_sum {α β γ : Type*} (B : Finset α) (A : Finset β) (C : Finset γ)
    (g : α → ℤ) (h : β → ℤ) (k : γ → ℤ) :
    (∑ a ∈ B, g a) * (∑ b ∈ A, h b) * (∑ c ∈ C, k c)
      = ∑ x ∈ B ×ˢ (A ×ˢ C), g x.1 * (h x.2.1 * k x.2.2) := by
  classical
  have inner : (∑ b ∈ A, h b) * (∑ c ∈ C, k c) = ∑ y ∈ A ×ˢ C, h y.1 * k y.2 := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [mul_assoc, inner, Finset.sum_mul_sum, Finset.sum_product]

end Decomposition

end UrsellDecomp

/-- **The vertex-removal recursion for the Ursell function.** For `v ∉ U` and `u₀ ∈ U`,
`φ(U ∪ {v}) = -∑_{u₀ ∈ T ⊆ U, T meets N(v)} φ(T) φ((U \ T) ∪ {v})`. -/
theorem ursellOn_insert [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    {U : Finset V} (hv : v ∉ U) {u0 : V} (hu0 : u0 ∈ U) :
    ursellOn G (insert v U) =
      ∑ T ∈ U.powerset.filter (fun T => u0 ∈ T),
        (-(if (T.filter (G.Adj v)).Nonempty then 1 else 0 : ℤ)) * ursellOn G T *
          ursellOn G (insert v (U \ T)) := by
  classical
  have hR : ∀ T ∈ U.powerset.filter (fun T => u0 ∈ T),
      (-(if (T.filter (G.Adj v)).Nonempty then 1 else 0 : ℤ)) * ursellOn G T *
          ursellOn G (insert v (U \ T)) =
        ∑ x ∈ ((T.filter (G.Adj v)).powerset.filter Finset.Nonempty) ×ˢ
            (((edgesWithin G T).powerset.filter (IsConnectedBy T)) ×ˢ
              ((edgesWithin G (insert v (U \ T))).powerset.filter
                (IsConnectedBy (insert v (U \ T))))),
          (-1 : ℤ) ^ x.1.card * ((-1 : ℤ) ^ x.2.1.card * (-1 : ℤ) ^ x.2.2.card) := by
    intro T _
    rw [← sum_mul_sum_mul_sum (g := fun W : Finset V => (-1 : ℤ) ^ W.card)
      (h := fun H : Finset (Sym2 V) => (-1 : ℤ) ^ H.card)
      (k := fun H : Finset (Sym2 V) => (-1 : ℤ) ^ H.card), sum_nonempty_powerset_neg_one_pow]
    rfl
  rw [Finset.sum_congr rfl hR, ursellOn]
  rw [Finset.sum_sigma' (s := U.powerset.filter (fun T => u0 ∈ T))
    (t := fun T => ((T.filter (G.Adj v)).powerset.filter Finset.Nonempty) ×ˢ
            (((edgesWithin G T).powerset.filter (IsConnectedBy T)) ×ˢ
              ((edgesWithin G (insert v (U \ T))).powerset.filter
                (IsConnectedBy (insert v (U \ T))))))
    (f := fun T x => (-1 : ℤ) ^ x.1.card * ((-1 : ℤ) ^ x.2.1.card * (-1 : ℤ) ^ x.2.2.card))]
  refine Finset.sum_bij'
    (fun H _ => (⟨component v U u0 H, (attachments v U u0 H,
      (componentEdges v U u0 H, restEdges v U u0 H))⟩ :
      (_ : Finset V) × (Finset V × (Finset (Sym2 V) × Finset (Sym2 V)))))
    (fun x _ => assemble v x.2.2.1 x.2.1 x.2.2.2) ?_ ?_ ?_ ?_ ?_
  · intro H hHm
    rw [Finset.mem_filter, Finset.mem_powerset] at hHm
    have ht := isSplit_forward hv hu0 hHm.1 hHm.2
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_product]
    exact ⟨⟨component_subset, ht.u0T⟩, ⟨ht.subW, ht.neW⟩, ⟨ht.sub1, ht.conn1⟩,
      ⟨ht.subr, ht.connr⟩⟩
  · rintro ⟨T, W, H1, Hr⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_product] at hx
    obtain ⟨⟨hTU, hu0T⟩, ⟨hW, hWne⟩, ⟨h1, c1⟩, ⟨hr, cr⟩⟩ := hx
    have ht : IsSplit G v U u0 T H1 W Hr := ⟨hTU, hu0T, h1, c1, hW, hWne, hr, cr⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨assemble_subset ht, isConnectedBy_assemble ht⟩
  · intro H hHm
    rw [Finset.mem_filter, Finset.mem_powerset] at hHm
    exact assemble_forward hv hHm.1
  · rintro ⟨T, W, H1, Hr⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_product] at hx
    obtain ⟨⟨hTU, hu0T⟩, ⟨hW, hWne⟩, ⟨h1, c1⟩, ⟨hr, cr⟩⟩ := hx
    have ht : IsSplit G v U u0 T H1 W Hr := ⟨hTU, hu0T, h1, c1, hW, hWne, hr, cr⟩
    simp only [component_assemble hv ht, attachments_assemble hv ht,
      componentEdges_assemble hv ht, restEdges_assemble hv ht]
  · intro H hHm
    rw [Finset.mem_filter, Finset.mem_powerset] at hHm
    have ht := isSplit_forward (u0 := u0) hv hu0 hHm.1 hHm.2
    have hcard := card_assemble hv ht
    rw [assemble_forward hv hHm.1] at hcard
    simp only [hcard, pow_add]
    ring

/-! ### Basic values and invariance -/

section Invariance

theorem edgesWithin_empty (G : SimpleGraph V) : edgesWithin G (∅ : Finset V) = ∅ := by
  classical
  ext e
  simp only [mem_edgesWithin, Finset.notMem_empty, iff_false, not_and]
  intro _ h
  induction e using Sym2.ind with
  | _ a b => exact (h a (Sym2.mem_mk_left a b)).elim

theorem edgesWithin_singleton (G : SimpleGraph V) (a : V) : edgesWithin G {a} = ∅ := by
  classical
  ext e
  simp only [mem_edgesWithin, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  intro he h
  induction e using Sym2.ind with
  | _ x y =>
    have hx := h x (Sym2.mem_mk_left x y)
    have hy := h y (Sym2.mem_mk_right x y)
    exact (G.mem_edgeSet.mp he).ne (hx.trans hy.symm)

@[simp]
theorem ursellOn_empty (G : SimpleGraph V) : ursellOn G ∅ = 1 := by
  classical
  have : (edgesWithin G (∅ : Finset V)).powerset.filter (IsConnectedBy ∅) = {∅} := by
    rw [edgesWithin_empty]
    ext H
    simp only [Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  rw [ursellOn, this]
  simp

@[simp]
theorem ursellOn_singleton (G : SimpleGraph V) (a : V) : ursellOn G {a} = 1 := by
  classical
  have : (edgesWithin G {a}).powerset.filter (IsConnectedBy {a}) = {∅} := by
    rw [edgesWithin_singleton]
    ext H
    simp only [Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, fun x hx y hy => ?_⟩
      rw [Finset.mem_singleton] at hx hy
      subst hx; subst hy; exact .refl
  rw [ursellOn, this]
  simp

/-- The Ursell function on `S` only depends on the adjacency inside `S`. -/
theorem ursellOn_congr {G G' : SimpleGraph V} {S : Finset V}
    (h : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ G'.Adj x y) : ursellOn G S = ursellOn G' S := by
  classical
  have : edgesWithin G S = edgesWithin G' S := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mk_mem_edgesWithin, mk_mem_edgesWithin]
      constructor
      · rintro ⟨hab, ha, hb⟩; exact ⟨(h a ha b hb).mp hab, ha, hb⟩
      · rintro ⟨hab, ha, hb⟩; exact ⟨(h a ha b hb).mpr hab, ha, hb⟩
  rw [ursellOn, ursellOn, this]

end Invariance

section Comap

variable {V' : Type*}

theorem edgesWithin_map (f : V' ↪ V) (G : SimpleGraph V) (S' : Finset V') :
    edgesWithin G (S'.map f) = (edgesWithin (G.comap f) S').map f.sym2Map := by
  classical
  ext e
  rw [Finset.mem_map]
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy, hx, hy⟩ := mk_mem_edgesWithin.mp he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact ⟨s(a, b), mk_mem_edgesWithin.mpr ⟨by simpa using hxy, ha, hb⟩, rfl⟩
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := mk_mem_edgesWithin.mp he'
      exact mk_mem_edgesWithin.mpr ⟨by simpa using hab, Finset.mem_map_of_mem _ ha,
        Finset.mem_map_of_mem _ hb⟩

theorem reach_map_iff (f : V' ↪ V) (H' : Finset (Sym2 V')) (a b : V') :
    Rch (H'.map f.sym2Map) (f a) (f b) ↔ Rch H' a b := by
  classical
  constructor
  · intro h
    have key : ∀ y, Rch (H'.map f.sym2Map) (f a) y → ∃ b, y = f b ∧ Rch H' a b := by
      intro y hy
      induction hy with
      | refl => exact ⟨a, rfl, .refl⟩
      | @tail y z _ hyz ih =>
        obtain ⟨b, rfl, hb⟩ := ih
        obtain ⟨e', he', hee⟩ := Finset.mem_map.mp hyz
        induction e' using Sym2.ind with
        | _ p q =>
          rw [Function.Embedding.sym2Map_apply, Sym2.map_mk] at hee
          rcases Sym2.eq_iff.mp hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := f.injective h1
            subst this
            exact ⟨q, h2.symm, hb.trans (.single he')⟩
          · have := f.injective h2
            subst this
            exact ⟨p, h1.symm, hb.trans (.single (by rwa [Sym2.eq_swap]))⟩
    obtain ⟨b', hb', hr⟩ := key _ h
    rw [f.injective hb']
    exact hr
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      exact ih.trans (.single (Finset.mem_map.mpr ⟨_, hbc, rfl⟩))

/-- Invariance of the Ursell function under embeddings of the vertex type. -/
theorem ursellOn_comap (f : V' ↪ V) (G : SimpleGraph V) (S' : Finset V') :
    ursellOn (G.comap f) S' = ursellOn G (S'.map f) := by
  classical
  rw [ursellOn, ursellOn, edgesWithin_map]
  refine Finset.sum_nbij (fun H => H.map f.sym2Map) ?_ ?_ ?_ ?_
  · intro H hH
    rw [Finset.mem_filter, Finset.mem_powerset] at hH ⊢
    refine ⟨Finset.map_subset_map.mpr hH.1, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact (reach_map_iff f H a b).mpr (hH.2 a ha b hb)
  · intro H _ K _ hHK
    exact Finset.map_injective _ hHK
  · intro K hK
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hK
    refine ⟨(edgesWithin (G.comap f) S').filter (fun e => f.sym2Map e ∈ K), ?_, ?_⟩
    · have hmap : ((edgesWithin (G.comap f) S').filter
          (fun e => f.sym2Map e ∈ K)).map f.sym2Map = K := by
        ext x
        rw [Finset.mem_map]
        constructor
        · rintro ⟨e, he, rfl⟩
          exact (Finset.mem_filter.mp he).2
        · intro hx
          obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp (hK.1 hx)
          exact ⟨e, Finset.mem_filter.mpr ⟨he, hx⟩, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro a ha b hb
      rw [← reach_map_iff f, hmap]
      exact hK.2 _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb)
    · ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact (Finset.mem_filter.mp he).2
      · intro hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp (hK.1 hx)
        exact ⟨e, Finset.mem_filter.mpr ⟨he, hx⟩, rfl⟩
  · intro H _
    rw [Finset.card_map]

end Comap

/-! ### The sign and the bridge to `ursellFunction` -/

/-- **The sign of the Ursell function**: `0 ≤ (-1) ^ n * φ(S)` whenever `#S = n + 1`. -/
theorem neg_one_pow_mul_ursellOn_nonneg (G : SimpleGraph V) :
    ∀ (n : ℕ) (S : Finset V), S.card = n + 1 → 0 ≤ (-1 : ℤ) ^ n * ursellOn G S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    set U := S.erase v with hU
    have hvU : v ∉ U := Finset.notMem_erase v S
    have hSU : insert v U = S := Finset.insert_erase hv
    have hUc : U.card = n := by
      rw [hU, Finset.card_erase_of_mem hv]; omega
    rw [← hSU]
    rcases U.eq_empty_or_nonempty with hUe | ⟨u0, hu0⟩
    · rw [hUe]
      have : n = 0 := by rw [← hUc, hUe]; rfl
      subst this
      simp
    · rw [ursellOn_insert G hvU hu0, Finset.mul_sum]
      refine Finset.sum_nonneg (fun T hT => ?_)
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      obtain ⟨hTU, hu0T⟩ := hT
      have hTc : 1 ≤ T.card := Finset.card_pos.mpr ⟨u0, hu0T⟩
      have hTc' : T.card ≤ n := hUc ▸ Finset.card_le_card hTU
      have hRc : (U \ T).card = n - T.card := by
        rw [Finset.card_sdiff_of_subset hTU, hUc]
      obtain ⟨t, ht⟩ : ∃ t, T.card = t + 1 := ⟨T.card - 1, by omega⟩
      have hT0 := ih t (by omega) T ht
      have hR0 := ih (n - T.card) (by omega) (insert v (U \ T)) (by
        rw [Finset.card_insert_of_notMem (fun h => hvU (Finset.sdiff_subset h)), hRc])
      have hsign : (-1 : ℤ) ^ n = (-1) ^ (t + 1) * (-1) ^ (n - T.card) := by
        rw [← pow_add]; congr 1; omega
      have : (-1 : ℤ) ^ n * ((-(if (T.filter (G.Adj v)).Nonempty then 1 else 0 : ℤ)) *
          ursellOn G T * ursellOn G (insert v (U \ T))) =
          (if (T.filter (G.Adj v)).Nonempty then 1 else 0 : ℤ) *
            (-((-1) ^ (t + 1) * ursellOn G T)) *
              ((-1) ^ (n - T.card) * ursellOn G (insert v (U \ T))) := by
        rw [hsign]; ring
      rw [this]
      have h1 : 0 ≤ (if (T.filter (G.Adj v)).Nonempty then 1 else 0 : ℤ) := by
        split_ifs <;> norm_num
      have h2 : -((-1 : ℤ) ^ (t + 1) * ursellOn G T) = (-1) ^ t * ursellOn G T := by
        rw [pow_succ]; ring
      rw [h2]
      exact mul_nonneg (mul_nonneg h1 hT0) hR0

/-- On a nonempty finite type the working form at `univ` is the Ursell function of the graph. -/
theorem ursellOn_univ [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ursellOn G Finset.univ = G.ursellFunction := by
  classical
  have hE : edgesWithin G Finset.univ = G.edgeFinset := by
    ext e
    simp [mem_edgesWithin]
  rw [ursellOn, ursellFunction, hE, Finset.sum_filter]
  refine Finset.sum_congr rfl fun E' _ => ?_
  have : IsConnectedBy Finset.univ E' ↔ (fromEdgeSet (E' : Set (Sym2 V))).Connected := by
    rw [isConnectedBy_iff_reachable, connected_iff]
    simp [Preconnected, ‹Nonempty V›]
  exact if_congr this rfl rfl

open Classical in
/-- **The working form is the Ursell function of the induced graph**: on a nonempty finite vertex
set, `G.ursellOn S = (G.induce S).ursellFunction`. -/
theorem ursellOn_eq_ursellFunction_induce (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) :
    ursellOn G S = (G.induce (S : Set V)).ursellFunction := by
  have : Nonempty (S : Set V) := hS.coe_sort
  rw [← ursellOn_univ, induce, ursellOn_comap]
  congr 1
  ext x
  simp

end SimpleGraph
