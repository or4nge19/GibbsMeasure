/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Ursell
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Interval

/-!
# Penrose's tree-graph inequality for the Ursell function

**Penrose's inequality**: for every finite graph `G`,
`|G.ursellFunction| ≤ G.spanningTreeSubgraphCount`
(`SimpleGraph.abs_ursellFunction_le_spanningTreeSubgraphCount`, and
`abs_ursellFunction_le_spanningTreeEdgeSubsetCount` for the edge-set count). It controls the
coefficients of `log Ξ` by a spanning-tree count rather than the much larger count of connected
spanning subgraphs; on the incompatibility graph of a cluster it is
`SimpleGraph.abs_clusterCoeff_le_spanningTreeEdgeSubsetCount`.

## Proof (Penrose's canonical tree and external activity)

Fix a linear order on the edges. For a connected spanning edge set `C` let `T(C) ⊆ C` be its
**Kruskal-canonical spanning tree** (`SimpleGraph.canonicalTreeEdges`: keep an edge iff it lowers
the number of components of the smaller edges of `C`). The connected spanning edge sets with a
fixed canonical tree `T` are exactly the interval `Finset.Icc T (T ∪ Ext(T))`, where `Ext(T)` is
the set of **externally active** edges of `T` (`SimpleGraph.externalActiveEdges`;
`SimpleGraph.canonicalTreeEdges_fiber_eq_Icc_externalActiveEdges`). Hence each fiber sum
collapses (`Finset.sum_Icc_neg_one_pow_card`),
`∑_{T(C) = T} (-1) ^ #C = (-1) ^ #T · ⟦Ext(T) = ∅⟧`, so `ursellFunction G` is a signed count of
the spanning trees without externally active edge
(`SimpleGraph.abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset_of_intervalPartition`).

## Provenance

Ported from ManyBody `ManyBody/ToMathlib/Combinatorics/SimpleGraph/Penrose.lean` at `1a9977c0`
(module patch `99c9a1fe`), on the Ursell function of
`GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Ursell`. The origin's interval of edge sets
`Finset.intervalSubsets t u` is Mathlib's `Finset.Icc t u` (with `Finset.mem_Icc` and
`Finset.Icc_eq_image_powerset`), and its alternating sum
`Finset.penrose_sum_powerset_neg_one_pow_card` is Mathlib's `Finset.sum_powerset_neg_one_pow_card`.
Renamings: `penrose_sum_powerset_neg_one_pow_card_union` ↦
`Finset.sum_powerset_neg_one_pow_card_union`, `penrose_sum_intervalSubsets_neg_one_pow_card` ↦
`Finset.sum_Icc_neg_one_pow_card`, `intervalSubsets` ↦ `Icc` in the names of the fiber lemmas, and
`card_connectedComponent_fromEdgeSet_eq_card_connectedComponent_fromEdgeSet_insert_add_one_of_lt`
↦ `card_connectedComponent_fromEdgeSet_eq_insert_add_one_of_lt`.

## References

* O. Penrose, *Convergence of fugacity expansions for classical systems*, in Statistical
  Mechanics: Foundations and Applications (1967).
* D. C. Brydges, *A short course on cluster expansions*, Les Houches 1984, §3.

## Tags

Penrose inequality, tree-graph inequality, Ursell function, cluster expansion, spanning tree
-/

@[expose] public section

open Finset

namespace Finset

variable {ι : Type*} [DecidableEq ι]

/-- **Fiber form of the alternating powerset sum.** For a base set `t` disjoint from `a`,
`∑_{s ⊆ a} (-1) ^ #(t ∪ s) = (-1) ^ #t · ⟦a = ∅⟧`: the shape of a Penrose fiber sum, `t` a
canonical spanning tree and `a` its externally active edges. -/
theorem sum_powerset_neg_one_pow_card_union {t a : Finset ι} (hd : Disjoint t a) :
    ∑ s ∈ a.powerset, (-1 : ℤ) ^ (t ∪ s).card =
      (-1 : ℤ) ^ t.card * if a = ∅ then 1 else 0 := by
  rw [← sum_powerset_neg_one_pow_card (x := a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powerset] at hs
  rw [Finset.card_union_of_disjoint (hd.mono_right hs), pow_add]

/-- **Interval form of the Penrose fiber cancellation.** If `t ⊆ u`, the alternating sum over the
interval `t ⊆ c ⊆ u` is `∑_{c ∈ Icc t u} (-1) ^ #c = (-1) ^ #t · ⟦u \ t = ∅⟧`. -/
theorem sum_Icc_neg_one_pow_card {t u : Finset ι} (htu : t ⊆ u) :
    ∑ c ∈ Icc t u, (-1 : ℤ) ^ c.card =
      (-1 : ℤ) ^ t.card * if u \ t = ∅ then 1 else 0 := by
  rw [Icc_eq_image_powerset htu]
  have hdisj : Disjoint t (u \ t) := by
    rw [Finset.disjoint_left]
    intro x hxt hxu
    exact (Finset.mem_sdiff.mp hxu).2 hxt
  rw [Finset.sum_image]
  · exact sum_powerset_neg_one_pow_card_union hdisj
  · intro a ha b hb hab
    have ha' : a ∈ (u \ t).powerset := ha
    have hb' : b ∈ (u \ t).powerset := hb
    rw [Finset.mem_powerset] at ha' hb'
    have hda : Disjoint t a := hdisj.mono_right ha'
    have hdb : Disjoint t b := hdisj.mono_right hb'
    have hsdiff := congrArg (fun c : Finset ι => c \ t) hab
    change (t ∪ a) \ t = (t ∪ b) \ t at hsdiff
    rwa [Finset.union_sdiff_cancel_left hda, Finset.union_sdiff_cancel_left hdb] at hsdiff

end Finset


namespace Finset

variable {α : Type*} [LinearOrder α] [DecidableEq α] {s : Finset α} {a : α}

/-- In a linearly ordered finite set, the closed prefix at a member `a` is obtained by inserting
`a` into the open prefix below `a`. -/
theorem filter_le_eq_insert_filter_lt_of_mem (ha : a ∈ s) :
    s.filter (· ≤ a) = insert a (s.filter (· < a)) := by
  ext x
  by_cases hxs : x ∈ s
  · by_cases hxa : x = a
    · simp [hxa, ha]
    · simp [hxs, hxa, lt_iff_le_and_ne]
  · have hxa : x ≠ a := fun h => hxs (h.symm ▸ ha)
    simp [hxs, hxa]

omit [LinearOrder α] in
/-- Explicit-order version of `filter_le_eq_insert_filter_lt_of_mem`.  This avoids accidental use
of an ambient order instance when a construction carries its own fixed ordering. -/
theorem filter_order_le_eq_insert_filter_order_lt_of_mem
    (order : LinearOrder α) (ha : a ∈ s) :
    s.filter (fun x => order.le x a) = insert a (s.filter fun x => order.lt x a) := by
  let : LinearOrder α := order
  exact filter_le_eq_insert_filter_lt_of_mem ha

end Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Penrose / tree-graph bound, reduced to the canonical-tree interval partition.**

Suppose a canonical-tree map `cct` sends every connected spanning edge subset of `G` to a spanning
tree of `G`, and the fiber of `cct` over each tree `T` is exactly the interval of edge subsets
between `T` and `T ∪ act T` (`act T` the externally active edges of `T`, disjoint from `T`).  Then
`|ursellFunction G| ≤ #G.spanningTreeEdgeSubsetFinset`.

This is the **algebraic half** of the Penrose tree-graph inequality: partitioning the connected
spanning subgraphs by their canonical tree and applying the fiber sign-collapse
`Finset.sum_Icc_neg_one_pow_card`
(`∑_{T ⊆ C ⊆ T ∪ act T} (-1)^|C| = (-1)^|T| · ⟦act T = ∅⟧`) yields
`ursellFunction G = ∑_T (-1)^|T| · ⟦act T = ∅⟧`, a signed count of trees with no active edge, whose
magnitude is at most the spanning-tree count.  This is the source of the *sharp* spanning-tree bound
(rather than the connected-subgraph bound).

The Kruskal-canonical spanning tree and its external activity discharge the hypotheses
(`abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset`). -/
theorem abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset_of_intervalPartition
    {cct act : Finset (Sym2 V) → Finset (Sym2 V)}
    (hmaps : ∀ C ∈ G.connectedSpanningEdgeSubsetFinset, cct C ∈ G.spanningTreeEdgeSubsetFinset)
    (hfib : ∀ T ∈ G.spanningTreeEdgeSubsetFinset,
        G.connectedSpanningEdgeSubsetFinset.filter (fun C => cct C = T)
          = Finset.Icc T (T ∪ act T))
    (hdisj : ∀ T ∈ G.spanningTreeEdgeSubsetFinset, Disjoint T (act T)) :
    |G.ursellFunction| ≤ (G.spanningTreeEdgeSubsetFinset.card : ℤ) := by
  have key : G.ursellFunction
      = ∑ T ∈ G.spanningTreeEdgeSubsetFinset,
          (-1 : ℤ) ^ T.card * if act T = ∅ then 1 else 0 := by
    rw [G.ursellFunction_eq_sum_connectedSpanningEdgeSubsetFinset,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hfib T hT, Finset.sum_Icc_neg_one_pow_card Finset.subset_union_left,
      Finset.union_sdiff_cancel_left (hdisj T hT)]
  rw [key]
  calc |∑ T ∈ G.spanningTreeEdgeSubsetFinset, (-1 : ℤ) ^ T.card * if act T = ∅ then 1 else 0|
      ≤ ∑ T ∈ G.spanningTreeEdgeSubsetFinset,
          |(-1 : ℤ) ^ T.card * if act T = ∅ then 1 else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ G.spanningTreeEdgeSubsetFinset, (1 : ℤ) :=
        Finset.sum_le_sum fun T _ => by split_ifs <;> simp
    _ = (G.spanningTreeEdgeSubsetFinset.card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### The Kruskal-canonical spanning tree

The canonical spanning tree of a connected edge set is built by Kruskal's greedy rule under a
fixed edge order. Its correctness rests on the telescoping `#(canonical tree) = #V - #(components)`,
whose foundation is the monotonicity of the component count under edge addition. -/

/-- **The connected-component count is antitone under edge addition.** A larger graph has no more
connected components, since the component map induced by `G ≤ H` is surjective. -/
theorem card_connectedComponent_le_of_le {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : G ≤ H) :
    Fintype.card H.ConnectedComponent ≤ Fintype.card G.ConnectedComponent :=
  Fintype.card_le_of_surjective _ (ConnectedComponent.surjective_map_ofLE hle)

omit [Fintype V] [DecidableEq V] in
/-- Reachability after adjoining one edge.  A walk in `G ⊔ edge a b` either was already a walk in
`G`, or it crosses the new edge once, after which the `G`-parts lie on the two sides of that edge.

This is the graph-theoretic foundation for the fact that adding one edge can merge at most two
connected components. -/
theorem reachable_sup_edge_iff {G : SimpleGraph V} (a b u v : V) :
    (G ⊔ edge a b).Reachable u v ↔
      G.Reachable u v ∨
        (G.Reachable u a ∧ G.Reachable b v) ∨
          (G.Reachable u b ∧ G.Reachable a v) := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl =>
        exact Or.inl Reachable.rfl
    | tail hprefix hstep ih =>
        rcases (show G.Adj _ _ ∨ (edge a b).Adj _ _ from by simpa using hstep) with hG | hedge
        · have hGstep := hG.reachable
          rcases ih with h | h | h
          · exact Or.inl (h.trans hGstep)
          · exact Or.inr (Or.inl ⟨h.1, h.2.trans hGstep⟩)
          · exact Or.inr (Or.inr ⟨h.1, h.2.trans hGstep⟩)
        · rw [edge_adj] at hedge
          rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ih with h | h | h
            · exact Or.inr (Or.inl ⟨h, Reachable.rfl⟩)
            · exact Or.inr (Or.inl ⟨h.1, Reachable.rfl⟩)
            · exact Or.inl h.1
          · rcases ih with h | h | h
            · exact Or.inr (Or.inr ⟨h, Reachable.rfl⟩)
            · exact Or.inl h.1
            · exact Or.inr (Or.inr ⟨h.1, Reachable.rfl⟩)
  · rintro (h | h | h)
    · exact h.mono le_sup_left
    · by_cases hab : a = b
      · rw [hab] at h
        exact (h.1.trans h.2).mono le_sup_left
      · have hedge : (G ⊔ edge a b).Adj a b := by
          exact (le_sup_right : edge a b ≤ G ⊔ edge a b)
            ((edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
        exact (h.1.mono le_sup_left).trans (hedge.reachable.trans (h.2.mono le_sup_left))
    · by_cases hab : a = b
      · rw [hab] at h
        exact (h.1.trans h.2).mono le_sup_left
      · have hedge : (G ⊔ edge a b).Adj b a := by
          exact (le_sup_right : edge a b ≤ G ⊔ edge a b)
            ((edge_adj a b b a).mpr ⟨Or.inr ⟨rfl, rfl⟩, fun hba => hab hba.symm⟩)
        exact (h.1.mono le_sup_left).trans (hedge.reachable.trans (h.2.mono le_sup_left))

/-- The injection behind the one-edge component-drop estimate.  The component of `b` is sent to an
extra point; every other old component is sent to its component after adjoining the edge `a b`. -/
def connectedComponentEmbeddingSupEdge (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    G.ConnectedComponent ↪ (G ⊔ edge a b).ConnectedComponent ⊕ Unit where
  toFun :=
    ConnectedComponent.lift
      (fun v =>
        if G.Reachable v b then
          Sum.inr ()
        else
          Sum.inl ((G ⊔ edge a b).connectedComponentMk v))
      (fun v w p _ => by
        have hp : G.Reachable v w := p.reachable
        by_cases hv : G.Reachable v b
        · have hw : G.Reachable w b := hp.symm.trans hv
          simp [hv, hw]
        · have hw : ¬G.Reachable w b := fun hw => hv (hp.trans hw)
          simp [hv, hw, ConnectedComponent.sound (hp.mono le_sup_left)])
  inj' := by
    intro c d hcd
    refine ConnectedComponent.ind₂ (fun v w hcd => ?_) c d hcd
    simp only [ConnectedComponent.lift_mk] at hcd
    simp only [ConnectedComponent.eq]
    by_cases hv : G.Reachable v b
    · by_cases hw : G.Reachable w b
      · exact hv.trans hw.symm
      · simp [hv, hw] at hcd
    · by_cases hw : G.Reachable w b
      · simp [hv, hw] at hcd
      · have hnew :
            (G ⊔ edge a b).connectedComponentMk v =
              (G ⊔ edge a b).connectedComponentMk w := by
          simpa [hv, hw] using hcd
        have hreach := ConnectedComponent.exact hnew
        rcases (reachable_sup_edge_iff (G := G) a b v w).mp hreach with hG | hcross | hcross
        · exact hG
        · exact False.elim (hw hcross.2.symm)
        · exact False.elim (hv hcross.1)

/-- Adding one edge drops the number of connected components by at most one. -/
theorem card_connectedComponent_le_card_connectedComponent_sup_edge_add_one
    {G : SimpleGraph V} [DecidableRel G.Adj] (a b : V) :
    Fintype.card G.ConnectedComponent ≤
      Fintype.card (G ⊔ edge a b).ConnectedComponent + 1 := by
  simpa using Fintype.card_le_of_injective
    (connectedComponentEmbeddingSupEdge (V := V) G a b)
    (connectedComponentEmbeddingSupEdge (V := V) G a b).injective

/-- Finite edge-set form of the one-edge component-drop estimate.  This is the version used by
the Kruskal prefix induction: passing from an edge set `E` to `insert e E` can reduce the component
count of `fromEdgeSet E` by at most one. -/
theorem card_connectedComponent_fromEdgeSet_le_card_connectedComponent_fromEdgeSet_insert_add_one
    (E : Finset (Sym2 V)) (e : Sym2 V) :
    Fintype.card (fromEdgeSet (↑E : Set (Sym2 V))).ConnectedComponent ≤
      Fintype.card (fromEdgeSet (↑(insert e E) : Set (Sym2 V))).ConnectedComponent + 1 := by
  induction e using Sym2.ind with
  | h a b =>
      have hdrop :=
        card_connectedComponent_le_card_connectedComponent_sup_edge_add_one
          (G := fromEdgeSet (↑E : Set (Sym2 V))) a b
      have hgraph :
          fromEdgeSet (insert s(a, b) (↑E : Set (Sym2 V))) =
            fromEdgeSet (↑E : Set (Sym2 V)) ⊔ edge a b := by
        calc
          fromEdgeSet (insert s(a, b) (↑E : Set (Sym2 V)))
              = fromEdgeSet ({s(a, b)} ∪ (↑E : Set (Sym2 V))) := by
                  rw [Set.insert_eq]
          _ = fromEdgeSet {s(a, b)} ⊔ fromEdgeSet (↑E : Set (Sym2 V)) := by
                rw [fromEdgeSet_union]
          _ = fromEdgeSet (↑E : Set (Sym2 V)) ⊔ edge a b := by
                rw [edge, sup_comm]
      simpa [hgraph] using hdrop

/-- Edge insertion is antitone on connected-component counts. -/
theorem card_connectedComponent_fromEdgeSet_insert_le_card_connectedComponent_fromEdgeSet
    (E : Finset (Sym2 V)) (e : Sym2 V) :
    Fintype.card (fromEdgeSet (↑(insert e E) : Set (Sym2 V))).ConnectedComponent ≤
      Fintype.card (fromEdgeSet (↑E : Set (Sym2 V))).ConnectedComponent :=
  card_connectedComponent_le_of_le <| fromEdgeSet_mono <| by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)

/-- If the endpoints of an inserted edge are already reachable, inserting the edge preserves the
number of connected components. -/
theorem card_connectedComponent_fromEdgeSet_insert_eq_of_reachable
    {E : Finset (Sym2 V)} {a b : V}
    (hab : (fromEdgeSet (↑E : Set (Sym2 V))).Reachable a b) :
    Fintype.card (fromEdgeSet (↑(insert s(a, b) E) : Set (Sym2 V))).ConnectedComponent =
      Fintype.card (fromEdgeSet (↑E : Set (Sym2 V))).ConnectedComponent := by
  let G₀ : SimpleGraph V := fromEdgeSet (↑E : Set (Sym2 V))
  let G₁ : SimpleGraph V := fromEdgeSet (↑(insert s(a, b) E) : Set (Sym2 V))
  have hgraph :
      fromEdgeSet (insert s(a, b) (↑E : Set (Sym2 V))) =
        fromEdgeSet (↑E : Set (Sym2 V)) ⊔ edge a b := by
    calc
      fromEdgeSet (insert s(a, b) (↑E : Set (Sym2 V)))
          = fromEdgeSet ({s(a, b)} ∪ (↑E : Set (Sym2 V))) := by
              rw [Set.insert_eq]
      _ = fromEdgeSet {s(a, b)} ⊔ fromEdgeSet (↑E : Set (Sym2 V)) := by
            rw [fromEdgeSet_union]
      _ = fromEdgeSet (↑E : Set (Sym2 V)) ⊔ edge a b := by
            rw [edge, sup_comm]
  have hreach : ∀ u v : V, G₁.Reachable u v ↔ G₀.Reachable u v := by
    intro u v
    dsimp [G₀, G₁]
    rw [Finset.coe_insert, hgraph]
    constructor
    · intro huv
      rcases (reachable_sup_edge_iff (G := fromEdgeSet (↑E : Set (Sym2 V))) a b u v).mp
          huv with hE | hcross | hcross
      · exact hE
      · exact hcross.1.trans (hab.trans hcross.2)
      · exact hcross.1.trans (hab.symm.trans hcross.2)
    · exact Reachable.mono le_sup_left
  have hle : G₀ ≤ G₁ := by
    dsimp [G₀, G₁]
    exact fromEdgeSet_mono <| by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)
  let componentMap : G₀.ConnectedComponent → G₁.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE hle)
  have hsurj : Function.Surjective componentMap :=
    ConnectedComponent.surjective_map_ofLE hle
  have hinj : Function.Injective componentMap := by
    intro c d hcd
    refine ConnectedComponent.ind₂ (fun u v hcd => ?_) c d hcd
    dsimp [componentMap] at hcd
    exact ConnectedComponent.sound ((hreach u v).mp (ConnectedComponent.exact hcd))
  dsimp [G₀, G₁] at componentMap
  exact (Fintype.card_congr (Equiv.ofBijective componentMap ⟨hinj, hsurj⟩)).symm

/-- If inserting one edge strictly drops the component count, the drop is exactly one. -/
theorem card_connectedComponent_fromEdgeSet_eq_insert_add_one_of_lt
    {E : Finset (Sym2 V)} {e : Sym2 V}
    (hdrop : Fintype.card (fromEdgeSet (↑(insert e E) : Set (Sym2 V))).ConnectedComponent <
      Fintype.card (fromEdgeSet (↑E : Set (Sym2 V))).ConnectedComponent) :
    Fintype.card (fromEdgeSet (↑E : Set (Sym2 V))).ConnectedComponent =
      Fintype.card (fromEdgeSet (↑(insert e E) : Set (Sym2 V))).ConnectedComponent + 1 :=
  le_antisymm
    (card_connectedComponent_fromEdgeSet_le_card_connectedComponent_fromEdgeSet_insert_add_one E e)
    (Nat.succ_le_of_lt hdrop)

/-- If inserting an edge leaves the component count unchanged, it leaves reachability unchanged. -/
theorem reachable_fromEdgeSet_insert_iff_of_card_connectedComponent_eq
    {E : Finset (Sym2 V)} {e : Sym2 V}
    (hcard :
      Fintype.card (fromEdgeSet (↑(insert e E) : Set (Sym2 V))).ConnectedComponent =
        Fintype.card (fromEdgeSet (↑E : Set (Sym2 V))).ConnectedComponent)
    (u v : V) :
    (fromEdgeSet (↑(insert e E) : Set (Sym2 V))).Reachable u v ↔
      (fromEdgeSet (↑E : Set (Sym2 V))).Reachable u v := by
  let G₀ : SimpleGraph V := fromEdgeSet (↑E : Set (Sym2 V))
  let G₁ : SimpleGraph V := fromEdgeSet (↑(insert e E) : Set (Sym2 V))
  have hle : G₀ ≤ G₁ := by
    dsimp [G₀, G₁]
    exact fromEdgeSet_mono <| by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)
  let componentMap : G₀.ConnectedComponent → G₁.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE hle)
  have hsurj : Function.Surjective componentMap :=
    ConnectedComponent.surjective_map_ofLE hle
  have hinj : Function.Injective componentMap := by
    by_contra hnot
    have hlt := Fintype.card_lt_of_surjective_not_injective componentMap hsurj hnot
    dsimp [componentMap, G₀, G₁] at hlt hcard
    omega
  constructor
  · intro huv
    have hcomp :
        componentMap (G₀.connectedComponentMk u) = componentMap (G₀.connectedComponentMk v) := by
      dsimp [componentMap]
      simpa using (ConnectedComponent.sound huv :
        G₁.connectedComponentMk u = G₁.connectedComponentMk v)
    exact ConnectedComponent.exact (hinj hcomp)
  · exact Reachable.mono hle

omit [Fintype V] in
/-- Inserting the same edge preserves an existing reachability equivalence between two edge sets. -/
theorem reachable_fromEdgeSet_insert_congr
    {E F : Finset (Sym2 V)} {e : Sym2 V}
    (hEF : ∀ u v : V,
      (fromEdgeSet (↑E : Set (Sym2 V))).Reachable u v ↔
        (fromEdgeSet (↑F : Set (Sym2 V))).Reachable u v)
    (u v : V) :
    (fromEdgeSet (↑(insert e E) : Set (Sym2 V))).Reachable u v ↔
      (fromEdgeSet (↑(insert e F) : Set (Sym2 V))).Reachable u v := by
  induction e using Sym2.ind with
  | h a b =>
      have hgraphE :
          fromEdgeSet (insert s(a, b) (↑E : Set (Sym2 V))) =
            fromEdgeSet (↑E : Set (Sym2 V)) ⊔ edge a b := by
        calc
          fromEdgeSet (insert s(a, b) (↑E : Set (Sym2 V)))
              = fromEdgeSet ({s(a, b)} ∪ (↑E : Set (Sym2 V))) := by
                  rw [Set.insert_eq]
          _ = fromEdgeSet {s(a, b)} ⊔ fromEdgeSet (↑E : Set (Sym2 V)) := by
                rw [fromEdgeSet_union]
          _ = fromEdgeSet (↑E : Set (Sym2 V)) ⊔ edge a b := by
                rw [edge, sup_comm]
      have hgraphF :
          fromEdgeSet (insert s(a, b) (↑F : Set (Sym2 V))) =
            fromEdgeSet (↑F : Set (Sym2 V)) ⊔ edge a b := by
        calc
          fromEdgeSet (insert s(a, b) (↑F : Set (Sym2 V)))
              = fromEdgeSet ({s(a, b)} ∪ (↑F : Set (Sym2 V))) := by
                  rw [Set.insert_eq]
          _ = fromEdgeSet {s(a, b)} ⊔ fromEdgeSet (↑F : Set (Sym2 V)) := by
                rw [fromEdgeSet_union]
          _ = fromEdgeSet (↑F : Set (Sym2 V)) ⊔ edge a b := by
                rw [edge, sup_comm]
      rw [Finset.coe_insert, Finset.coe_insert, hgraphE, hgraphF]
      constructor
      · intro huv
        rcases (reachable_sup_edge_iff (G := fromEdgeSet (↑E : Set (Sym2 V))) a b u v).mp huv with
          h | h | h
        · exact (reachable_sup_edge_iff (G := fromEdgeSet (↑F : Set (Sym2 V))) a b u v).mpr
            (Or.inl ((hEF u v).mp h))
        · exact (reachable_sup_edge_iff (G := fromEdgeSet (↑F : Set (Sym2 V))) a b u v).mpr
            (Or.inr (Or.inl ⟨(hEF u a).mp h.1, (hEF b v).mp h.2⟩))
        · exact (reachable_sup_edge_iff (G := fromEdgeSet (↑F : Set (Sym2 V))) a b u v).mpr
            (Or.inr (Or.inr ⟨(hEF u b).mp h.1, (hEF a v).mp h.2⟩))
      · intro huv
        rcases (reachable_sup_edge_iff (G := fromEdgeSet (↑F : Set (Sym2 V))) a b u v).mp huv with
          h | h | h
        · exact (reachable_sup_edge_iff (G := fromEdgeSet (↑E : Set (Sym2 V))) a b u v).mpr
            (Or.inl ((hEF u v).mpr h))
        · exact (reachable_sup_edge_iff (G := fromEdgeSet (↑E : Set (Sym2 V))) a b u v).mpr
            (Or.inr (Or.inl ⟨(hEF u a).mpr h.1, (hEF b v).mpr h.2⟩))
        · exact (reachable_sup_edge_iff (G := fromEdgeSet (↑E : Set (Sym2 V))) a b u v).mpr
            (Or.inr (Or.inr ⟨(hEF u b).mpr h.1, (hEF a v).mpr h.2⟩))

/-- The empty graph has one connected component for each vertex. -/
theorem card_connectedComponent_bot :
    Fintype.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
  let mk : V → (⊥ : SimpleGraph V).ConnectedComponent :=
    (⊥ : SimpleGraph V).connectedComponentMk
  have hmk_inj : Function.Injective mk := by
    intro u v huv
    exact reachable_bot.mp (ConnectedComponent.exact huv)
  have hmk_surj : Function.Surjective mk := by
    intro c
    refine ConnectedComponent.ind (fun v => ?_) c
    exact ⟨v, rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective mk ⟨hmk_inj, hmk_surj⟩)).symm

/-- `fromEdgeSet ∅` has one connected component for each vertex. -/
theorem card_connectedComponent_fromEdgeSet_empty :
    Fintype.card (fromEdgeSet (∅ : Set (Sym2 V))).ConnectedComponent = Fintype.card V := by
  simpa using (card_connectedComponent_bot (V := V))

/-- A connected finite graph has exactly one connected component. -/
theorem card_connectedComponent_eq_one_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    Fintype.card G.ConnectedComponent = 1 := by
  have : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  obtain ⟨v⟩ := hG.nonempty
  exact Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk v, fun c => Subsingleton.elim c _⟩

section Kruskal

/-- The component-count drop predicate used by Kruskal's greedy rule. -/
def canonicalDrops (edgeOrder : LinearOrder (Sym2 V)) (C : Finset (Sym2 V)) (e : Sym2 V) :
    Prop :=
  Fintype.card
      (fromEdgeSet (↑(C.filter fun f => edgeOrder.le f e) : Set (Sym2 V))).ConnectedComponent
    < Fintype.card
      (fromEdgeSet (↑(C.filter fun f => edgeOrder.lt f e) : Set (Sym2 V))).ConnectedComponent

/-- **Kruskal-canonical spanning forest edges** of an edge set `C`, under a fixed edge order.  An
edge `e ∈ C` is kept iff inserting it (processing the edges of `C` in increasing order) strictly
reduces the number of connected components — i.e. `e` joins two components rather than closing a
cycle.  For a connected `C` this yields the canonical spanning tree `cct C` of the Penrose
partition; the construction is the matroid-greedy (Kruskal) algorithm phrased via the
component-count drop. -/
noncomputable def canonicalTreeEdges (edgeOrder : LinearOrder (Sym2 V)) (C : Finset (Sym2 V)) :
    Finset (Sym2 V) := by
  classical
  exact C.filter fun e => canonicalDrops edgeOrder C e

theorem canonicalTreeEdges_subset (edgeOrder : LinearOrder (Sym2 V)) (C : Finset (Sym2 V)) :
    canonicalTreeEdges edgeOrder C ⊆ C := by
  classical
  simp [canonicalTreeEdges]

/-- Membership criterion for the canonical tree: an edge `e ∈ C` is kept exactly when adding it
strictly drops the component count of the `≤ e` prefix below that of the `< e` prefix. -/
theorem mem_canonicalTreeEdges {edgeOrder : LinearOrder (Sym2 V)}
    {C : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ canonicalTreeEdges edgeOrder C ↔
      e ∈ C ∧ canonicalDrops edgeOrder C e := by
  classical
  simp [canonicalTreeEdges]

theorem canonicalDrops_iff {edgeOrder : LinearOrder (Sym2 V)}
    {C : Finset (Sym2 V)} {e : Sym2 V} :
    canonicalDrops edgeOrder C e ↔
      Fintype.card
          (fromEdgeSet
            (↑(C.filter fun f => edgeOrder.le f e) : Set (Sym2 V))).ConnectedComponent
        < Fintype.card
          (fromEdgeSet
            (↑(C.filter fun f => edgeOrder.lt f e) : Set (Sym2 V))).ConnectedComponent :=
  Iff.rfl

/-- Restricting an edge set to edges below a bound does not affect the Kruskal drop test for an
edge below that bound. -/
theorem canonicalDrops_filter_order_lt_iff
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {bound e : Sym2 V}
    (he_bound : edgeOrder.lt e bound) :
    canonicalDrops edgeOrder (C.filter fun f => edgeOrder.lt f bound) e ↔
      canonicalDrops edgeOrder C e := by
  have hle :
      (C.filter fun f => edgeOrder.lt f bound).filter (fun f => edgeOrder.le f e) =
        C.filter fun f => edgeOrder.le f e := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_filter.mpr
        ⟨hx.1, @lt_of_le_of_lt (Sym2 V) edgeOrder.toPreorder x e bound hx.2 he_bound⟩,
        hx.2⟩
  have hlt :
      (C.filter fun f => edgeOrder.lt f bound).filter (fun f => edgeOrder.lt f e) =
        C.filter fun f => edgeOrder.lt f e := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
    · intro hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_filter.mpr
        ⟨hx.1, @lt_trans (Sym2 V) edgeOrder.toPreorder x e bound hx.2 he_bound⟩,
        hx.2⟩
  simp [canonicalDrops, hle, hlt]

/-- Kruskal's canonical edge set commutes with restricting to an initial segment of the edge order.
-/
theorem canonicalTreeEdges_filter_order_lt
    (edgeOrder : LinearOrder (Sym2 V)) (C : Finset (Sym2 V)) (bound : Sym2 V) :
    canonicalTreeEdges edgeOrder (C.filter fun f => edgeOrder.lt f bound) =
      (canonicalTreeEdges edgeOrder C).filter fun f => edgeOrder.lt f bound := by
  classical
  ext e
  by_cases he_bound : edgeOrder.lt e bound
  · simp [mem_canonicalTreeEdges, he_bound, canonicalDrops_filter_order_lt_iff he_bound]
  · simp [mem_canonicalTreeEdges, he_bound]

/-- Adding an edge strictly larger than all edges of `C` does not affect whether an older edge
causes a Kruskal component drop. -/
theorem canonicalDrops_insert_order_top_iff_of_mem
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top e : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top) (he : e ∈ C) :
    canonicalDrops edgeOrder (insert top C) e ↔ canonicalDrops edgeOrder C e := by
  have htop_not_mem : top ∉ C :=
    fun hmem => (@lt_irrefl (Sym2 V) edgeOrder.toPreorder top) (htop top hmem)
  have hnot_top_le : ¬edgeOrder.le top e :=
    @not_le_of_gt (Sym2 V) edgeOrder.toPreorder e top (htop e he)
  have hnot_top_lt : ¬edgeOrder.lt top e :=
    fun hlt => hnot_top_le (@le_of_lt (Sym2 V) edgeOrder.toPreorder top e hlt)
  have hle :
      (insert top C).filter (fun f => edgeOrder.le f e) =
        C.filter fun f => edgeOrder.le f e := by
    ext x
    by_cases hxt : x = top
    · simp [hxt, htop_not_mem, hnot_top_le]
    · simp [hxt]
  have hlt :
      (insert top C).filter (fun f => edgeOrder.lt f e) =
        C.filter fun f => edgeOrder.lt f e := by
    ext x
    by_cases hxt : x = top
    · simp [hxt, htop_not_mem, hnot_top_lt]
    · simp [hxt]
  simp [canonicalDrops, hle, hlt]

/-- For a largest inserted edge, the Kruskal drop predicate is exactly the strict component-count
drop from `C` to `insert top C`. -/
theorem canonicalDrops_insert_order_top_iff
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top) :
    canonicalDrops edgeOrder (insert top C) top ↔
      Fintype.card (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).ConnectedComponent <
        Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent := by
  have hle :
      (insert top C).filter (fun f => edgeOrder.le f top) = insert top C := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      rw [Finset.mem_filter]
      refine ⟨hx, ?_⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxC
      · exact edgeOrder.le_refl _
      · exact @le_of_lt (Sym2 V) edgeOrder.toPreorder x top (htop x hxC)
  have hlt :
      (insert top C).filter (fun f => edgeOrder.lt f top) = C := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter, Finset.mem_insert] at hx
      rcases hx.1 with rfl | hxC
      · exact False.elim ((@lt_irrefl (Sym2 V) edgeOrder.toPreorder _) hx.2)
      · exact hxC
    · intro hxC
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_insert_of_mem hxC, htop x hxC⟩
  simp [canonicalDrops, hle, hlt]

/-- If a largest inserted edge does not cause a Kruskal component drop, then inserting it leaves
reachability unchanged. -/
theorem reachable_fromEdgeSet_insert_order_top_iff_of_not_canonicalDrops
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top)
    (hdrop : ¬canonicalDrops edgeOrder (insert top C) top)
    (u v : V) :
    (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).Reachable u v ↔
      (fromEdgeSet (↑C : Set (Sym2 V))).Reachable u v := by
  have hnot_lt :
      ¬Fintype.card (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).ConnectedComponent <
        Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent := by
    simpa [canonicalDrops_insert_order_top_iff htop] using hdrop
  have hle :=
    card_connectedComponent_fromEdgeSet_insert_le_card_connectedComponent_fromEdgeSet
      (E := C) (e := top)
  have hcard :
      Fintype.card (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).ConnectedComponent =
        Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent :=
    le_antisymm hle (le_of_not_gt hnot_lt)
  exact reachable_fromEdgeSet_insert_iff_of_card_connectedComponent_eq hcard u v

/-- If an edge is not accepted by Kruskal when tested against `T`, then adding it to all of `T`
does not change reachability.  This removes the artificial "largest edge" assumption from the
recursive no-drop lemma by first proving that the endpoints are already connected in the lower
prefix of `T`. -/
theorem reachable_fromEdgeSet_insert_iff_of_not_canonicalDrops_of_not_mem
    {edgeOrder : LinearOrder (Sym2 V)} {T : Finset (Sym2 V)} {e : Sym2 V}
    (heT : e ∉ T) (hdrop : ¬canonicalDrops edgeOrder (insert e T) e)
    (u v : V) :
    (fromEdgeSet (↑(insert e T) : Set (Sym2 V))).Reachable u v ↔
      (fromEdgeSet (↑T : Set (Sym2 V))).Reachable u v := by
  induction e using Sym2.ind with
  | h a b =>
      let lower : Finset (Sym2 V) := T.filter fun f => edgeOrder.lt f s(a, b)
      have hlt :
          (insert s(a, b) T).filter (fun f => edgeOrder.lt f s(a, b)) = lower := by
        dsimp [lower]
        ext x
        by_cases hxe : x = s(a, b)
        · simp [hxe, (@lt_irrefl (Sym2 V) edgeOrder.toPreorder _)]
        · simp [hxe]
      have hle :
          (insert s(a, b) T).filter (fun f => edgeOrder.le f s(a, b)) =
            insert s(a, b) lower := by
        rw [Finset.filter_order_le_eq_insert_filter_order_lt_of_mem edgeOrder
          (show s(a, b) ∈ insert s(a, b) T by simp), hlt]
      have hnot_lt :
          ¬Fintype.card
              (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).ConnectedComponent <
            Fintype.card (fromEdgeSet (↑lower : Set (Sym2 V))).ConnectedComponent := by
        simpa [canonicalDrops, hle, hlt] using hdrop
      have hcard :
          Fintype.card
              (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).ConnectedComponent =
            Fintype.card (fromEdgeSet (↑lower : Set (Sym2 V))).ConnectedComponent := by
        exact le_antisymm
          (card_connectedComponent_fromEdgeSet_insert_le_card_connectedComponent_fromEdgeSet
            (E := lower) (e := s(a, b)))
          (le_of_not_gt hnot_lt)
      have hab_insert :
          (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).Reachable a b := by
        by_cases hab : a = b
        · subst b
          exact Reachable.rfl
        · exact ((fromEdgeSet_adj (s := (↑(insert s(a, b) lower) : Set (Sym2 V)))).mpr
            ⟨by simp, hab⟩).reachable
      have hab_lower :
          (fromEdgeSet (↑lower : Set (Sym2 V))).Reachable a b :=
        (reachable_fromEdgeSet_insert_iff_of_card_connectedComponent_eq hcard a b).mp
          hab_insert
      have hlower_subset : lower ⊆ T := by
        intro x hx
        exact (Finset.mem_filter.mp hx).1
      have hab_T : (fromEdgeSet (↑T : Set (Sym2 V))).Reachable a b :=
        hab_lower.mono (fromEdgeSet_mono <| by
          intro x hx
          exact Finset.mem_coe.mpr (hlower_subset (Finset.mem_coe.mp hx)))
      have hgraphT :
          fromEdgeSet (insert s(a, b) (↑T : Set (Sym2 V))) =
            fromEdgeSet (↑T : Set (Sym2 V)) ⊔ edge a b := by
        calc
          fromEdgeSet (insert s(a, b) (↑T : Set (Sym2 V)))
              = fromEdgeSet ({s(a, b)} ∪ (↑T : Set (Sym2 V))) := by
                  rw [Set.insert_eq]
          _ = fromEdgeSet {s(a, b)} ⊔ fromEdgeSet (↑T : Set (Sym2 V)) := by
                rw [fromEdgeSet_union]
          _ = fromEdgeSet (↑T : Set (Sym2 V)) ⊔ edge a b := by
                rw [edge, sup_comm]
      rw [Finset.coe_insert, hgraphT]
      constructor
      · intro huv
        rcases (reachable_sup_edge_iff (G := fromEdgeSet (↑T : Set (Sym2 V))) a b u v).mp
            huv with hT | hcross | hcross
        · exact hT
        · exact hcross.1.trans (hab_T.trans hcross.2)
        · exact hcross.1.trans (hab_T.symm.trans hcross.2)
      · exact Reachable.mono le_sup_left

/-- If the endpoints of `e` are already connected in the lower prefix, then `e` cannot cause a
Kruskal component drop. -/
theorem not_canonicalDrops_of_reachable_filter_lt
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {a b : V}
    (heC : s(a, b) ∈ C)
    (hab :
      (fromEdgeSet
        (↑(C.filter fun f => edgeOrder.lt f s(a, b)) : Set (Sym2 V))).Reachable a b) :
    ¬canonicalDrops edgeOrder C s(a, b) := by
  have hprefix :
      C.filter (fun f => edgeOrder.le f s(a, b)) =
        insert s(a, b) (C.filter fun f => edgeOrder.lt f s(a, b)) :=
    Finset.filter_order_le_eq_insert_filter_order_lt_of_mem edgeOrder heC
  have hcard :
      Fintype.card
          (fromEdgeSet
            (↑(insert s(a, b) (C.filter fun f => edgeOrder.lt f s(a, b))) :
              Set (Sym2 V))).ConnectedComponent =
        Fintype.card
          (fromEdgeSet
            (↑(C.filter fun f => edgeOrder.lt f s(a, b)) : Set (Sym2 V))).ConnectedComponent :=
    card_connectedComponent_fromEdgeSet_insert_eq_of_reachable
      (E := C.filter fun f => edgeOrder.lt f s(a, b)) (a := a) (b := b) hab
  rw [canonicalDrops, hprefix]
  exact not_lt_of_ge <| le_of_eq hcard.symm

/-- Failed `canonicalDrops` for an edge adjoined to `T` means its endpoints are already connected by
edges of `T` that are strictly earlier than it. -/
theorem reachable_filter_lt_of_not_canonicalDrops_insert_of_not_mem
    {edgeOrder : LinearOrder (Sym2 V)} {T : Finset (Sym2 V)} {a b : V}
    (heT : s(a, b) ∉ T)
    (hdrop : ¬canonicalDrops edgeOrder (insert s(a, b) T) s(a, b)) :
    (fromEdgeSet
      (↑(T.filter fun f => edgeOrder.lt f s(a, b)) : Set (Sym2 V))).Reachable a b := by
  let lower : Finset (Sym2 V) := T.filter fun f => edgeOrder.lt f s(a, b)
  have hlt :
      (insert s(a, b) T).filter (fun f => edgeOrder.lt f s(a, b)) = lower := by
    dsimp [lower]
    ext x
    by_cases hxe : x = s(a, b)
    · simp [hxe, (@lt_irrefl (Sym2 V) edgeOrder.toPreorder _)]
    · simp [hxe]
  have hle :
      (insert s(a, b) T).filter (fun f => edgeOrder.le f s(a, b)) =
        insert s(a, b) lower := by
    rw [Finset.filter_order_le_eq_insert_filter_order_lt_of_mem edgeOrder
      (show s(a, b) ∈ insert s(a, b) T by simp), hlt]
  have hnot_lt :
      ¬Fintype.card
          (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).ConnectedComponent <
        Fintype.card (fromEdgeSet (↑lower : Set (Sym2 V))).ConnectedComponent := by
    simpa [canonicalDrops, hle, hlt] using hdrop
  have hcard :
      Fintype.card
          (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).ConnectedComponent =
        Fintype.card (fromEdgeSet (↑lower : Set (Sym2 V))).ConnectedComponent := by
    exact le_antisymm
      (card_connectedComponent_fromEdgeSet_insert_le_card_connectedComponent_fromEdgeSet
        (E := lower) (e := s(a, b)))
      (le_of_not_gt hnot_lt)
  have hab_insert :
      (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).Reachable a b := by
    by_cases hab : a = b
    · subst b
      exact Reachable.rfl
    · exact ((fromEdgeSet_adj (s := (↑(insert s(a, b) lower) : Set (Sym2 V)))).mpr
        ⟨by simp, hab⟩).reachable
  exact (reachable_fromEdgeSet_insert_iff_of_card_connectedComponent_eq hcard a b).mp
    hab_insert

/-- Failed `canonicalDrops` for an edge already in `C` means its endpoints are connected by edges of
`C` that are strictly earlier than it. -/
theorem reachable_filter_lt_of_not_canonicalDrops_of_mem
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {a b : V}
    (heC : s(a, b) ∈ C) (hdrop : ¬canonicalDrops edgeOrder C s(a, b)) :
    (fromEdgeSet
      (↑(C.filter fun f => edgeOrder.lt f s(a, b)) : Set (Sym2 V))).Reachable a b := by
  let lower : Finset (Sym2 V) := C.filter fun f => edgeOrder.lt f s(a, b)
  have hle :
      C.filter (fun f => edgeOrder.le f s(a, b)) = insert s(a, b) lower := by
    dsimp [lower]
    exact Finset.filter_order_le_eq_insert_filter_order_lt_of_mem edgeOrder heC
  have hnot_lt :
      ¬Fintype.card
          (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).ConnectedComponent <
        Fintype.card (fromEdgeSet (↑lower : Set (Sym2 V))).ConnectedComponent := by
    simpa [canonicalDrops, hle, lower] using hdrop
  have hcard :
      Fintype.card
          (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).ConnectedComponent =
        Fintype.card (fromEdgeSet (↑lower : Set (Sym2 V))).ConnectedComponent := by
    exact le_antisymm
      (card_connectedComponent_fromEdgeSet_insert_le_card_connectedComponent_fromEdgeSet
        (E := lower) (e := s(a, b)))
      (le_of_not_gt hnot_lt)
  have hab_insert :
      (fromEdgeSet (↑(insert s(a, b) lower) : Set (Sym2 V))).Reachable a b := by
    by_cases hab : a = b
    · subst b
      exact Reachable.rfl
    · exact ((fromEdgeSet_adj (s := (↑(insert s(a, b) lower) : Set (Sym2 V)))).mpr
        ⟨by simp, hab⟩).reachable
  exact (reachable_fromEdgeSet_insert_iff_of_card_connectedComponent_eq hcard a b).mp
    hab_insert

/-- Recursive Kruskal update for a largest edge that causes a component drop. -/
theorem canonicalTreeEdges_insert_order_top_of_canonicalDrops
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top)
    (hdrop : canonicalDrops edgeOrder (insert top C) top) :
    canonicalTreeEdges edgeOrder (insert top C) =
      insert top (canonicalTreeEdges edgeOrder C) := by
  classical
  ext e
  by_cases hetop : e = top
  · subst e
    simp [mem_canonicalTreeEdges, hdrop]
  · have hmem_insert : e ∈ insert top C ↔ e ∈ C := by simp [hetop]
    by_cases heC : e ∈ C
    · have hdrop_iff := canonicalDrops_insert_order_top_iff_of_mem htop heC
      simp [mem_canonicalTreeEdges, hmem_insert, heC, hdrop_iff, hetop]
    · have he_not_insert : e ∉ insert top C := by simpa [hmem_insert] using heC
      simp [mem_canonicalTreeEdges, he_not_insert, heC, hetop]

/-- Recursive Kruskal update for a largest edge that does not cause a component drop. -/
theorem canonicalTreeEdges_insert_order_top_of_not_canonicalDrops
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top)
    (hdrop : ¬canonicalDrops edgeOrder (insert top C) top) :
    canonicalTreeEdges edgeOrder (insert top C) = canonicalTreeEdges edgeOrder C := by
  classical
  have htop_not_mem : top ∉ C :=
    fun hmem => (@lt_irrefl (Sym2 V) edgeOrder.toPreorder top) (htop top hmem)
  have htop_not_canonical : top ∉ canonicalTreeEdges edgeOrder C :=
    fun hmem => htop_not_mem ((canonicalTreeEdges_subset edgeOrder C) hmem)
  ext e
  by_cases hetop : e = top
  · subst e
    simp [mem_canonicalTreeEdges, hdrop, htop_not_canonical]
  · have hmem_insert : e ∈ insert top C ↔ e ∈ C := by simp [hetop]
    by_cases heC : e ∈ C
    · have hdrop_iff := canonicalDrops_insert_order_top_iff_of_mem htop heC
      simp [mem_canonicalTreeEdges, hmem_insert, heC, hdrop_iff]
    · have he_not_insert : e ∉ insert top C := by simpa [hmem_insert] using heC
      simp [mem_canonicalTreeEdges, he_not_insert, heC]

/-- Cardinal recursive Kruskal update for a largest edge that causes a component drop. -/
theorem card_canonicalTreeEdges_insert_order_top_of_canonicalDrops
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top)
    (hdrop : canonicalDrops edgeOrder (insert top C) top) :
    (canonicalTreeEdges edgeOrder (insert top C)).card =
      (canonicalTreeEdges edgeOrder C).card + 1 := by
  have htop_not_mem : top ∉ C :=
    fun hmem => (@lt_irrefl (Sym2 V) edgeOrder.toPreorder top) (htop top hmem)
  have htop_not_canonical : top ∉ canonicalTreeEdges edgeOrder C :=
    fun hmem => htop_not_mem ((canonicalTreeEdges_subset edgeOrder C) hmem)
  rw [canonicalTreeEdges_insert_order_top_of_canonicalDrops htop hdrop,
    Finset.card_insert_of_notMem htop_not_canonical]

/-- Cardinal recursive Kruskal update for a largest edge that does not cause a component drop. -/
theorem card_canonicalTreeEdges_insert_order_top_of_not_canonicalDrops
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top)
    (hdrop : ¬canonicalDrops edgeOrder (insert top C) top) :
    (canonicalTreeEdges edgeOrder (insert top C)).card =
      (canonicalTreeEdges edgeOrder C).card := by
  rw [canonicalTreeEdges_insert_order_top_of_not_canonicalDrops htop hdrop]

/-- If the largest inserted edge is kept by Kruskal's rule, it accounts for exactly one component
merge. -/
theorem card_connectedComponent_fromEdgeSet_eq_insert_add_one_of_canonicalDrops_order_top
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top)
    (hdrop : canonicalDrops edgeOrder (insert top C) top) :
    Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent =
      Fintype.card (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).ConnectedComponent + 1 := by
  have hstrict :=
    (canonicalDrops_insert_order_top_iff (edgeOrder := edgeOrder) (C := C) (top := top) htop).mp
      hdrop
  exact card_connectedComponent_fromEdgeSet_eq_insert_add_one_of_lt
    hstrict

/-- Telescoping invariant for Kruskal's recursion: inserting a new largest edge preserves the sum
of the canonical-forest edge count and the connected-component count. -/
theorem card_canonicalTreeEdges_add_card_connectedComponent_fromEdgeSet_insert_order_top
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {top : Sym2 V}
    (htop : ∀ f ∈ C, edgeOrder.lt f top) :
    (canonicalTreeEdges edgeOrder (insert top C)).card +
        Fintype.card (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).ConnectedComponent =
      (canonicalTreeEdges edgeOrder C).card +
        Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent := by
  by_cases hdrop : canonicalDrops edgeOrder (insert top C) top
  · have hcard :=
      card_canonicalTreeEdges_insert_order_top_of_canonicalDrops
        (edgeOrder := edgeOrder) (C := C) (top := top) htop hdrop
    have hcomp :=
      card_connectedComponent_fromEdgeSet_eq_insert_add_one_of_canonicalDrops_order_top
        (edgeOrder := edgeOrder) (C := C) (top := top) htop hdrop
    omega
  · have hcard :=
      card_canonicalTreeEdges_insert_order_top_of_not_canonicalDrops
        (edgeOrder := edgeOrder) (C := C) (top := top) htop hdrop
    have hnot_strict :
        ¬Fintype.card (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).ConnectedComponent <
          Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent := by
      intro hstrict
      exact hdrop <|
        (canonicalDrops_insert_order_top_iff
          (edgeOrder := edgeOrder) (C := C) (top := top) htop).mpr hstrict
    have hcomponent_le :
        Fintype.card (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).ConnectedComponent ≤
          Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent :=
      card_connectedComponent_fromEdgeSet_insert_le_card_connectedComponent_fromEdgeSet C top
    have hcomp :
        Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent =
          Fintype.card (fromEdgeSet (↑(insert top C) : Set (Sym2 V))).ConnectedComponent :=
      le_antisymm (not_lt.mp hnot_strict) hcomponent_le
    omega

/-- Full Kruskal telescoping invariant.  For any finite edge set `C`, the number of edges kept by
the canonical forest plus the number of connected components of `fromEdgeSet C` is the number of
vertices. -/
theorem card_canonicalTreeEdges_add_card_connectedComponent_fromEdgeSet
    (edgeOrder : LinearOrder (Sym2 V)) (C : Finset (Sym2 V)) :
    (canonicalTreeEdges edgeOrder C).card +
        Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent =
      Fintype.card V := by
  classical
  let : LinearOrder (Sym2 V) := edgeOrder
  refine C.strongInductionOn ?_
  intro S ih
  by_cases hS : S = ∅
  · subst S
    simpa [canonicalTreeEdges] using (card_connectedComponent_bot (V := V))
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    let topEdge : Sym2 V := S.max' hne
    let C' : Finset (Sym2 V) := S.erase topEdge
    have htop_mem : topEdge ∈ S := by
      dsimp [topEdge]
      exact Finset.max'_mem S hne
    have hS_eq : insert topEdge C' = S := by
      dsimp [C']
      exact Finset.insert_erase htop_mem
    have htop : ∀ f ∈ C', edgeOrder.lt f topEdge := by
      intro f hf
      dsimp [C', topEdge] at hf ⊢
      exact Finset.lt_max'_of_mem_erase_max' (s := S) (H := hne) hf
    have hstep :=
      card_canonicalTreeEdges_add_card_connectedComponent_fromEdgeSet_insert_order_top
        (edgeOrder := edgeOrder) (C := C') (top := topEdge) htop
    have hC' : C' ⊂ S := by
      dsimp [C']
      exact Finset.erase_ssubset htop_mem
    have hih := ih C' hC'
    rw [hS_eq] at hstep
    exact hstep.trans hih

/-- Telescoped cardinality form: the canonical forest has one edge for every component merge. -/
theorem card_canonicalTreeEdges_eq_card_sub_card_connectedComponent_fromEdgeSet
    (edgeOrder : LinearOrder (Sym2 V)) (C : Finset (Sym2 V)) :
    (canonicalTreeEdges edgeOrder C).card =
      Fintype.card V -
        Fintype.card (fromEdgeSet (↑C : Set (Sym2 V))).ConnectedComponent := by
  have h :=
    card_canonicalTreeEdges_add_card_connectedComponent_fromEdgeSet
      (V := V) edgeOrder C
  omega

/-- Kruskal's canonical forest has the same reachability relation as the original edge set. -/
theorem reachable_fromEdgeSet_canonicalTreeEdges_iff
    (edgeOrder : LinearOrder (Sym2 V)) (C : Finset (Sym2 V)) (u v : V) :
    (fromEdgeSet (↑(canonicalTreeEdges edgeOrder C) : Set (Sym2 V))).Reachable u v ↔
      (fromEdgeSet (↑C : Set (Sym2 V))).Reachable u v := by
  classical
  let : LinearOrder (Sym2 V) := edgeOrder
  refine C.strongInductionOn ?_ u v
  intro S ih u v
  by_cases hS : S = ∅
  · subst S
    simp [canonicalTreeEdges]
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    let topEdge : Sym2 V := S.max' hne
    let C' : Finset (Sym2 V) := S.erase topEdge
    have htop_mem : topEdge ∈ S := by
      dsimp [topEdge]
      exact Finset.max'_mem S hne
    have hS_eq : insert topEdge C' = S := by
      dsimp [C']
      exact Finset.insert_erase htop_mem
    have htop : ∀ f ∈ C', edgeOrder.lt f topEdge := by
      intro f hf
      dsimp [C', topEdge] at hf ⊢
      exact Finset.lt_max'_of_mem_erase_max' (s := S) (H := hne) hf
    have hC' : C' ⊂ S := by
      dsimp [C']
      exact Finset.erase_ssubset htop_mem
    by_cases hdrop : canonicalDrops edgeOrder (insert topEdge C') topEdge
    · have hcanon :=
        canonicalTreeEdges_insert_order_top_of_canonicalDrops
          (edgeOrder := edgeOrder) (C := C') (top := topEdge) htop hdrop
      have hcongr :=
        reachable_fromEdgeSet_insert_congr
          (E := canonicalTreeEdges edgeOrder C') (F := C') (e := topEdge)
          (fun x y => ih C' hC' x y) u v
      rw [← hS_eq, hcanon]
      exact hcongr
    · have hcanon :=
        canonicalTreeEdges_insert_order_top_of_not_canonicalDrops
          (edgeOrder := edgeOrder) (C := C') (top := topEdge) htop hdrop
      have hnodrop :=
        reachable_fromEdgeSet_insert_order_top_iff_of_not_canonicalDrops
          (edgeOrder := edgeOrder) (C := C') (top := topEdge) htop hdrop u v
      rw [← hS_eq, hcanon]
      exact (ih C' hC' u v).trans hnodrop.symm

/-- Connected-case cardinality: if `C` is connected on the ambient vertex type, Kruskal's canonical
forest has `#V - 1` edges. -/
theorem card_canonicalTreeEdges_eq_card_sub_one_of_connected_fromEdgeSet
    (edgeOrder : LinearOrder (Sym2 V)) {C : Finset (Sym2 V)}
    (hconn : (fromEdgeSet (↑C : Set (Sym2 V))).Connected) :
    (canonicalTreeEdges edgeOrder C).card = Fintype.card V - 1 := by
  rw [card_canonicalTreeEdges_eq_card_sub_card_connectedComponent_fromEdgeSet]
  rw [card_connectedComponent_eq_one_of_connected hconn]

/-- If an edge set is connected, its Kruskal-canonical edge set is connected. -/
theorem connected_fromEdgeSet_canonicalTreeEdges_of_connected
    (edgeOrder : LinearOrder (Sym2 V)) {C : Finset (Sym2 V)}
    (hconn : (fromEdgeSet (↑C : Set (Sym2 V))).Connected) :
    (fromEdgeSet (↑(canonicalTreeEdges edgeOrder C) : Set (Sym2 V))).Connected := by
  have : Nonempty V := hconn.nonempty
  refine ⟨?_⟩
  intro u v
  exact (reachable_fromEdgeSet_canonicalTreeEdges_iff edgeOrder C u v).mpr (hconn u v)

/-- The Kruskal-canonical edge set of a connected spanning edge subset is a spanning-tree edge
subset. -/
theorem canonicalTreeEdges_mem_spanningTreeEdgeSubsetFinset
    (edgeOrder : LinearOrder (Sym2 V)) {C : Finset (Sym2 V)}
    (hC : C ∈ G.connectedSpanningEdgeSubsetFinset) :
    canonicalTreeEdges edgeOrder C ∈ G.spanningTreeEdgeSubsetFinset := by
  have hC_subset : C ⊆ G.edgeFinset :=
    G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset hC
  have hC_conn : (fromEdgeSet (↑C : Set (Sym2 V))).Connected :=
    G.connected_fromEdgeSet_of_mem_connectedSpanningEdgeSubsetFinset hC
  have hconnected :
      canonicalTreeEdges edgeOrder C ∈ G.connectedSpanningEdgeSubsetFinset := by
    rw [G.mem_connectedSpanningEdgeSubsetFinset]
    exact ⟨fun e he => hC_subset (canonicalTreeEdges_subset edgeOrder C he),
      connected_fromEdgeSet_canonicalTreeEdges_of_connected edgeOrder hC_conn⟩
  have hcard_sub :=
    card_canonicalTreeEdges_eq_card_sub_one_of_connected_fromEdgeSet
      (V := V) edgeOrder hC_conn
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hC_conn.nonempty
  have hcard : (canonicalTreeEdges edgeOrder C).card + 1 = Fintype.card V := by
    omega
  exact G.mem_spanningTreeEdgeSubsetFinset_of_mem_connectedSpanningEdgeSubsetFinset_of_card
    hconnected hcard

/-- Kruskal's canonical forest of a spanning tree is the tree itself. -/
theorem canonicalTreeEdges_eq_self_of_mem_spanningTreeEdgeSubsetFinset
    (edgeOrder : LinearOrder (Sym2 V)) {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTreeEdgeSubsetFinset) :
    canonicalTreeEdges edgeOrder T = T := by
  have hsub : canonicalTreeEdges edgeOrder T ⊆ T :=
    canonicalTreeEdges_subset edgeOrder T
  have hconn : (fromEdgeSet (↑T : Set (Sym2 V))).Connected :=
    G.connected_fromEdgeSet_of_mem_spanningTreeEdgeSubsetFinset hT
  have hcanon_card :=
    card_canonicalTreeEdges_eq_card_sub_one_of_connected_fromEdgeSet
      (V := V) edgeOrder hconn
  have hT_card := G.card_add_one_of_mem_spanningTreeEdgeSubsetFinset hT
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Edges externally active for a tree `T`, in Kruskal/Penrose normal form.

An edge `e ∈ G.edgeFinset \ T` is active when it would not be accepted by Kruskal after adjoining
it to `T`: its endpoints are already connected using edges of `T` that are earlier than `e`.
This is the activity set that will form the upper endpoint `T ∪ externalActiveEdges edgeOrder G T`
of the Penrose fiber interval. -/
noncomputable def externalActiveEdges (edgeOrder : LinearOrder (Sym2 V)) (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset (Sym2 V)) : Finset (Sym2 V) :=
  by
    classical
    exact (G.edgeFinset \ T).filter fun e => ¬canonicalDrops edgeOrder (insert e T) e

@[simp]
theorem mem_externalActiveEdges {edgeOrder : LinearOrder (Sym2 V)} {T : Finset (Sym2 V)}
    {e : Sym2 V} :
    e ∈ externalActiveEdges edgeOrder G T ↔
      e ∈ G.edgeFinset ∧ e ∉ T ∧ ¬canonicalDrops edgeOrder (insert e T) e := by
  classical
  simp [externalActiveEdges, and_assoc]

/-- External active edges are host-graph edges. -/
theorem externalActiveEdges_subset_edgeFinset
    (edgeOrder : LinearOrder (Sym2 V)) (T : Finset (Sym2 V)) :
    externalActiveEdges edgeOrder G T ⊆ G.edgeFinset := by
  intro e he
  exact (mem_externalActiveEdges (G := G)).mp he |>.1

/-- External active edges are disjoint from the tree edge set. -/
theorem disjoint_externalActiveEdges
    (edgeOrder : LinearOrder (Sym2 V)) (T : Finset (Sym2 V)) :
    Disjoint T (externalActiveEdges edgeOrder G T) := by
  rw [Finset.disjoint_left]
  intro e heT heAct
  exact (mem_externalActiveEdges (G := G)).mp heAct |>.2.1 heT

/-- The external-activity set has the disjointness shape required by the Penrose interval reduction.
-/
theorem disjoint_externalActiveEdges_of_mem_spanningTreeEdgeSubsetFinset
    (edgeOrder : LinearOrder (Sym2 V)) {T : Finset (Sym2 V)}
    (_hT : T ∈ G.spanningTreeEdgeSubsetFinset) :
    Disjoint T (externalActiveEdges edgeOrder G T) :=
  disjoint_externalActiveEdges (G := G) edgeOrder T

/-- Adding one externally active edge to `T` leaves reachability unchanged. -/
theorem reachable_fromEdgeSet_insert_iff_of_mem_externalActiveEdges
    {edgeOrder : LinearOrder (Sym2 V)} {T : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ externalActiveEdges edgeOrder G T) (u v : V) :
    (fromEdgeSet (↑(insert e T) : Set (Sym2 V))).Reachable u v ↔
      (fromEdgeSet (↑T : Set (Sym2 V))).Reachable u v := by
  have he' := (mem_externalActiveEdges (G := G)).mp he
  exact reachable_fromEdgeSet_insert_iff_of_not_canonicalDrops_of_not_mem
    he'.2.1 he'.2.2 u v

/-- Adding any subset of externally active edges to `T` leaves reachability unchanged. -/
theorem reachable_fromEdgeSet_union_iff_of_subset_externalActiveEdges
    {edgeOrder : LinearOrder (Sym2 V)} {T S : Finset (Sym2 V)}
    (hS : S ⊆ externalActiveEdges edgeOrder G T) (u v : V) :
    (fromEdgeSet (↑(T ∪ S) : Set (Sym2 V))).Reachable u v ↔
      (fromEdgeSet (↑T : Set (Sym2 V))).Reachable u v := by
  classical
  revert hS u v
  refine S.induction_on ?base ?step
  · intro _hS u v
    simp
  · intro e S heS ih hsub u v
    have heAct : e ∈ externalActiveEdges edgeOrder G T := hsub (by simp)
    have hSsub : S ⊆ externalActiveEdges edgeOrder G T := by
      intro x hx
      exact hsub (by simp [hx])
    have hih : ∀ x y : V,
        (fromEdgeSet (↑(T ∪ S) : Set (Sym2 V))).Reachable x y ↔
          (fromEdgeSet (↑T : Set (Sym2 V))).Reachable x y :=
      fun x y => ih hSsub x y
    have hcongr :=
      reachable_fromEdgeSet_insert_congr
        (E := T ∪ S) (F := T) (e := e) hih u v
    have hactive :=
      reachable_fromEdgeSet_insert_iff_of_mem_externalActiveEdges
        (G := G) heAct u v
    have hunion : T ∪ insert e S = insert e (T ∪ S) := by
      ext x
      simp
    rw [hunion]
    exact hcongr.trans hactive

/-- Every interval member `T ⊆ C ⊆ T ∪ externalActiveEdges T` is a connected spanning edge subset
of the host graph. -/
theorem mem_connectedSpanningEdgeSubsetFinset_of_mem_Icc_externalActiveEdges
    {edgeOrder : LinearOrder (Sym2 V)} {T C : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTreeEdgeSubsetFinset)
    (hC : C ∈ Finset.Icc T (T ∪ externalActiveEdges edgeOrder G T)) :
    C ∈ G.connectedSpanningEdgeSubsetFinset := by
  rw [Finset.mem_Icc] at hC
  have hC_upper : C ⊆ T ∪ externalActiveEdges edgeOrder G T := hC.2
  have hT_subset_C : T ⊆ C := hC.1
  have hT_subset_G : T ⊆ G.edgeFinset :=
    G.subset_edgeFinset_of_mem_spanningTreeEdgeSubsetFinset hT
  have hC_subset_G : C ⊆ G.edgeFinset := by
    intro e heC
    rcases Finset.mem_union.mp (hC_upper heC) with heT | heAct
    · exact hT_subset_G heT
    · exact G.externalActiveEdges_subset_edgeFinset edgeOrder T heAct
  have hactive_subset :
      C \ T ⊆ externalActiveEdges edgeOrder G T := by
    intro e he
    have heC : e ∈ C := (Finset.mem_sdiff.mp he).1
    have heT : e ∉ T := (Finset.mem_sdiff.mp he).2
    rcases Finset.mem_union.mp (hC_upper heC) with heT' | heAct
    · exact False.elim (heT heT')
    · exact heAct
  have hT_conn : (fromEdgeSet (↑T : Set (Sym2 V))).Connected :=
    G.connected_fromEdgeSet_of_mem_spanningTreeEdgeSubsetFinset hT
  have hC_eq : T ∪ (C \ T) = C :=
    Finset.union_sdiff_of_subset hT_subset_C
  have hconn_union : (fromEdgeSet (↑(T ∪ (C \ T)) : Set (Sym2 V))).Connected := by
    have : Nonempty V := hT_conn.nonempty
    refine ⟨?_⟩
    intro u v
    exact
      (G.reachable_fromEdgeSet_union_iff_of_subset_externalActiveEdges
        (edgeOrder := edgeOrder) (T := T) (S := C \ T) hactive_subset u v).mpr
        (hT_conn u v)
  rw [G.mem_connectedSpanningEdgeSubsetFinset]
  exact ⟨hC_subset_G, by rwa [hC_eq] at hconn_union⟩

/-- An externally active edge is not kept by Kruskal for any interval member
`T ⊆ C ⊆ T ∪ externalActiveEdges T`. -/
theorem not_mem_canonicalTreeEdges_of_mem_externalActiveEdges_of_mem_Icc
    {edgeOrder : LinearOrder (Sym2 V)} {T C : Finset (Sym2 V)} {e : Sym2 V}
    (heAct : e ∈ externalActiveEdges edgeOrder G T)
    (hC : C ∈ Finset.Icc T (T ∪ externalActiveEdges edgeOrder G T)) :
    e ∉ canonicalTreeEdges edgeOrder C := by
  induction e using Sym2.ind with
  | h a b =>
      intro heCanon
      have heAct' := (mem_externalActiveEdges (G := G)).mp heAct
      have hinterval := Finset.mem_Icc.mp hC
      have hT_subset_C : T ⊆ C := hinterval.1
      have heC : s(a, b) ∈ C := (mem_canonicalTreeEdges.mp heCanon).1
      have hendpoint_T :
          (fromEdgeSet
            (↑(T.filter fun f => edgeOrder.lt f s(a, b)) : Set (Sym2 V))).Reachable a b :=
        reachable_filter_lt_of_not_canonicalDrops_insert_of_not_mem
          heAct'.2.1 heAct'.2.2
      have hprefix_subset :
          T.filter (fun f => edgeOrder.lt f s(a, b)) ⊆
            C.filter fun f => edgeOrder.lt f s(a, b) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hT_subset_C hx.1, hx.2⟩
      have hendpoint_C :
          (fromEdgeSet
            (↑(C.filter fun f => edgeOrder.lt f s(a, b)) : Set (Sym2 V))).Reachable a b :=
        hendpoint_T.mono (fromEdgeSet_mono <| by
          intro x hx
          exact Finset.mem_coe.mpr (hprefix_subset (Finset.mem_coe.mp hx)))
      have hnot_drop :=
        not_canonicalDrops_of_reachable_filter_lt
          (edgeOrder := edgeOrder) (C := C) heC hendpoint_C
      exact hnot_drop (mem_canonicalTreeEdges.mp heCanon).2

/-- For every interval member `T ⊆ C ⊆ T ∪ externalActiveEdges T`, Kruskal keeps only edges of
`T`. -/
theorem canonicalTreeEdges_subset_of_mem_Icc_externalActiveEdges
    {edgeOrder : LinearOrder (Sym2 V)} {T C : Finset (Sym2 V)}
    (hC : C ∈ Finset.Icc T (T ∪ externalActiveEdges edgeOrder G T)) :
    canonicalTreeEdges edgeOrder C ⊆ T := by
  intro e heCanon
  have hupper : C ⊆ T ∪ externalActiveEdges edgeOrder G T := (Finset.mem_Icc.mp hC).2
  have heC : e ∈ C := canonicalTreeEdges_subset edgeOrder C heCanon
  rcases Finset.mem_union.mp (hupper heC) with heT | heAct
  · exact heT
  · exact False.elim
      (G.not_mem_canonicalTreeEdges_of_mem_externalActiveEdges_of_mem_Icc
        heAct hC heCanon)

/-- The right-to-left half of the Penrose fiber theorem: every interval member has canonical tree
`T`. -/
theorem canonicalTreeEdges_eq_of_mem_Icc_externalActiveEdges
    {edgeOrder : LinearOrder (Sym2 V)} {T C : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTreeEdgeSubsetFinset)
    (hC : C ∈ Finset.Icc T (T ∪ externalActiveEdges edgeOrder G T)) :
    canonicalTreeEdges edgeOrder C = T := by
  have hsubset :
      canonicalTreeEdges edgeOrder C ⊆ T :=
    G.canonicalTreeEdges_subset_of_mem_Icc_externalActiveEdges hC
  have hC_connected :
      C ∈ G.connectedSpanningEdgeSubsetFinset :=
    G.mem_connectedSpanningEdgeSubsetFinset_of_mem_Icc_externalActiveEdges hT hC
  have hcanon_tree :
      canonicalTreeEdges edgeOrder C ∈ G.spanningTreeEdgeSubsetFinset :=
    G.canonicalTreeEdges_mem_spanningTreeEdgeSubsetFinset edgeOrder hC_connected
  have hcanon_card :=
    G.card_add_one_of_mem_spanningTreeEdgeSubsetFinset hcanon_tree
  have hT_card :=
    G.card_add_one_of_mem_spanningTreeEdgeSubsetFinset hT
  exact Finset.eq_of_subset_of_card_le hsubset (by omega)

/-- One inclusion of the Penrose fiber interval theorem: every interval member lies in the
canonical-tree fiber over `T`. -/
theorem Icc_externalActiveEdges_subset_canonicalTreeEdges_fiber
    {edgeOrder : LinearOrder (Sym2 V)} {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTreeEdgeSubsetFinset) :
    Finset.Icc T (T ∪ externalActiveEdges edgeOrder G T) ⊆
      G.connectedSpanningEdgeSubsetFinset.filter
        (fun C => canonicalTreeEdges edgeOrder C = T) := by
  intro C hC
  rw [Finset.mem_filter]
  exact ⟨G.mem_connectedSpanningEdgeSubsetFinset_of_mem_Icc_externalActiveEdges hT hC,
    G.canonicalTreeEdges_eq_of_mem_Icc_externalActiveEdges hT hC⟩

/-- If `C` has canonical tree `T`, then every edge of `C \ T` is externally active for `T`. -/
theorem mem_externalActiveEdges_of_mem_canonicalTreeEdges_fiber
    {edgeOrder : LinearOrder (Sym2 V)} {T C : Finset (Sym2 V)} {e : Sym2 V}
    (hC : C ∈ G.connectedSpanningEdgeSubsetFinset)
    (hcanon : canonicalTreeEdges edgeOrder C = T)
    (heC : e ∈ C) (heT : e ∉ T) :
    e ∈ externalActiveEdges edgeOrder G T := by
  induction e using Sym2.ind with
  | h a b =>
      have hGedge : s(a, b) ∈ G.edgeFinset :=
        G.subset_edgeFinset_of_mem_connectedSpanningEdgeSubsetFinset hC heC
      have hnotCanon : s(a, b) ∉ canonicalTreeEdges edgeOrder C := by
        intro heCanon
        exact heT (by simpa [hcanon] using heCanon)
      have hnotDropC : ¬canonicalDrops edgeOrder C s(a, b) := by
        intro hdrop
        exact hnotCanon ((mem_canonicalTreeEdges).mpr ⟨heC, hdrop⟩)
      have hreachC :
          (fromEdgeSet
            (↑(C.filter fun f => edgeOrder.lt f s(a, b)) : Set (Sym2 V))).Reachable a b :=
        reachable_filter_lt_of_not_canonicalDrops_of_mem heC hnotDropC
      have hreachCanon :
          (fromEdgeSet
            (↑(canonicalTreeEdges edgeOrder
                (C.filter fun f => edgeOrder.lt f s(a, b))) : Set (Sym2 V))).Reachable a b :=
        (reachable_fromEdgeSet_canonicalTreeEdges_iff
          edgeOrder (C.filter fun f => edgeOrder.lt f s(a, b)) a b).mpr hreachC
      have hprefix_eq :
          canonicalTreeEdges edgeOrder (C.filter fun f => edgeOrder.lt f s(a, b)) =
            T.filter fun f => edgeOrder.lt f s(a, b) := by
        rw [canonicalTreeEdges_filter_order_lt, hcanon]
      have hreachT :
          (fromEdgeSet
            (↑(T.filter fun f => edgeOrder.lt f s(a, b)) : Set (Sym2 V))).Reachable a b := by
        rwa [hprefix_eq] at hreachCanon
      have hlt_insert :
          (insert s(a, b) T).filter (fun f => edgeOrder.lt f s(a, b)) =
            T.filter fun f => edgeOrder.lt f s(a, b) := by
        ext x
        by_cases hxe : x = s(a, b)
        · simp [hxe, (@lt_irrefl (Sym2 V) edgeOrder.toPreorder _)]
        · simp [hxe]
      have hnotDropT : ¬canonicalDrops edgeOrder (insert s(a, b) T) s(a, b) := by
        have hreach_insert_prefix :
            (fromEdgeSet
              (↑((insert s(a, b) T).filter fun f => edgeOrder.lt f s(a, b)) :
                Set (Sym2 V))).Reachable a b := by
          simpa [hlt_insert] using hreachT
        exact not_canonicalDrops_of_reachable_filter_lt
          (edgeOrder := edgeOrder) (C := insert s(a, b) T)
          (a := a) (b := b) (by simp) hreach_insert_prefix
      exact (mem_externalActiveEdges (G := G)).mpr ⟨hGedge, heT, hnotDropT⟩

/-- The canonical-tree fiber over `T` is contained in the interval
`T ⊆ C ⊆ T ∪ externalActiveEdges T`. -/
theorem canonicalTreeEdges_fiber_subset_Icc_externalActiveEdges
    {edgeOrder : LinearOrder (Sym2 V)} {T C : Finset (Sym2 V)}
    (hC : C ∈ G.connectedSpanningEdgeSubsetFinset)
    (hcanon : canonicalTreeEdges edgeOrder C = T) :
    C ∈ Finset.Icc T (T ∪ externalActiveEdges edgeOrder G T) := by
  rw [Finset.mem_Icc, and_comm]
  constructor
  · intro e heC
    by_cases heT : e ∈ T
    · exact Finset.mem_union_left _ heT
    · exact Finset.mem_union_right _ <|
        G.mem_externalActiveEdges_of_mem_canonicalTreeEdges_fiber hC hcanon heC heT
  · intro e heT
    have heCanon : e ∈ canonicalTreeEdges edgeOrder C := by
      simpa [hcanon] using heT
    exact canonicalTreeEdges_subset edgeOrder C heCanon

/-- The full Penrose fiber-interval theorem for the Kruskal canonical tree and external activity. -/
theorem canonicalTreeEdges_fiber_eq_Icc_externalActiveEdges
    (edgeOrder : LinearOrder (Sym2 V)) {T : Finset (Sym2 V)}
    (hT : T ∈ G.spanningTreeEdgeSubsetFinset) :
    G.connectedSpanningEdgeSubsetFinset.filter
        (fun C => canonicalTreeEdges edgeOrder C = T)
      = Finset.Icc T (T ∪ externalActiveEdges edgeOrder G T) := by
  ext C
  constructor
  · intro hC
    rw [Finset.mem_filter] at hC
    exact G.canonicalTreeEdges_fiber_subset_Icc_externalActiveEdges hC.1 hC.2
  · intro hC
    exact G.Icc_externalActiveEdges_subset_canonicalTreeEdges_fiber hT hC

/-- Penrose's tree-graph bound reduced to the Kruskal fiber theorem.

The canonical-tree map and activity disjointness hypotheses of
`abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset_of_intervalPartition` are discharged by
`canonicalTreeEdges_mem_spanningTreeEdgeSubsetFinset` and `disjoint_externalActiveEdges`.  The
remaining combinatorial input is the exact fiber interval
`T ⊆ C ⊆ T ∪ externalActiveEdges edgeOrder G T`. -/
theorem abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset_of_canonicalTreeEdges_fibers
    (edgeOrder : LinearOrder (Sym2 V))
    (hfib : ∀ T ∈ G.spanningTreeEdgeSubsetFinset,
        G.connectedSpanningEdgeSubsetFinset.filter
            (fun C => canonicalTreeEdges edgeOrder C = T)
          = Finset.Icc T (T ∪ externalActiveEdges edgeOrder G T)) :
    |G.ursellFunction| ≤ (G.spanningTreeEdgeSubsetFinset.card : ℤ) :=
  G.abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset_of_intervalPartition
    (cct := canonicalTreeEdges edgeOrder)
    (act := externalActiveEdges edgeOrder G)
    (fun _C hC => G.canonicalTreeEdges_mem_spanningTreeEdgeSubsetFinset edgeOrder hC)
    hfib
    (fun _T hT => G.disjoint_externalActiveEdges_of_mem_spanningTreeEdgeSubsetFinset edgeOrder hT)

/-- **Penrose / tree-graph bound** for a fixed edge order: the Ursell function is bounded by the
number of spanning trees. -/
theorem abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset_of_edgeOrder
    (edgeOrder : LinearOrder (Sym2 V)) :
    |G.ursellFunction| ≤ (G.spanningTreeEdgeSubsetFinset.card : ℤ) :=
  G.abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset_of_canonicalTreeEdges_fibers
    edgeOrder
    (fun _T hT =>
      G.canonicalTreeEdges_fiber_eq_Icc_externalActiveEdges edgeOrder hT)

/-- **Penrose / tree-graph bound**: the Ursell function is bounded by the number of spanning trees.
-/
theorem abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset :
    |G.ursellFunction| ≤ (G.spanningTreeEdgeSubsetFinset.card : ℤ) :=
  let edgeOrder : LinearOrder (Sym2 V) :=
    LinearOrder.lift' (Fintype.equivFin (Sym2 V)) (Fintype.equivFin (Sym2 V)).injective
  G.abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset_of_edgeOrder edgeOrder

/-- Penrose / tree-graph bound in the edge-subset count normal form. -/
theorem abs_ursellFunction_le_spanningTreeEdgeSubsetCount :
    |G.ursellFunction| ≤ (G.spanningTreeEdgeSubsetCount : ℤ) := by
  rw [spanningTreeEdgeSubsetCount]
  exact G.abs_ursellFunction_le_card_spanningTreeEdgeSubsetFinset

/-- Penrose / tree-graph bound in the graph-level spanning-tree count normal form. -/
theorem abs_ursellFunction_le_spanningTreeSubgraphCount :
    |G.ursellFunction| ≤ (G.spanningTreeSubgraphCount : ℤ) := by
  rw [← G.spanningTreeEdgeSubsetCount_eq_spanningTreeSubgraphCount]
  exact G.abs_ursellFunction_le_spanningTreeEdgeSubsetCount

/-- A kept Kruskal edge drops the component count of the running prefix by exactly one. -/
theorem card_connectedComponent_filter_lt_eq_filter_le_add_one_of_mem_canonicalTreeEdges
    {edgeOrder : LinearOrder (Sym2 V)} {C : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ canonicalTreeEdges edgeOrder C) :
    Fintype.card
        (fromEdgeSet (↑(C.filter fun f => edgeOrder.lt f e) : Set (Sym2 V))).ConnectedComponent =
      Fintype.card
          (fromEdgeSet (↑(C.filter fun f => edgeOrder.le f e) : Set (Sym2 V))).ConnectedComponent
        + 1 := by
  rw [mem_canonicalTreeEdges] at he
  have hprefix :
      C.filter (fun f => edgeOrder.le f e) =
        insert e (C.filter fun f => edgeOrder.lt f e) :=
    Finset.filter_order_le_eq_insert_filter_order_lt_of_mem edgeOrder he.1
  have hdrop :
      Fintype.card
          (fromEdgeSet
            (↑(insert e (C.filter fun f => edgeOrder.lt f e)) : Set (Sym2 V))).ConnectedComponent <
        Fintype.card
          (fromEdgeSet
            (↑(C.filter fun f => edgeOrder.lt f e) : Set (Sym2 V))).ConnectedComponent := by
    simpa [canonicalDrops, hprefix] using he.2
  have hexact :=
    card_connectedComponent_fromEdgeSet_eq_insert_add_one_of_lt
      hdrop
  simpa [hprefix] using hexact

end Kruskal

end SimpleGraph
