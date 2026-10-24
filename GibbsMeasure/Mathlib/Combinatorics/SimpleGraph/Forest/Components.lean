/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Interpolation
public import GibbsMeasure.Mathlib.Order.Partition.Mobius
public import Mathlib.Data.Finset.Sym
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CayleyTree
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CayleyFormula

/-!
# Components of forests and the exponential formula for forests

For a finite set `S` of vertices, `forestsOn S` are the acyclic sets of pairs of distinct vertices
of `S`, `treesOn S` those joining all of `S` (the spanning trees of `S`), and
`componentPartition S F : Finpartition S` the partition of `S` into the components of `F`
(`Finpartition.ofSetSetoid` of reachability).

* `restrictEdges_mem_treesOn`: the edges of a forest inside one of its components form a spanning
  tree of the component;
* `unionEdges_mem_forestsOn`, `components_unionEdges`, `restrictEdges_unionEdges`: conversely the
  union of spanning trees of the parts of a partition `π` is a forest with components `π`, whose
  restriction to each part is the given tree (`isAcyclic_unionEdges`: a cycle stays in one part);
* `sum_forestsOn_prod_components` (**the exponential formula for forests**, the forest-merging
  identity): for any weights `w`,
  `∑_F ∏_{B component of F} w(B, F|_B) = ∑_π ∏_{B ∈ π} ∑_{T spanning tree of B} w(B, T)`;
* `sum_treesOn_eq_cumulant`: hence, if `m t` is the forest sum on every nonempty `t ⊆ s`, the
  connected part of `m` at `s`, the cumulant transform `Finpartition.cumulant m s` of the
  partition lattice, is the sum over the spanning trees of `s`
  (`Finpartition.cumulant_eq_of_forall_eq_sum_prod`).
* `forestsAbove_empty_eq_forestsOn_univ`: the forests of the forest formula
  (`eq_sum_forest_setIntegral_iteratedFDeriv`) are the forests on the whole vertex set;
  `eq_sum_finpartition_prod_sum_treesOn` (**the connected tree expansion**): if the forest
  integrands of a smooth `f` with values in a commutative Banach algebra factor over the components
  of the forest, `f 1 = ∑_π ∏_{B ∈ π} ∑_{T spanning tree of B} w(B, T)`;
* `card_treesOn_univ_degree_eq`: Cayley's formula with degrees
  (`SimpleGraph.card_isTree_degree_eq`) for the edge-set trees `treesOn univ`, through
  `mem_treesOn_univ_iff` and the bijection `T ↦ ofEdges T`, `G ↦ G.edgeFinset`.

With the forest formula, a function whose forest integrands factor over the components of the
forest (as a Gaussian integral of a product of local factors with an interpolated covariance
that vanishes between components) is the partition sum of its tree sums, and its connected part
is the tree sum: the "connected tree expansion" of a logarithm.

## Searches

Mathlib `d13f23b7` has `Finpartition.ofSetSetoid`, `Finset.prod_univ_sum`,
`Finset.sum_fiberwise`, acyclicity and cycles (`Walk.isCycle_transfer`); no forest-component
bijection and no exponential formula. The carrier has the Möbius inversion of the partition lattice
(`Finpartition.cumulant`, `Order/Partition/Mobius.lean`) and the Mayer and Penrose expansions of
polymer gases (`ClusterExpansion/*`, `Penrose.lean`), which group edge sets of the incompatibility
graph, not forests.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The pairs of distinct vertices of `S`. -/
def pairsIn (S : Finset V) : Finset (Sym2 V) := S.sym2.filter fun e ↦ ¬ e.IsDiag

theorem mem_pairsIn {S : Finset V} {e : Sym2 V} :
    e ∈ pairsIn S ↔ (∀ v ∈ e, v ∈ S) ∧ ¬ e.IsDiag := by
  simp [pairsIn, Finset.mem_sym2_iff]

open Classical in
/-- The forests on `S`: acyclic sets of pairs of distinct vertices of `S`. -/
noncomputable def forestsOn (S : Finset V) : Finset (Finset (Sym2 V)) :=
  (pairsIn S).powerset.filter fun F ↦ (ofEdges F).IsAcyclic

theorem mem_forestsOn {S : Finset V} {F : Finset (Sym2 V)} :
    F ∈ forestsOn S ↔ F ⊆ pairsIn S ∧ (ofEdges F).IsAcyclic := by
  simp [forestsOn]

open Classical in
/-- The spanning trees of `S`: the forests on `S` joining all its vertices. -/
noncomputable def treesOn (S : Finset V) : Finset (Finset (Sym2 V)) :=
  (forestsOn S).filter fun F ↦ ∀ a ∈ S, ∀ b ∈ S, (ofEdges F).Reachable a b

theorem mem_treesOn {S : Finset V} {F : Finset (Sym2 V)} :
    F ∈ treesOn S ↔ F ∈ forestsOn S ∧ ∀ a ∈ S, ∀ b ∈ S, (ofEdges F).Reachable a b := by
  simp [treesOn]

/-- The edges of `F` inside `B`. -/
def restrictEdges (F : Finset (Sym2 V)) (B : Finset V) : Finset (Sym2 V) :=
  F.filter fun e ↦ e ∈ B.sym2

theorem mem_restrictEdges {F : Finset (Sym2 V)} {B : Finset V} {e : Sym2 V} :
    e ∈ restrictEdges F B ↔ e ∈ F ∧ ∀ v ∈ e, v ∈ B := by
  simp [restrictEdges, Finset.mem_sym2_iff]

open Classical in
/-- The components of a set of pairs `F` on `S`, as a partition of `S`. -/
noncomputable def componentPartition (S : Finset V) (F : Finset (Sym2 V)) : Finpartition S :=
  Finpartition.ofSetSetoid (ofEdges F).reachableSetoid S

open Classical in
theorem mem_part_components_iff {S : Finset V} {F : Finset (Sym2 V)} {a b : V} :
    b ∈ (componentPartition S F).part a ↔ a ∈ S ∧ b ∈ S ∧ (ofEdges F).Reachable a b :=
  Finpartition.mem_part_ofSetSetoid_iff_rel S

theorem adj_mem_of_mem_pairsIn {S : Finset V} {F : Finset (Sym2 V)} (hF : F ⊆ pairsIn S)
    {u w : V} (h : (ofEdges F).Adj u w) : u ∈ S ∧ w ∈ S := by
  have he := (mem_pairsIn.1 (hF ((fromEdgeSet_adj _).1 h).1)).1
  exact ⟨he u (Sym2.mem_mk_left u w), he w (Sym2.mem_mk_right u w)⟩

/-- A walk from a set closed under adjacency stays in the edges inside it. -/
theorem reachable_restrictEdges {F : Finset (Sym2 V)} {B : Finset V}
    (hB : ∀ u w, (ofEdges F).Adj u w → u ∈ B → w ∈ B) {b c : V} (hb : b ∈ B)
    (h : (ofEdges F).Reachable b c) : (ofEdges (restrictEdges F B)).Reachable b c := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | @cons u w x hadj p ih =>
    have hw := hB _ _ hadj hb
    refine Reachable.trans (Adj.reachable ((fromEdgeSet_adj _).2 ⟨?_, hadj.ne⟩)) (ih hw)
    refine mem_restrictEdges.2 ⟨((fromEdgeSet_adj _).1 hadj).1, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact hb
    · exact hw

open Classical in
theorem components_parts (S : Finset V) (F : Finset (Sym2 V)) :
    (componentPartition S F).parts = S.image fun a ↦ S.filter fun b ↦ (ofEdges F).Reachable a b :=
  Finpartition.ofSetSetoid_parts _ _

/-- **The edges of a forest inside one of its components form a spanning tree of it.** -/
theorem restrictEdges_mem_treesOn {S : Finset V} {F : Finset (Sym2 V)} (hF : F ∈ forestsOn S)
    {B : Finset V} (hB : B ∈ (componentPartition S F).parts) : restrictEdges F B ∈ treesOn B := by
  classical
  obtain ⟨hFS, hac⟩ := mem_forestsOn.1 hF
  rw [components_parts, Finset.mem_image] at hB
  obtain ⟨a, haS, rfl⟩ := hB
  have hclosed : ∀ u w, (ofEdges F).Adj u w →
      u ∈ S.filter (fun b ↦ (ofEdges F).Reachable a b) →
        w ∈ S.filter (fun b ↦ (ofEdges F).Reachable a b) := fun u w h hu ↦ by
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨(adj_mem_of_mem_pairsIn hFS h).2, hu.2.trans h.reachable⟩
  refine mem_treesOn.2 ⟨mem_forestsOn.2 ⟨fun e he ↦ ?_, ?_⟩, fun b hb c hc ↦ ?_⟩
  · obtain ⟨heF, heB⟩ := mem_restrictEdges.1 he
    exact mem_pairsIn.2 ⟨heB, (mem_pairsIn.1 (hFS heF)).2⟩
  · exact hac.anti (ofEdges_mono (Finset.filter_subset _ _))
  · have hbc : (ofEdges F).Reachable b c :=
      (Finset.mem_filter.1 hb).2.symm.trans (Finset.mem_filter.1 hc).2
    exact reachable_restrictEdges hclosed hb hbc

section Union

variable {S : Finset V} (π : Finpartition S) (T : π.parts → Finset (Sym2 V))

/-- The union of a family of edge sets indexed by the parts of a partition. -/
def unionEdges : Finset (Sym2 V) := univ.biUnion T

variable {π T}

theorem mem_unionEdges {e : Sym2 V} : e ∈ unionEdges π T ↔ ∃ B, e ∈ T B := by
  simp [unionEdges]

variable (hT : ∀ B : π.parts, T B ∈ treesOn (B : Finset V))
include hT

theorem endpoints_of_mem {B : π.parts} {e : Sym2 V} (he : e ∈ T B) : ∀ v ∈ e, v ∈ (B : Finset V) :=
  (mem_pairsIn.1 ((mem_forestsOn.1 (mem_treesOn.1 (hT B)).1).1 he)).1

theorem eq_of_mem_of_mem {B B' : π.parts} {e : Sym2 V} (he : e ∈ T B') {v : V} (hv : v ∈ e)
    (hvB : v ∈ (B : Finset V)) : B' = B :=
  Subtype.ext (π.eq_of_mem_parts B'.2 B.2 (endpoints_of_mem hT he v hv) hvB)

theorem adj_closed_unionEdges (B : π.parts) :
    ∀ u w, (ofEdges (unionEdges π T)).Adj u w → u ∈ (B : Finset V) → w ∈ (B : Finset V) := by
  intro u w h hu
  obtain ⟨B', he⟩ := mem_unionEdges.1 ((fromEdgeSet_adj _).1 h).1
  rw [← eq_of_mem_of_mem hT he (Sym2.mem_mk_left u w) hu]
  exact endpoints_of_mem hT he w (Sym2.mem_mk_right u w)

theorem unionEdges_subset_pairsIn : unionEdges π T ⊆ pairsIn S := by
  intro e he
  obtain ⟨B, heB⟩ := mem_unionEdges.1 he
  have h := mem_pairsIn.1 ((mem_forestsOn.1 (mem_treesOn.1 (hT B)).1).1 heB)
  exact mem_pairsIn.2 ⟨fun v hv ↦ π.le B.2 (h.1 v hv), h.2⟩

theorem restrictEdges_unionEdges (B : π.parts) : restrictEdges (unionEdges π T) B = T B := by
  ext e
  rw [mem_restrictEdges, mem_unionEdges]
  constructor
  · rintro ⟨⟨B', he⟩, heB⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [← eq_of_mem_of_mem hT he (Sym2.mem_mk_left x y) (heB x (Sym2.mem_mk_left x y))]
      exact he
  · intro he
    exact ⟨⟨B, he⟩, endpoints_of_mem hT he⟩

theorem reachable_unionEdges_iff {a b : V} (ha : a ∈ S) :
    (ofEdges (unionEdges π T)).Reachable a b ↔ b ∈ π.part a := by
  have hB : π.part a ∈ π.parts := π.part_mem.2 ha
  have haB : a ∈ π.part a := π.mem_part ha
  constructor
  · intro h
    by_contra hb
    exact not_reachable_of_adj_closed (S := (π.part a : Set V))
      (adj_closed_unionEdges hT (⟨π.part a, hB⟩ : π.parts)) haB hb h
  · intro hb
    have hT' := (mem_treesOn.1 (hT (⟨π.part a, hB⟩ : π.parts))).2 a haB b hb
    exact hT'.mono (ofEdges_mono fun e he ↦ mem_unionEdges.2 ⟨⟨π.part a, hB⟩, he⟩)

theorem isAcyclic_unionEdges : (ofEdges (unionEdges π T)).IsAcyclic := by
  intro v c hc
  have hne := hc.not_nil
  obtain ⟨e, he⟩ : ∃ e, e ∈ c.edges := by
    cases c with
    | nil => exact absurd Walk.Nil.nil hne
    | cons h p => exact ⟨_, List.mem_cons_self⟩
  have hvS : v ∈ S := by
    have := (adj_mem_of_mem_pairsIn (unionEdges_subset_pairsIn hT) (c.adj_snd hne)).1
    exact this
  set B : π.parts := ⟨π.part v, π.part_mem.2 hvS⟩
  have hclosed := adj_closed_unionEdges hT B
  have hsupp : ∀ x ∈ c.support, x ∈ (B : Finset V) := fun x hx ↦
    Walk.mem_of_adj_closed (S := ((B : Finset V) : Set V)) hclosed (c.takeUntil x hx)
      (π.mem_part hvS)
  have hedges : ∀ e ∈ c.edges, e ∈ (ofEdges (T B)).edgeSet := fun e he ↦ by
    have hU := c.edges_subset_edgeSet he
    rw [ofEdges, edgeSet_fromEdgeSet] at hU ⊢
    refine ⟨?_, hU.2⟩
    obtain ⟨B', heB'⟩ := mem_unionEdges.1 hU.1
    induction e using Sym2.ind with
    | _ x y =>
      rw [← eq_of_mem_of_mem hT heB' (Sym2.mem_mk_left x y)
        (hsupp x (c.fst_mem_support_of_mem_edges he))]
      exact heB'
  have hcyc := (Walk.isCycle_transfer (H := ofEdges (T B)) hedges).2 hc
  exact (mem_forestsOn.1 (mem_treesOn.1 (hT B)).1).2 _ hcyc

theorem unionEdges_mem_forestsOn : unionEdges π T ∈ forestsOn S :=
  mem_forestsOn.2 ⟨unionEdges_subset_pairsIn hT, isAcyclic_unionEdges hT⟩

theorem components_unionEdges : componentPartition S (unionEdges π T) = π := by
  classical
  ext t
  rw [components_parts, Finset.mem_image]
  have key : ∀ a ∈ S, S.filter (fun b ↦ (ofEdges (unionEdges π T)).Reachable a b) = π.part a :=
    fun a ha ↦ by
      ext b
      rw [Finset.mem_filter, reachable_unionEdges_iff hT ha]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨π.part_subset a h, h⟩⟩
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [key a ha]
    exact π.part_mem.2 ha
  · intro ht
    obtain ⟨a, ha, rfl⟩ := π.part_surjOn ht
    exact ⟨a, ha, key a ha⟩

end Union

theorem biUnion_restrictEdges_components {S : Finset V} {F : Finset (Sym2 V)}
    (hF : F ∈ forestsOn S) :
    unionEdges (componentPartition S F) (fun B ↦ restrictEdges F B) = F := by
  classical
  ext e
  rw [mem_unionEdges]
  constructor
  · rintro ⟨B, he⟩
    exact (mem_restrictEdges.1 he).1
  · intro he
    have hFS := (mem_forestsOn.1 hF).1
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : (ofEdges F).Adj x y :=
      (fromEdgeSet_adj _).2 ⟨he, fun h ↦ (mem_pairsIn.1 (hFS he)).2 (Sym2.mk_isDiag_iff.2 h)⟩
    obtain ⟨hx, hy⟩ := adj_mem_of_mem_pairsIn hFS hxy
    refine ⟨⟨(componentPartition S F).part x, (componentPartition S F).part_mem.2 hx⟩, ?_⟩
    refine mem_restrictEdges.2 ⟨he, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact (componentPartition S F).mem_part hx
    · exact mem_part_components_iff.2 ⟨hx, hy, hxy.reachable⟩

variable {R : Type*} [CommSemiring R]

/-- The forests on `S` with components `π` are the unions of spanning trees of the parts. -/
theorem sum_forestsOn_components_eq (S : Finset V) (π : Finpartition S)
    (w : Finset V → Finset (Sym2 V) → R) :
    ∑ F ∈ (forestsOn S).filter (fun F ↦ componentPartition S F = π),
        ∏ B ∈ π.parts, w B (restrictEdges F B) =
      ∏ B ∈ π.parts, ∑ T ∈ treesOn B, w B T := by
  classical
  rw [← Finset.prod_coe_sort, Finset.prod_univ_sum]
  refine Finset.sum_nbij' (fun F B ↦ restrictEdges F B) (fun T ↦ unionEdges π T) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hF, hπ⟩ := Finset.mem_filter.1 hF
    refine Fintype.mem_piFinset.2 fun B ↦ ?_
    exact restrictEdges_mem_treesOn hF (hπ ▸ B.2)
  · intro T hT
    have hT' := Fintype.mem_piFinset.1 hT
    exact Finset.mem_filter.2 ⟨unionEdges_mem_forestsOn hT', components_unionEdges hT'⟩
  · intro F hF
    obtain ⟨hF, hπ⟩ := Finset.mem_filter.1 hF
    have h := biUnion_restrictEdges_components hF
    subst hπ
    exact h
  · intro T hT
    funext B
    exact restrictEdges_unionEdges (Fintype.mem_piFinset.1 hT) B
  · intro F _
    rw [← Finset.prod_coe_sort]

/-- **The exponential formula for forests**: grouping the forests on `S` by their components,
`∑_F ∏_{B component of F} w(B, F|_B) = ∑_π ∏_{B ∈ π} ∑_{T spanning tree of B} w(B, T)`, the sum
over the partitions `π` of `S`. -/
theorem sum_forestsOn_prod_components (S : Finset V) (w : Finset V → Finset (Sym2 V) → R) :
    ∑ F ∈ forestsOn S, ∏ B ∈ (componentPartition S F).parts, w B (restrictEdges F B) =
      ∑ π : Finpartition S, ∏ B ∈ π.parts, ∑ T ∈ treesOn B, w B T := by
  classical
  rw [← Finset.sum_fiberwise (forestsOn S) (componentPartition S)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← sum_forestsOn_components_eq S π w]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [(Finset.mem_filter.1 hF).2]

/-- **The connected part is the tree sum**: if `m t` is the forest sum
`∑_F ∏_{B component of F} w(B, F|_B)` on every nonempty `t ⊆ s`, then the cumulant (connected
part) of `m` at `s` is the sum over the spanning trees of `s`. -/
theorem sum_treesOn_eq_cumulant {R : Type*} [CommRing R] {s : Finset V} (hs : s.Nonempty)
    (m : Finset V → R) (w : Finset V → Finset (Sym2 V) → R)
    (h : ∀ t ⊆ s, t.Nonempty →
      m t = ∑ F ∈ forestsOn t, ∏ B ∈ (componentPartition t F).parts, w B (restrictEdges F B)) :
    ∑ T ∈ treesOn s, w s T = Finpartition.cumulant m s :=
  Finpartition.cumulant_eq_of_forall_eq_sum_prod (κ := fun B ↦ ∑ T ∈ treesOn B, w B T) hs
    fun t hts ht ↦ (h t hts ht).trans (sum_forestsOn_prod_components t w)

theorem forestsAbove_empty_eq_forestsOn_univ [Fintype V] :
    forestsAbove (∅ : Finset (Sym2 V)) = forestsOn univ := by
  ext F
  rw [mem_forestsAbove, mem_forestsOn]
  constructor
  · rintro ⟨hd, -, hac⟩
    exact ⟨fun e he ↦ mem_pairsIn.2 ⟨fun v _ ↦ Finset.mem_univ v, hd e he⟩, hac⟩
  · rintro ⟨hF, hac⟩
    exact ⟨fun e he ↦ (mem_pairsIn.1 (hF he)).2, Finset.empty_subset _, hac⟩

section Fintype

variable [Fintype V]

open MeasureTheory Set
open scoped ContDiff

/-- **The connected tree expansion**: if the forest integrands of the forest formula for a smooth
`f` with values in a commutative Banach algebra factor over the components of the forest, with
factors `w B (F|_B)`, then `f 1 = ∑_π ∏_{B ∈ π} ∑_{T spanning tree of B} w(B, T)`. -/
theorem eq_sum_finpartition_prod_sum_treesOn {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {f : (Sym2 V → ℝ) → 𝔸} (hf : ContDiff ℝ ∞ f)
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) (w : Finset V → Finset (Sym2 V) → 𝔸)
    (hw : ∀ F ∈ forestsOn univ, ∫ h in Icc (0 : F → ℝ) 1,
        iteratedFDeriv ℝ #F f (forestInterpolation F (updateFinset 0 F h) 0)
          (fun l ↦ Pi.single (e F l : Sym2 V) 1) =
        ∏ B ∈ (componentPartition univ F).parts, w B (restrictEdges F B)) :
    f 1 = ∑ π : Finpartition (univ : Finset V), ∏ B ∈ π.parts, ∑ T ∈ treesOn B, w B T := by
  rw [eq_sum_forest_setIntegral_iteratedFDeriv hf e, forestsAbove_empty_eq_forestsOn_univ,
    ← sum_forestsOn_prod_components]
  exact Finset.sum_congr rfl hw

omit [DecidableEq V] [Fintype V] in
theorem ofEdges_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    ofEdges G.edgeFinset = G := by
  rw [ofEdges, coe_edgeFinset, fromEdgeSet_edgeSet]

omit [DecidableEq V] [Fintype V] in
theorem edgeFinset_ofEdges {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag)
    [Fintype (ofEdges T).edgeSet] : (ofEdges T).edgeFinset = T := by
  ext e
  rw [mem_edgeFinset, ofEdges, edgeSet_fromEdgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hT e h⟩⟩

theorem mem_treesOn_univ_iff [Nonempty V] {T : Finset (Sym2 V)} :
    T ∈ treesOn univ ↔ (∀ e ∈ T, ¬ e.IsDiag) ∧ (ofEdges T).IsTree := by
  rw [mem_treesOn, mem_forestsOn]
  constructor
  · rintro ⟨⟨hT, hac⟩, hr⟩
    exact ⟨fun e he ↦ (mem_pairsIn.1 (hT he)).2,
      ⟨(connected_iff_exists_forall_reachable _).2 ⟨Classical.arbitrary V,
        fun b ↦ hr _ (mem_univ _) b (mem_univ _)⟩, hac⟩⟩
  · rintro ⟨hd, htree⟩
    exact ⟨⟨fun e he ↦ mem_pairsIn.2 ⟨fun v _ ↦ mem_univ v, hd e he⟩, htree.isAcyclic⟩,
      fun a _ b _ ↦ htree.connected.preconnected a b⟩

open Classical in
/-- **Cayley's formula with degrees for the spanning trees of `univ`**, in the edge-set form of the
forest formula. -/
theorem card_treesOn_univ_degree_eq (d : V → ℕ) (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v)
    (hsum : ∑ v, d v = 2 * Fintype.card V - 2) :
    #{T ∈ treesOn (univ : Finset V) | ∀ v, (ofEdges T).degree v = d v} * ∏ v, (d v - 1).factorial =
      (Fintype.card V - 2).factorial := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [← card_isTree_degree_eq d hV hd hsum]
  congr 1
  refine Finset.card_nbij' (fun T ↦ ofEdges T) (fun G ↦ G.edgeFinset) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_filter] at hT ⊢
    exact ⟨Finset.mem_univ _, (mem_treesOn_univ_iff.1 hT.1).2, fun v ↦ by convert hT.2 v⟩
  · intro G hG
    rw [Finset.mem_coe, Finset.mem_filter] at hG ⊢
    refine ⟨mem_treesOn_univ_iff.2 ⟨fun e he ↦ ?_, by rw [ofEdges_edgeFinset]; exact hG.2.1⟩,
      ?_⟩
    · exact G.not_isDiag_of_mem_edgeSet ((mem_edgeFinset).1 he)
    · intro v
      convert hG.2.2 v using 2
      exact ofEdges_edgeFinset G
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_filter] at hT
    convert edgeFinset_ofEdges (mem_treesOn_univ_iff.1 hT.1).1
  · intro G _
    exact ofEdges_edgeFinset G

end Fintype

end SimpleGraph
