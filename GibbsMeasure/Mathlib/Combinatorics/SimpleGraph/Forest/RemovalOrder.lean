/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Components
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A removal order of a spanning tree

A spanning tree `T` of a finite set `B` of vertices (`treesOn B`) can be dismantled from any root
`ρ₀ ∈ B` by removing leaves: its `k = #T` edges can be listed as `{c l, p l}`, `l : Fin k`, so
that the children `c l` are distinct and differ from `ρ₀`, every parent `p l` is the root or a
later child, and `B` is the root together with the children. This is the order in which a leaf
recursion over the edges of a tree runs (see R. Diestel, *Graph Theory*, 5th ed., Graduate Texts
in Mathematics 173, Springer, 2017, Section 1.5: every tree with an edge has two leaves, the ends
of a longest path, and deleting a leaf leaves a tree).

* `SimpleGraph.IsAcyclic.exists_ne_existsUnique_adj`: an acyclic graph with finitely many edges
  and an edge has a vertex with exactly one neighbour away from any given vertex;
* `SimpleGraph.erase_mem_treesOn_erase`: removing a leaf `v` and its edge from a spanning tree of
  `B` gives a spanning tree of `B \ {v}`;
* `SimpleGraph.exists_removalOrder_of_mem_treesOn` and
  `SimpleGraph.exists_equiv_removalOrder_of_mem_treesOn` (**every spanning tree has a removal
  order from any root**), the second with an enumeration `Fin #T ≃ T` of the edges;
* `SimpleGraph.degree_ofEdges_eq_card_filter`: the degree of a vertex is the number of listed edges
  at it.

## Searches

Mathlib has the leaves of a tree on a whole vertex type (`IsTree.exists_ne_and_degree_eq_one`,
`Connected.induce_compl_singleton_of_degree_eq_one`) but no removal order; a tree of `treesOn B`
is not a tree on the vertex type unless `B` is everything, so the leaf step is proved here for
acyclic graphs. Declaration search for `removal`, `Leaf`, `treesOn_erase`, `existsUnique_adj`:
no hit in Mathlib's `Combinatorics/SimpleGraph` or in this library.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

variable {V : Type*}

/-- **A forest with an edge has a leaf away from any given vertex**: in an acyclic graph with
finitely many edges and an edge `a b`, for every vertex `x₀` some vertex `v ≠ x₀` has exactly one
neighbour. Both ends of a longest path have exactly one neighbour. -/
theorem IsAcyclic.exists_ne_existsUnique_adj {G : SimpleGraph V} (h : G.IsAcyclic)
    [Finite G.edgeSet] {a b : V} (hab : G.Adj a b) (x₀ : V) :
    ∃ v, v ≠ x₀ ∧ ∃! w, G.Adj v w := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have h1 : 1 ≤ p.length := by
    simpa [Adj.toWalk] using hmax a b _ (Walk.IsPath.of_adj hab)
  have key : ∀ {u' v' : V} (q : G.Walk u' v'), q.IsPath →
      (∀ (x y : V) (q' : G.Walk x y), q'.IsPath → q'.length ≤ q.length) → 1 ≤ q.length →
      ∃! w, G.Adj u' w := by
    intro u' v' q hq hqmax hq1
    have hnil : ¬ q.Nil := Walk.not_nil_iff_lt_length.2 (by omega)
    refine ⟨q.snd, q.adj_snd hnil, fun y hy ↦ ?_⟩
    by_cases hys : y ∈ q.support
    · exact h.eq_snd_of_adj_start hq hy hys
    · have hc := hqmax _ _ _ (hq.cons hys (h := hy.symm))
      rw [Walk.length_cons] at hc
      omega
  by_cases hu : u = x₀
  · have hv : v ≠ x₀ := by
      intro hv
      exact (Walk.not_nil_iff_lt_length.2 (by omega : 0 < p.length))
        (hp.nil_iff_eq.2 (hu.trans hv.symm))
    refine ⟨v, hv, key p.reverse hp.reverse (fun x y q' hq' ↦ ?_) ?_⟩
    · rw [Walk.length_reverse]
      exact hmax x y q' hq'
    · rw [Walk.length_reverse]
      exact h1
  · exact ⟨u, hu, key p hp hmax h1⟩

variable [DecidableEq V]

/-- **Removing a leaf from a spanning tree**: if `v` has exactly one neighbour `w` in a spanning
tree `T` of `B`, then `T` without the edge `{v, w}` is a spanning tree of `B \ {v}`. -/
theorem erase_mem_treesOn_erase {B : Finset V} {T : Finset (Sym2 V)} (hT : T ∈ treesOn B)
    {v w : V} (hu : ∃! x, (ofEdges T).Adj v x) (hw : (ofEdges T).Adj v w) :
    T.erase s(v, w) ∈ treesOn (B.erase v) := by
  obtain ⟨hF, hr⟩ := mem_treesOn.1 hT
  obtain ⟨hTB, hac⟩ := mem_forestsOn.1 hF
  have hadj : ∀ x, s(v, x) ∈ T → x = w := fun x hx ↦
    hu.unique ((fromEdgeSet_adj _).2 ⟨mem_coe.2 hx, fun hvx ↦
      (mem_pairsIn.1 (hTB hx)).2 (Sym2.mk_isDiag_iff.2 hvx)⟩) hw
  have hnot : ∀ e ∈ T.erase s(v, w), v ∉ e := by
    intro e he hve
    obtain ⟨hne, heT⟩ := mem_erase.1 he
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hve
    exact hne (by rw [hadj x heT])
  refine mem_treesOn.2 ⟨mem_forestsOn.2 ⟨fun e he ↦ ?_, IsAcyclic.anti
    (fromEdgeSet_mono (coe_subset.2 (erase_subset _ _))) hac⟩, fun a ha b hb ↦ ?_⟩
  · obtain ⟨hmem, hdiag⟩ := mem_pairsIn.1 (hTB (mem_erase.1 he).2)
    refine mem_pairsIn.2 ⟨fun x hx ↦ mem_erase.2 ⟨?_, hmem x hx⟩, hdiag⟩
    rintro rfl
    exact hnot e he hx
  · obtain ⟨hav, haB⟩ := mem_erase.1 ha
    obtain ⟨hbv, hbB⟩ := mem_erase.1 hb
    obtain ⟨q, hq⟩ := (hr a haB b hbB).exists_isPath
    have hvq : v ∉ q.support := hq.isTrail.not_mem_support_of_subsingleton_neighborSet
      hav.symm hbv.symm fun x hx y hy ↦ hu.unique hx hy
    refine (q.transfer (ofEdges (T.erase s(v, w))) fun e he ↦ ?_).reachable
    have heT := q.edges_subset_edgeSet he
    rw [ofEdges, edgeSet_fromEdgeSet] at heT ⊢
    refine ⟨mem_coe.2 (mem_erase.2 ⟨?_, mem_coe.1 heT.1⟩), heT.2⟩
    rintro rfl
    exact hvq (q.fst_mem_support_of_mem_edges he)

/-- **Every spanning tree has a removal order from any root.** If `T` is a spanning tree of `B`
with `k` edges and `ρ₀ ∈ B`, there are `c p : Fin k → V` listing the edges of `T` as
`{c l, p l}`, with distinct children `c l ≠ ρ₀`, every parent `p l` the root or a later child
`c l'`, `l < l'`, and `B = {ρ₀} ∪ c(Fin k)`. -/
theorem exists_removalOrder_of_mem_treesOn (ρ₀ : V) (k : ℕ) :
    ∀ {B : Finset V} {T : Finset (Sym2 V)}, T ∈ treesOn B → #T = k → ρ₀ ∈ B →
      ∃ c p : Fin k → V, univ.image (fun l ↦ s(c l, p l)) = T ∧ Injective c ∧
        (∀ l, c l ≠ ρ₀) ∧ (∀ l, p l = ρ₀ ∨ ∃ l', l < l' ∧ p l = c l') ∧
        insert ρ₀ (univ.image c) = B := by
  induction k with
  | zero =>
    intro B T hT hk hρ
    obtain rfl : T = ∅ := card_eq_zero.1 hk
    have hB : B = {ρ₀} := by
      ext b
      refine ⟨fun hb ↦ ?_, fun hb ↦ by rw [mem_singleton.1 hb]; exact hρ⟩
      have h := (mem_treesOn.1 hT).2 ρ₀ hρ b hb
      rw [ofEdges, coe_empty, fromEdgeSet_empty, reachable_bot] at h
      exact mem_singleton.2 h.symm
    refine ⟨Fin.elim0, Fin.elim0, by simp, injective_of_subsingleton _, fun l ↦ l.elim0,
      fun l ↦ l.elim0, ?_⟩
    rw [hB]
    simp
  | succ k ih =>
    intro B T hT hk hρ
    obtain ⟨hF, hr⟩ := mem_treesOn.1 hT
    obtain ⟨hTB, hac⟩ := mem_forestsOn.1 hF
    have hfin : Finite (ofEdges T).edgeSet := (T.finite_toSet.subset
      (by rw [ofEdges, edgeSet_fromEdgeSet]; exact Set.sdiff_subset)).to_subtype
    obtain ⟨a, b, hab⟩ : ∃ a b, (ofEdges T).Adj a b := by
      obtain ⟨e₀, he₀⟩ := card_pos.1 (by omega : 0 < #T)
      induction e₀ using Sym2.ind with
      | h a b => exact ⟨a, b, (fromEdgeSet_adj _).2 ⟨mem_coe.2 he₀, fun hab ↦
          (mem_pairsIn.1 (hTB he₀)).2 (Sym2.mk_isDiag_iff.2 hab)⟩⟩
    obtain ⟨v, hvρ, hu⟩ := hac.exists_ne_existsUnique_adj hab ρ₀
    obtain ⟨w, hw⟩ := hu.exists
    have hvw : v ≠ w := hw.ne
    have he₀T : s(v, w) ∈ T := mem_coe.1 ((fromEdgeSet_adj _).1 hw).1
    have hvB : v ∈ B := (mem_pairsIn.1 (hTB he₀T)).1 v (Sym2.mem_mk_left v w)
    have hwB : w ∈ B := (mem_pairsIn.1 (hTB he₀T)).1 w (Sym2.mem_mk_right v w)
    obtain ⟨c', p', himg, hc', hcρ', hp', hV'⟩ := ih (erase_mem_treesOn_erase hT hu hw)
      (by rw [card_erase_of_mem he₀T]; omega) (mem_erase.2 ⟨hvρ.symm, hρ⟩)
    have hc'B : ∀ m, c' m ∈ B.erase v := fun m ↦ by
      rw [← hV']
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ m))
    refine ⟨(Fin.cons v c' : Fin (k + 1) → V), (Fin.cons w p' : Fin (k + 1) → V), ?_,
      Fin.cons_injective_iff.2 ⟨?_, hc'⟩, fun l ↦ ?_, fun l ↦ ?_, ?_⟩
    · ext e
      rw [← insert_erase he₀T, mem_insert, ← himg]
      simp only [mem_image, mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      exact or_congr_left eq_comm
    · rintro ⟨m, hm⟩
      exact (mem_erase.1 (hc'B m)).1 hm
    · induction l using Fin.cases with
      | zero => simpa using hvρ
      | succ m => simpa using hcρ' m
    · induction l using Fin.cases with
      | zero =>
        have hw' : w ∈ insert ρ₀ (univ.image c') := by
          rw [hV']
          exact mem_erase.2 ⟨hvw.symm, hwB⟩
        rcases mem_insert.1 hw' with h | h
        · exact Or.inl (by simpa using h)
        · obtain ⟨m, -, hm⟩ := mem_image.1 h
          exact Or.inr ⟨m.succ, Fin.succ_pos m, by simpa using hm.symm⟩
      | succ m =>
        rcases hp' m with h | ⟨l', hl', h⟩
        · exact Or.inl (by simpa using h)
        · exact Or.inr ⟨l'.succ, Fin.succ_lt_succ_iff.2 hl', by simpa using h⟩
    · rw [← insert_erase hvB, ← hV']
      ext x
      simp only [mem_insert, mem_image, mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero,
        Fin.cons_succ, @eq_comm _ _ x]
      tauto

/-- **Every spanning tree has a removal order from any root, with an enumeration of its edges**:
for a spanning tree `T` of `B` and `ρ₀ ∈ B` there are `c p : Fin #T → V` and an enumeration
`e : Fin #T ≃ T` with `e l = {c l, p l}`, distinct children `c l ≠ ρ₀`, every parent `p l` the
root or a later child, and `B = {ρ₀} ∪ c(Fin #T)`. -/
theorem exists_equiv_removalOrder_of_mem_treesOn {B : Finset V} {T : Finset (Sym2 V)}
    (hT : T ∈ treesOn B) {ρ₀ : V} (hρ : ρ₀ ∈ B) :
    ∃ (c p : Fin #T → V) (e : Fin #T ≃ T), (∀ l, (e l : Sym2 V) = s(c l, p l)) ∧ Injective c ∧
      (∀ l, c l ≠ ρ₀) ∧ (∀ l, p l = ρ₀ ∨ ∃ l', l < l' ∧ p l = c l') ∧
      insert ρ₀ (univ.image c) = B := by
  obtain ⟨c, p, himg, hc, hcρ, hp, hV⟩ := exists_removalOrder_of_mem_treesOn ρ₀ #T hT rfl hρ
  have hmem : ∀ l, s(c l, p l) ∈ T := fun l ↦ by
    rw [← himg]
    exact mem_image.2 ⟨l, mem_univ l, rfl⟩
  have hinj : Injective fun l ↦ s(c l, p l) := by
    have h : #(univ.image fun l ↦ s(c l, p l)) = #(univ : Finset (Fin #T)) := by
      rw [himg, card_univ, Fintype.card_fin]
    exact fun l l' hl ↦ card_image_iff.1 h (mem_coe.2 (mem_univ l)) (mem_coe.2 (mem_univ l')) hl
  have hbij : Bijective fun l ↦ (⟨s(c l, p l), hmem l⟩ : T) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun l l' hl ↦ hinj ?_, ?_⟩
    · exact congrArg Subtype.val hl
    · rw [Fintype.card_fin, Fintype.card_coe]
  exact ⟨c, p, Equiv.ofBijective _ hbij, fun l ↦ rfl, hc, hcρ, hp, hV⟩

/-- **The degree of a vertex counts the listed edges at it**: if `e : Fin k ≃ T` lists the edges
of `T` as `{c l, p l}` with `c l ≠ p l`, the degree of `v` in the graph of `T` is the number of
`l` with `c l = v` or `p l = v`. -/
theorem degree_ofEdges_eq_card_filter {k : ℕ} {T : Finset (Sym2 V)} (e : Fin k ≃ T)
    {c p : Fin k → V} (he : ∀ l, (e l : Sym2 V) = s(c l, p l)) (hcp : ∀ l, c l ≠ p l) (v : V)
    [Fintype ((ofEdges T).neighborSet v)] :
    (ofEdges T).degree v = #(univ.filter fun l ↦ c l = v ∨ p l = v) := by
  have hs : ∀ l, c l = v ∨ p l = v → s(v, if c l = v then p l else c l) = (e l : Sym2 V) := by
    intro l hl
    rw [he l]
    split_ifs with h
    · rw [h]
    · rw [hl.resolve_left h, Sym2.eq_swap]
  rw [← card_neighborFinset_eq_degree]
  symm
  refine card_bij (fun l _ ↦ if c l = v then p l else c l) (fun l hl ↦ ?_)
    (fun l hl l' hl' h ↦ ?_) (fun w hw ↦ ?_)
  · have hne : v ≠ if c l = v then p l else c l := by
      split_ifs with h'
      · rw [← h']
        exact hcp l
      · exact Ne.symm h'
    rw [mem_neighborFinset]
    refine (fromEdgeSet_adj _).2 ⟨?_, hne⟩
    rw [hs l (mem_filter.1 hl).2]
    exact mem_coe.2 (e l).2
  · exact e.injective (Subtype.ext ((hs l (mem_filter.1 hl).2).symm.trans
      ((congrArg (fun x ↦ s(v, x)) h).trans (hs l' (mem_filter.1 hl').2))))
  · rw [mem_neighborFinset] at hw
    obtain ⟨hwT, hvw⟩ := (fromEdgeSet_adj _).1 hw
    have hl : s(c (e.symm ⟨s(v, w), mem_coe.1 hwT⟩), p (e.symm ⟨s(v, w), mem_coe.1 hwT⟩)) =
        s(v, w) := by
      rw [← he, Equiv.apply_symm_apply]
    rcases Sym2.eq_iff.1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, mem_filter.2 ⟨mem_univ _, Or.inl h1⟩, by simp [h1, h2]⟩
    · exact ⟨_, mem_filter.2 ⟨mem_univ _, Or.inr h2⟩, by simp [h1, Ne.symm hvw]⟩

end SimpleGraph
