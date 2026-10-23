/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Cayley's formula with degrees

This file counts the trees on a finite vertex type `V`, `n = Fintype.card V`, by their degrees.

## Main statements

* `SimpleGraph.card_isTree_degree_eq`: if `2 ≤ n`, `1 ≤ d v` for all `v` and
  `∑ v, d v = 2 * n - 2`, then the number of trees `T` on `V` with `T.degree v = d v` for all `v`,
  multiplied by `∏ v, (d v - 1)!`, is `(n - 2)!`.
* `SimpleGraph.card_isTree_degree_eq_multinomial`: the same count as a multinomial coefficient,
  `#{T | T.IsTree ∧ ∀ v, T.degree v = e v + 1} = Nat.multinomial univ e` if `∑ v, e v = n - 2`.
* `SimpleGraph.card_isTree_degree_eq_zero`: if `2 ≤ n` and `d` violates the hypotheses above,
  there is no such tree.
* `SimpleGraph.card_isTree`: **Cayley's formula**, there are `n ^ (n - 2)` trees on a nonempty `V`.

Leaf removal, for an arbitrary graph `G` and a vertex `i`:

* `SimpleGraph.isTree_iff_induce_compl_singleton_of_degree_eq_one`: if `G.degree i = 1`, then
  `G` is a tree iff `G.induce {i}ᶜ` is (with `SimpleGraph.IsAcyclic.of_induce_compl_singleton`
  and `SimpleGraph.connected_of_preconnected_induce_compl_singleton`);
* `SimpleGraph.degree_induce_compl_singleton_add`: deleting `i` lowers the degree of each
  neighbour of `i` by one and keeps the other degrees;
* `SimpleGraph.card_isTree_degree_eq_sum`: if `d i = 1` and `d` does not vanish, the trees with
  degrees `d` are counted by the trees on `{i}ᶜ` with degrees `Function.update d j (d j - 1)`,
  summed over `j ≠ i`.

## Proof

Strong induction on `n`, generalizing `V`. As `∑ v, d v < 2 * n`, some `i` has `d i = 1`. Deleting
`i` (`SimpleGraph.induce`) and gluing it back to `j` (`SimpleGraph.map` along the subtype
embedding, then `⊔ SimpleGraph.edge i j`) are inverse bijections between the trees on `V` with
degrees `d` in which `i` is adjacent to `j` and the trees on `{i}ᶜ` with degrees
`Function.update d j (d j - 1)` (`SimpleGraph.card_isTree_degree_adj_eq`). After multiplying by
`∏ v, (d v - 1)!`, the induction hypothesis on `{i}ᶜ` gives `(n - 3)! * (d j - 1)` for each `j`,
and these add up to `(n - 2)!` as `∑ j ≠ i, (d j - 1) = n - 2`. Cayley's formula follows by
sorting the trees by degree sequence and applying the multinomial theorem
`Finset.sum_pow_eq_sum_piAntidiag`.

## Searches

* Pinned Mathlib has no Cayley formula and no Prüfer code: `grep -ril 'cayley\|prufer\|prüfer'
  Mathlib/Combinatorics` finds only Cayley graphs (`Mathlib/Combinatorics/SimpleGraph/Cayley.lean`,
  `Mathlib/Combinatorics/Quiver/Schreier.lean`); `Prufer` elsewhere in Mathlib is the Prüfer
  group (`Mathlib/Dynamics/FixedPoints/Prufer.lean`) or a TODO on Prüfer domains.
* Mathlib has the deletion direction `SimpleGraph.Connected.induce_compl_singleton_of_degree_eq_one`
  and `SimpleGraph.IsAcyclic.induce`, but not the converse; it computes `(G.induce s).degree v`
  only when `G.neighborSet v ⊆ s` (`SimpleGraph.degree_induce_of_neighborSet_subset`).
* The GibbsMeasure tree has no Cayley formula
  (`grep -ril "cayley's formula\|prufer\|prüfer" GibbsMeasure`).
-/

@[expose] public section

open Finset Function
open scoped Nat

namespace SimpleGraph

section LeafRemoval

variable {V : Type*} {G : SimpleGraph V} {i j : V}

/-- A graph is acyclic if deleting a vertex with at most one neighbour leaves an acyclic graph. -/
theorem IsAcyclic.of_induce_compl_singleton (hi : (G.neighborSet i).Subsingleton)
    (h : (G.induce {i}ᶜ).IsAcyclic) : G.IsAcyclic := by
  classical
  intro v c hc
  by_cases hic : i ∈ c.support
  · have hc' := hc.rotate hic
    refine hc'.snd_ne_penultimate (hi ?_ ?_)
    · exact (c.rotate i hic).adj_snd hc'.not_nil
    · exact ((c.rotate i hic).adj_penultimate hc'.not_nil).symm
  · have hw : ∀ x ∈ c.support, x ∈ ({i}ᶜ : Set V) := fun x hx hxi ↦ hic (hxi ▸ hx)
    refine h (c.induce _ hw)
      (Walk.IsCycle.of_map (f := (Embedding.induce (G := G) {i}ᶜ).toHom) ?_)
    rw [Walk.map_induce]
    exact hc

/-- A graph is connected if deleting a vertex `i` that has a neighbour leaves a preconnected
graph. -/
theorem connected_of_preconnected_induce_compl_singleton
    (h : (G.induce {i}ᶜ).Preconnected) (hij : G.Adj i j) : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨j, fun v ↦ ?_⟩
  by_cases hv : v = i
  · exact hv ▸ hij.symm.reachable
  · exact (h ⟨j, hij.ne'⟩ ⟨v, hv⟩).map (Embedding.induce _).toHom

/-- A graph with a leaf `i` is a tree iff deleting `i` leaves a tree. -/
theorem isTree_iff_induce_compl_singleton_of_degree_eq_one [Fintype (G.neighborSet i)]
    (hi : G.degree i = 1) : G.IsTree ↔ (G.induce {i}ᶜ).IsTree := by
  refine ⟨fun h ↦ ⟨h.connected.induce_compl_singleton_of_degree_eq_one hi, h.isAcyclic.induce _⟩,
    fun h ↦ ?_⟩
  obtain ⟨j, hij, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hi
  exact ⟨connected_of_preconnected_induce_compl_singleton h.connected.preconnected hij,
    h.isAcyclic.of_induce_compl_singleton fun a ha b hb ↦ (hu a ha).trans (hu b hb).symm⟩

/-- Deleting a vertex `i` lowers the degree of each neighbour of `i` by one, and keeps the
degrees of the other vertices. -/
theorem degree_induce_compl_singleton_add [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : ↥({i}ᶜ : Set V)) :
    (G.induce {i}ᶜ).degree v + (if G.Adj v i then 1 else 0) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_map (Function.Embedding.subtype _), map_neighborFinset_induce]
  have : G.neighborFinset v ∩ ({i}ᶜ : Set V).toFinset = (G.neighborFinset v).erase i := by
    ext; simp [and_comm]
  rw [this]
  split_ifs with h
  · exact Finset.card_erase_add_one (by simpa using h)
  · rw [Finset.erase_eq_of_notMem (by simpa using h), add_zero]

/-- Gluing a new vertex `i` to `j` and deleting it again gives back the graph on `{i}ᶜ`. -/
theorem induce_compl_singleton_map_sup_edge (T : SimpleGraph ↥({i}ᶜ : Set V))
    (j : ↥({i}ᶜ : Set V)) :
    (T.map (Function.Embedding.subtype _) ⊔ edge i j).induce {i}ᶜ = T := by
  ext a b
  rw [induce_adj, sup_adj, edge_adj]
  have h1 : (T.map (Function.Embedding.subtype _)).Adj a b ↔ T.Adj a b := map_adj_apply
  rw [h1]
  have ha : (a : V) ≠ i := a.2
  have hb : (b : V) ≠ i := b.2
  simp [ha, hb]

/-- A graph in which `j` is the only neighbour of `i` is `G.induce {i}ᶜ` with `i` glued back to
`j`. -/
theorem map_induce_compl_singleton_sup_edge (hij : G.Adj i j) (hi : ∀ k, G.Adj i k → k = j) :
    (G.induce {i}ᶜ).map (Function.Embedding.subtype _) ⊔ edge i j = G := by
  ext a b
  simp only [sup_adj, map_adj, comap_adj, Function.Embedding.subtype_apply, edge_adj]
  constructor
  · rintro (⟨u, v, huv, rfl, rfl⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -⟩)
    · exact huv
    · exact hij
    · exact hij.symm
  · intro hab
    by_cases ha : a = i
    · subst ha
      exact Or.inr ⟨Or.inl ⟨rfl, hi b hab⟩, hab.ne⟩
    by_cases hb : b = i
    · subst hb
      exact Or.inr ⟨Or.inr ⟨hi a hab.symm, rfl⟩, hab.ne⟩
    exact Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩

/-- After gluing a new vertex `i` to `j`, the only neighbour of `i` is `j`. -/
theorem map_sup_edge_adj_self {T : SimpleGraph ↥({i}ᶜ : Set V)} {j : ↥({i}ᶜ : Set V)}
    {k : V} : (T.map (Function.Embedding.subtype _) ⊔ edge i j).Adj i k ↔ k = j := by
  rw [sup_adj, map_adj, edge_adj]
  constructor
  · rintro (⟨u, v, -, hu, -⟩ | ⟨(⟨-, rfl⟩ | ⟨-, rfl⟩), hne⟩)
    · exact absurd hu (Set.mem_compl_singleton_iff.mp u.2)
    · rfl
    · exact absurd rfl hne
  · rintro rfl
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, fun h ↦ Set.mem_compl_singleton_iff.mp j.2 h.symm⟩

end LeafRemoval

section Count

variable {V : Type*} [Fintype V] [DecidableEq V] {i : V}

open Classical in
/-- Deleting a leaf `i` adjacent to `j` from a tree with degrees `d` leaves a tree on `{i}ᶜ` with
degrees `Function.update d j (d j - 1)`. -/
theorem IsTree.induce_compl_singleton_degree {T : SimpleGraph V} (hT : T.IsTree) {d : V → ℕ}
    (hdeg : ∀ v, T.degree v = d v) (hi : d i = 1) {j : ↥({i}ᶜ : Set V)} (hij : T.Adj i j)
    {T' : SimpleGraph ↥({i}ᶜ : Set V)} (hT' : T.induce {i}ᶜ = T') :
    T'.IsTree ∧
      ∀ v, T'.degree v = update (fun v : ↥({i}ᶜ : Set V) ↦ d v) j (d j - 1) v := by
  subst hT'
  have hTi : T.degree i = 1 := (hdeg i).trans hi
  obtain ⟨k, -, hk⟩ := degree_eq_one_iff_existsUnique_adj.mp hTi
  refine ⟨(isTree_iff_induce_compl_singleton_of_degree_eq_one hTi).mp hT, fun v ↦ ?_⟩
  have h := degree_induce_compl_singleton_add (G := T) v
  rw [hdeg] at h
  by_cases hv : v = j
  · subst hv
    rw [ite_eq_left hij.symm] at h
    rw [update_self]
    exact Nat.eq_sub_of_add_eq h
  · rw [ite_eq_right fun h' ↦ hv (Subtype.ext ((hk _ h'.symm).trans (hk _ hij).symm)),
      add_zero] at h
    rw [update_of_ne hv]
    exact h

open Classical in
/-- If `j` is the only neighbour of `i` in `T` and `T.induce {i}ᶜ` is a tree with degrees
`Function.update d j (d j - 1)`, where `d` does not vanish and `d i = 1`, then `T` is a tree with
degrees `d`. -/
theorem isTree_degree_of_induce_compl_singleton {T : SimpleGraph V}
    {T' : SimpleGraph ↥({i}ᶜ : Set V)} (hTT' : T.induce {i}ᶜ = T') {d : V → ℕ}
    (hd : ∀ v, d v ≠ 0) (hi : d i = 1) {j : ↥({i}ᶜ : Set V)} (hij : T.Adj i j)
    (hu : ∀ k, T.Adj i k → k = j) (hT' : T'.IsTree)
    (hdeg : ∀ v, T'.degree v = update (fun v : ↥({i}ᶜ : Set V) ↦ d v) j (d j - 1) v) :
    T.IsTree ∧ ∀ v, T.degree v = d v := by
  subst hTT'
  have hTi : T.degree i = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨j, hij, hu⟩
  refine ⟨(isTree_iff_induce_compl_singleton_of_degree_eq_one hTi).mpr hT', fun v ↦ ?_⟩
  by_cases hvi : v = i
  · rw [hvi, hTi, hi]
  obtain ⟨w, rfl⟩ : ∃ w : ↥({i}ᶜ : Set V), (w : V) = v := ⟨⟨v, hvi⟩, rfl⟩
  have h := degree_induce_compl_singleton_add (G := T) w
  have e : (T.induce {i}ᶜ).degree w =
      update (fun v : ↥({i}ᶜ : Set V) ↦ d v) j (d j - 1) w := hdeg w
  rw [← h, e]
  by_cases hw : w = j
  · subst hw
    rw [update_self, ite_eq_left hij.symm,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hd _))]
  · rw [update_of_ne hw, ite_eq_right fun h' ↦ hw (Subtype.ext (hu _ h'.symm)), add_zero]

open Classical in
/-- If `d` does not vanish and `d i = 1`, the trees on `V` with degrees `d` in which `i` is
adjacent to `j` are as many as the trees on `{i}ᶜ` with degrees `Function.update d j (d j - 1)`:
delete the leaf `i`, or glue it back to `j`. -/
theorem card_isTree_degree_adj_eq {d : V → ℕ} (hd : ∀ v, d v ≠ 0) (hi : d i = 1)
    (j : ↥({i}ᶜ : Set V)) :
    #{T : SimpleGraph V | (T.IsTree ∧ ∀ v, T.degree v = d v) ∧ T.Adj i j} =
      #{T : SimpleGraph ↥({i}ᶜ : Set V) | T.IsTree ∧
        ∀ v, T.degree v = update (fun v : ↥({i}ᶜ : Set V) ↦ d v) j (d j - 1) v} := by
  refine card_nbij' (fun T ↦ T.induce {i}ᶜ)
    (fun T ↦ T.map (Function.Embedding.subtype _) ⊔ edge i j) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hT ⊢
    exact hT.1.1.induce_compl_singleton_degree hT.1.2 hi hT.2 rfl
  · intro T hT
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hT ⊢
    exact ⟨isTree_degree_of_induce_compl_singleton (induce_compl_singleton_map_sup_edge T j) hd
      hi (map_sup_edge_adj_self.mpr rfl) (fun _ ↦ map_sup_edge_adj_self.mp) hT.1 hT.2,
      map_sup_edge_adj_self.mpr rfl⟩
  · intro T hT
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hT
    obtain ⟨k, -, hk⟩ := degree_eq_one_iff_existsUnique_adj.mp ((hT.1.2 i).trans hi)
    exact map_induce_compl_singleton_sup_edge hT.2 fun l hl ↦ (hk l hl).trans (hk j hT.2).symm
  · intro T _
    exact induce_compl_singleton_map_sup_edge T j

open Classical in
/-- If `d i = 1`, the trees with degrees `d` are sorted by the neighbour `j` of the leaf `i`. -/
theorem card_isTree_degree_eq_sum_adj {d : V → ℕ} (hi : d i = 1) :
    #{T : SimpleGraph V | T.IsTree ∧ ∀ v, T.degree v = d v} =
      ∑ j : ↥({i}ᶜ : Set V),
        #{T : SimpleGraph V | (T.IsTree ∧ ∀ v, T.degree v = d v) ∧ T.Adj i j} := by
  rw [← card_biUnion]
  · congr 1
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    refine ⟨fun hT ↦ ?_, fun ⟨_, hT, _⟩ ↦ hT⟩
    obtain ⟨k, hk, -⟩ := degree_eq_one_iff_existsUnique_adj.mp ((hT.2 i).trans hi)
    exact ⟨⟨k, hk.ne'⟩, hT, hk⟩
  · intro j _ k _ hjk
    refine disjoint_filter.mpr fun T _ hT hT' ↦ hjk ?_
    obtain ⟨l, -, hl⟩ := degree_eq_one_iff_existsUnique_adj.mp ((hT.1.2 i).trans hi)
    exact Subtype.ext ((hl _ hT.2).trans (hl _ hT'.2).symm)

open Classical in
/-- **Leaf removal**: if `d` does not vanish and `d i = 1`, the number of trees on `V` with
degrees `d` is the sum over `j ≠ i` of the number of trees on `{i}ᶜ` with degrees
`Function.update d j (d j - 1)`. -/
theorem card_isTree_degree_eq_sum {d : V → ℕ} (hd : ∀ v, d v ≠ 0) (hi : d i = 1) :
    #{T : SimpleGraph V | T.IsTree ∧ ∀ v, T.degree v = d v} =
      ∑ j : ↥({i}ᶜ : Set V), #{T : SimpleGraph ↥({i}ᶜ : Set V) | T.IsTree ∧
        ∀ v, T.degree v = update (fun v : ↥({i}ᶜ : Set V) ↦ d v) j (d j - 1) v} := by
  rw [card_isTree_degree_eq_sum_adj hi]
  exact sum_congr rfl fun j _ ↦ card_isTree_degree_adj_eq hd hi j

end Count

open Classical in
/-- **Cayley's formula with degrees**: if `n = Fintype.card V ≥ 2`, `1 ≤ d v` for all `v` and
`∑ v, d v = 2 * n - 2`, then the number of trees `T` on `V` with `T.degree v = d v` for all `v`,
multiplied by `∏ v, (d v - 1)!`, is `(n - 2)!`. See `card_isTree_degree_eq_multinomial` for the
count as a multinomial coefficient. -/
theorem card_isTree_degree_eq {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℕ)
    (hV : 2 ≤ Fintype.card V) (hd : ∀ v, 1 ≤ d v)
    (hsum : ∑ v, d v = 2 * Fintype.card V - 2) :
    #{T : SimpleGraph V | T.IsTree ∧ ∀ v, T.degree v = d v} * ∏ v, (d v - 1)! =
      (Fintype.card V - 2)! := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := d) (g := fun _ ↦ 2)
    (by rw [sum_const, card_univ, smul_eq_mul]; omega)
  replace hi : d i = 1 := by have := hd i; omega
  have hP : ∏ v, (d v - 1)! = ∏ v : ↥({i}ᶜ : Set V), (d v - 1)! := by
    rw [Fintype.prod_eq_mul_prod_compl i, hi, Nat.sub_self, Nat.factorial_zero, one_mul]
    exact prod_subtype _ (fun x ↦ by simp) _
  have hS : ∑ v, d v = d i + ∑ v : ↥({i}ᶜ : Set V), d v := by
    rw [Fintype.sum_eq_add_sum_compl i]
    congr 1
    exact sum_subtype _ (fun x ↦ by simp) _
  have hcard : Fintype.card ↥({i}ᶜ : Set V) = n - 1 := by
    rw [Fintype.card_compl_set, Set.card_singleton, hn]
  rw [card_isTree_degree_eq_sum (fun v ↦ Nat.one_le_iff_ne_zero.mp (hd v)) hi, sum_mul, hP, hn]
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · -- `{i}ᶜ` is a single vertex `j` and the only graph on it is a tree with degree `0`.
    have : Subsingleton ↥({i}ᶜ : Set V) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨j⟩ : Nonempty ↥({i}ᶜ : Set V) := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty ↥({i}ᶜ : Set V) := ⟨j⟩
    have hj : d j = 1 := by rw [Fintype.sum_subsingleton _ j] at hS; omega
    rw [Fintype.sum_subsingleton _ j, Fintype.prod_subsingleton _ j, hj]
    simp only [Nat.sub_self, Nat.factorial_zero, mul_one]
    rw [card_eq_one]
    refine ⟨⊥, ?_⟩
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨.of_subsingleton, fun v ↦ ?_⟩⟩
    rw [Subsingleton.elim v j, update_self]
    by_contra h
    obtain ⟨w, hw⟩ := (T.degree_pos_iff_exists_adj j).mp (Nat.pos_of_ne_zero h)
    exact hw.ne (Subsingleton.elim _ _)
  · -- Each `j` contributes `(n - 3)! * (d j - 1)`, by the induction hypothesis on `{i}ᶜ`.
    have key : ∀ j : ↥({i}ᶜ : Set V), #{T : SimpleGraph ↥({i}ᶜ : Set V) | T.IsTree ∧
        ∀ v, T.degree v = update (fun v : ↥({i}ᶜ : Set V) ↦ d v) j (d j - 1) v} *
          ∏ v : ↥({i}ᶜ : Set V), (d v - 1)! = (n - 3)! * (d j - 1) := by
      intro j
      rcases (show d j = 1 ∨ 2 ≤ d j by have := hd j; omega) with hj | hj
      · -- A tree on at least two vertices has no vertex of degree `0`.
        rw [hj, Nat.sub_self, mul_zero, mul_eq_zero]
        left
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro T - ⟨hT, hdeg⟩
        have : Nontrivial ↥({i}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have := hT.connected.preconnected.degree_pos_of_nontrivial j
        rw [hdeg j, update_self] at this
        exact lt_irrefl 0 this
      have hQ : ∏ v : ↥({i}ᶜ : Set V), (d v - 1)! =
          (d j - 1)! * ∏ v ∈ univ \ {j}, (d v - 1)! :=
        prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j) _
      have hQ' : ∏ v ∈ univ \ {j},
          (update (fun v : ↥({i}ᶜ : Set V) ↦ d v) j (d j - 1) v - 1)! =
            ∏ v ∈ univ \ {j}, (d v - 1)! :=
        prod_congr rfl fun v hv ↦ by rw [update_of_ne (by simpa using hv)]
      have hS' : ∑ v : ↥({i}ᶜ : Set V), d v = d j + ∑ v ∈ univ \ {j}, d v :=
        sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ j) _
      have e := ih (n - 1) (by omega) (update (fun v : ↥({i}ᶜ : Set V) ↦ d v) j (d j - 1))
        (by omega) ?_ ?_ hcard
      · rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j), update_self, hQ', hcard,
          show n - 1 - 2 = n - 3 by omega] at e
        rw [hQ, ← Nat.mul_factorial_pred (by omega : d j - 1 ≠ 0), ← e]
        ac_rfl
      · intro v
        by_cases hv : v = j
        · rw [hv, update_self]; omega
        · rw [update_of_ne hv]; exact hd v
      · rw [sum_update_of_mem (mem_univ j), hcard]
        omega
    rw [sum_congr rfl fun j _ ↦ key j, ← mul_sum]
    have h1 : ∑ j : ↥({i}ᶜ : Set V), (d j - 1) + ∑ j : ↥({i}ᶜ : Set V), 1 =
        ∑ j : ↥({i}ᶜ : Set V), d j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hd j)
    rw [sum_const, card_univ, hcard, smul_eq_mul, mul_one] at h1
    rw [show ∑ j : ↥({i}ᶜ : Set V), (d j - 1) = n - 2 by omega,
      show n - 2 = n - 3 + 1 by omega, Nat.factorial_succ, mul_comm]

section Cayley

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The degrees of a tree on `n` vertices add up to `2 * n - 2`. -/
theorem IsTree.sum_degrees_eq [DecidableRel G.Adj] (hG : G.IsTree) :
    ∑ v, G.degree v = 2 * Fintype.card V - 2 := by
  rw [sum_degrees_eq_twice_card_edges, ← hG.card_edgeFinset]
  omega

open Classical in
/-- If `2 ≤ Fintype.card V`, there is no tree on `V` with degrees `d` unless `1 ≤ d v` for all `v`
and `∑ v, d v = 2 * Fintype.card V - 2`. -/
theorem card_isTree_degree_eq_zero [DecidableEq V] (d : V → ℕ) (hV : 2 ≤ Fintype.card V)
    (h : ¬((∀ v, 1 ≤ d v) ∧ ∑ v, d v = 2 * Fintype.card V - 2)) :
    #{T : SimpleGraph V | T.IsTree ∧ ∀ v, T.degree v = d v} = 0 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro T - ⟨hT, hdeg⟩
  refine h ⟨fun v ↦ ?_, ?_⟩
  · have := hT.connected.preconnected.degree_pos_of_nontrivial v
    rwa [hdeg] at this
  · rw [← hT.sum_degrees_eq]
    exact sum_congr rfl fun v _ ↦ (hdeg v).symm

open Classical in
/-- **Cayley's formula with degrees**, multinomial form: if `2 ≤ Fintype.card V` and
`∑ v, e v = Fintype.card V - 2`, there are `Nat.multinomial univ e` trees on `V` in which each
vertex `v` has degree `e v + 1`. -/
theorem card_isTree_degree_eq_multinomial [DecidableEq V] (hV : 2 ≤ Fintype.card V) (e : V → ℕ)
    (he : ∑ v, e v = Fintype.card V - 2) :
    #{T : SimpleGraph V | T.IsTree ∧ ∀ v, T.degree v = e v + 1} = Nat.multinomial univ e := by
  have hc := card_isTree_degree_eq (fun v ↦ e v + 1) hV (fun v ↦ by omega) (by
    rw [sum_add_distrib, he, sum_const, card_univ, smul_eq_mul, mul_one]
    omega)
  simp only [Nat.add_sub_cancel] at hc
  have hm := Nat.multinomial_spec univ e
  rw [he] at hm
  exact Nat.eq_of_mul_eq_mul_right (prod_pos fun v _ ↦ Nat.factorial_pos _)
    (hc.trans (hm.symm.trans (mul_comm _ _)))

open Classical in
/-- **Cayley's formula**: there are `n ^ (n - 2)` trees on a nonempty finite type with `n`
elements. -/
theorem card_isTree [DecidableEq V] [Nonempty V] :
    #{T : SimpleGraph V | T.IsTree} = Fintype.card V ^ (Fintype.card V - 2) := by
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hV | hV
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [show Fintype.card V - 2 = 0 by omega, pow_zero, card_eq_one]
    exact ⟨⊥, eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, .of_subsingleton⟩, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmaps : Set.MapsTo (fun T : SimpleGraph V ↦ fun v ↦ T.degree v - 1)
      ({T : SimpleGraph V | T.IsTree} : Finset _)
      (piAntidiag (univ : Finset V) (Fintype.card V - 2) : Set (V → ℕ)) := by
    intro T hT
    simp only [mem_coe, mem_filter, mem_univ, true_and, mem_piAntidiag, implies_true,
      and_true] at hT ⊢
    have h1 := hT.sum_degrees_eq
    have h2 : ∑ v, (T.degree v - 1) + ∑ v : V, 1 = ∑ v, T.degree v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ ↦
        Nat.sub_add_cancel (hT.connected.preconnected.degree_pos_of_nontrivial v)
    rw [sum_const, card_univ, smul_eq_mul, mul_one] at h2
    omega
  rw [card_eq_sum_card_fiberwise hmaps]
  have hpow := sum_pow_eq_sum_piAntidiag (univ : Finset V) (fun _ ↦ (1 : ℕ))
    (Fintype.card V - 2)
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, one_pow, prod_const_one] at hpow
  rw [hpow]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← card_isTree_degree_eq_multinomial hV e (mem_piAntidiag.mp he).1, filter_filter]
  refine congrArg card (filter_congr fun T _ ↦ and_congr_right fun hT ↦ ?_)
  rw [funext_iff]
  refine forall_congr' fun v ↦ ?_
  have := hT.connected.preconnected.degree_pos_of_nontrivial v
  omega

end Cayley

end SimpleGraph
