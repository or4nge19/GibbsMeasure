/-
Copyright (c) 2026 Scott Armstrong, Amélie Loher. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher, Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Lattice animals: connected vertex sets containing a vertex

A *lattice animal* of size `n` rooted at `x` in a graph `G` is a finite vertex set `S` with
`x ∈ S`, `#S = n` and `G.induce S` connected. In a locally finite graph they form a finite family
`SimpleGraph.animals G x n` (`mem_animals`), and if every degree is at most `Δ` then

* `SimpleGraph.card_animals_le`: `#(animals G x n) ≤ Δ ^ (2 * (n - 1))`.

The proof encodes an animal by a walk: every connected `S ∋ x` is the vertex set of a walk of
length `2 * (#S - 1)` from `x` (`SimpleGraph.exists_walk_support_toFinset_eq`; remove a vertex
whose removal keeps `S` connected, walk the rest, and reattach the vertex by a back-and-forth
detour `Walk.exists_detour`), and there are at most `Δ ^ L` pairs (endpoint, vertex set) of walks
of length `L` from `x` (`card_walkSupports_le`).

## Provenance

Ported from scottnarmstrong/Frohlich-Spencer (Apache 2.0, Scott Armstrong and Amélie Loher),
`FroehlichSpencer/Infra/Combinatorics/Animals.lean` at `e01623b`, into the namespace
`SimpleGraph`. The origin's `private` helpers are public here: `walkSupports`,
`card_walkSupports_le`, `mem_walkSupports` (now `Walk.mem_walkSupports`), `exists_detour` (now
`Walk.exists_detour`), `exists_adj_mem_of_connected` (now `exists_adj_mem_of_connected_induce`,
for a nontrivial set) and `exists_walk_of_connected` (now `exists_walk_support_toFinset_eq`,
stated with `#S - 1`). The origin's Euclidean nearest-neighbour graph on `ℤ^ν` is not ported:
the nearest-neighbour graph here is `MeasureTheory.GibbsMeasure.latticeGraph`, the Cayley graph
of the unit steps (`latticeGraph_eq_addCayley`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-! ### Walks from a vertex: endpoints and vertex sets -/

section WalkSupports

variable [DecidableEq V] [G.LocallyFinite]

/-- The pairs `(w, p.support.toFinset)` of the walks `p` of length `L` from `x` to some `w`
(`Walk.mem_walkSupports`), built by prepending a step `x → y` to the walks of length `L - 1`
from each neighbour `y`. -/
def walkSupports : V → ℕ → Finset (V × Finset V)
  | x, 0 => {(x, {x})}
  | x, L + 1 => (G.neighborFinset x).biUnion fun y =>
      (walkSupports y L).image fun p => (p.1, insert x p.2)

/-- **At most `Δ ^ L` endpoint–vertex-set pairs of walks of length `L`** in a graph of degree at
most `Δ`. -/
theorem card_walkSupports_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (L : ℕ) (x : V) :
    (G.walkSupports x L).card ≤ Δ ^ L := by
  induction L generalizing x with
  | zero => simp [walkSupports]
  | succ L ih =>
    rw [walkSupports]
    calc _ ≤ ∑ y ∈ G.neighborFinset x, ((G.walkSupports y L).image
            fun p => (p.1, insert x p.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ G.neighborFinset x, Δ ^ L :=
          Finset.sum_le_sum fun y _ => (Finset.card_image_le).trans (ih y)
      _ = G.degree x * Δ ^ L := by
          rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
      _ ≤ Δ ^ (L + 1) := by
          rw [pow_succ, mul_comm (Δ ^ L)]
          exact Nat.mul_le_mul_right _ (hΔ x)

variable {G}

/-- The endpoint and the vertex set of a walk of length `L` from `x` form a pair of
`G.walkSupports x L`. -/
theorem Walk.mem_walkSupports {x w : V} (p : G.Walk x w) :
    (w, p.support.toFinset) ∈ G.walkSupports x p.length := by
  induction p with
  | nil => simp [walkSupports]
  | @cons a b c h p ih =>
    rw [Walk.length_cons, walkSupports, Finset.mem_biUnion]
    refine ⟨b, (mem_neighborFinset _ _ _).2 h, Finset.mem_image.2 ⟨_, ih, ?_⟩⟩
    simp [Walk.support_cons]

end WalkSupports

/-! ### Encoding a connected set by a walk -/

variable {G}

/-- **A back-and-forth detour.** If a walk `q` visits `a` and `u` is a neighbour of `a`, then
inserting `a → u → a` at a visit of `a` gives a walk with the same ends, two more steps, and
vertex set `insert u q.support`. -/
theorem Walk.exists_detour [DecidableEq V] {x e a u : V} (q : G.Walk x e) (ha : a ∈ q.support)
    (h : G.Adj a u) : ∃ p : G.Walk x e, p.length = q.length + 2 ∧
      p.support.toFinset = insert u q.support.toFinset := by
  induction q with
  | @nil x' =>
    have hax : a = x' := by simpa using ha
    subst hax
    refine ⟨Walk.cons h (Walk.cons h.symm Walk.nil), by simp, ?_⟩
    ext t; simp
  | @cons x' b c hxb q ih =>
    by_cases hax : a = x'
    · subst hax
      refine ⟨Walk.cons h (Walk.cons h.symm (Walk.cons hxb q)), by simp, ?_⟩
      ext t; simp
    · have haq : a ∈ q.support := by
        have h' := ha
        simp only [Walk.support_cons, List.mem_cons] at h'
        tauto
      obtain ⟨p, hl, hs⟩ := ih haq
      refine ⟨Walk.cons hxb p, by simp [hl], ?_⟩
      ext t; simp [hs]; tauto

/-- In a connected induced subgraph on a set with at least two points, every point of the set
has a neighbour in the set. -/
theorem exists_adj_mem_of_connected_induce {s : Set V} (hc : (G.induce s).Connected)
    (hs : s.Nontrivial) {z : V} (hz : z ∈ s) : ∃ z' ∈ s, G.Adj z z' := by
  obtain ⟨a, ha, hza⟩ := hs.exists_ne z
  obtain ⟨p⟩ := hc.preconnected ⟨z, hz⟩ ⟨a, ha⟩
  cases p with
  | nil => exact absurd rfl hza.symm
  | @cons _ v _ hadj q => exact ⟨v.1, v.2, hadj⟩

/-- **A connected finite set is the vertex set of a walk of length `2 * (#S - 1)`** from any of
its points. -/
theorem exists_walk_support_toFinset_eq [DecidableEq V] {x : V} {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) (hx : x ∈ S) :
    ∃ (w : V) (p : G.Walk x w), p.length = 2 * (S.card - 1) ∧ p.support.toFinset = S := by
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := S.card_pos.2 ⟨x, hx⟩; omega⟩
  rw [hn, Nat.add_sub_cancel]
  induction n generalizing x S with
  | zero =>
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hn
    obtain rfl := Finset.mem_singleton.1 hx
    exact ⟨x, Walk.nil, by simp, by simp⟩
  | succ n ih =>
    have hnt : (S : Set V).Nontrivial := Finset.one_lt_card_iff_nontrivial.1 (by omega)
    have : Nontrivial (↥(S : Set V)) := hnt.coe_sort
    have : Finite (↥(S : Set V)) := inferInstance
    obtain ⟨u, hu⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
    have huS : u.1 ∈ S := u.2
    have hcard : (S.erase u.1).card = n + 1 := by rw [Finset.card_erase_of_mem huS]; omega
    let f : (G.induce (S : Set V)).induce {u}ᶜ →g G.induce ((S.erase u.1 : Finset V) : Set V) :=
      { toFun := fun v => ⟨v.1.1, by
          have := v.2
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at this
          simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
          exact ⟨v.1.2, fun h => this (Subtype.ext h)⟩⟩
        map_rel' := fun {a b} h => by simpa using h }
    have hf : Function.Surjective f := by
      rintro ⟨y, hy⟩
      have hy' : y ∈ S.erase u.1 := hy
      rw [Finset.mem_erase] at hy'
      exact ⟨⟨⟨y, hy'.2⟩, fun h => hy'.1 (congrArg Subtype.val h)⟩, rfl⟩
    have hconn' : (G.induce ((S.erase u.1 : Finset V) : Set V)).Connected := hu.map f hf
    by_cases hux : u.1 = x
    · rw [hux] at huS hcard
      obtain ⟨y, hyS, hxy⟩ := exists_adj_mem_of_connected_induce hconn hnt hx
      have hyx : y ≠ x := fun h => G.loopless.irrefl x (h ▸ hxy)
      have hyE : y ∈ S.erase x := Finset.mem_erase.2 ⟨hyx, hyS⟩
      obtain ⟨z, q, hlen, hsup⟩ := ih (hux ▸ hconn') hyE hcard
      have hzE : z ∈ S.erase x := by
        rw [← hsup]; simp
      obtain ⟨z', hz'S, hzz'⟩ :=
        exists_adj_mem_of_connected_induce hconn hnt (Finset.mem_of_mem_erase hzE)
      refine ⟨z', (Walk.cons hxy q).concat hzz', by simp [hlen]; omega, ?_⟩
      have hmem : ∀ t, t ∈ q.support ↔ t ∈ S.erase x := fun t => by rw [← hsup]; simp
      ext t
      simp only [Walk.support_concat, Walk.support_cons, List.mem_toFinset, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, hmem, Finset.mem_erase]
      constructor
      · rintro ((h | h) | h)
        · exact h ▸ hx
        · exact h.2
        · exact h ▸ hz'S
      · intro h
        by_cases htx : t = x
        · exact Or.inl (Or.inl htx)
        · exact Or.inl (Or.inr ⟨htx, h⟩)
    · have hxE : x ∈ S.erase u.1 := Finset.mem_erase.2 ⟨fun h => hux h.symm, hx⟩
      obtain ⟨w, q, hlen, hsup⟩ := ih hconn' hxE hcard
      obtain ⟨a, haS, hua⟩ := exists_adj_mem_of_connected_induce hconn hnt huS
      have haE : a ∈ S.erase u.1 :=
        Finset.mem_erase.2 ⟨fun h => G.loopless.irrefl u.1 (h ▸ hua), haS⟩
      have haq : a ∈ q.support := by rw [← List.mem_toFinset, hsup]; exact haE
      obtain ⟨p, hl, hs⟩ := q.exists_detour haq hua.symm
      refine ⟨w, p, by omega, ?_⟩
      rw [hs, hsup, Finset.insert_erase huS]

/-! ### Lattice animals -/

variable (G)

/-- In a locally finite graph there are finitely many connected vertex sets of a given
cardinality containing a given vertex. -/
theorem finite_setOf_connected_induce [G.LocallyFinite] (x : V) (n : ℕ) :
    {S : Finset V | x ∈ S ∧ S.card = n ∧ (G.induce (S : Set V)).Connected}.Finite := by
  classical
  refine Set.Finite.subset
    (((G.walkSupports x (2 * (n - 1))).image Prod.snd).finite_toSet) ?_
  rintro S ⟨hx, rfl, hconn⟩
  obtain ⟨w, p, hlen, hsup⟩ := exists_walk_support_toFinset_eq hconn hx
  have := p.mem_walkSupports
  rw [hlen, hsup] at this
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, this, rfl⟩)

/-- The **lattice animals** of size `n` rooted at `x`: the vertex sets `S` with `x ∈ S`,
`#S = n` and `G.induce S` connected (`mem_animals`). -/
noncomputable def animals [G.LocallyFinite] (x : V) (n : ℕ) : Finset (Finset V) :=
  (G.finite_setOf_connected_induce x n).toFinset

variable {G}

@[simp]
theorem mem_animals [G.LocallyFinite] {x : V} {n : ℕ} {S : Finset V} :
    S ∈ G.animals x n ↔ x ∈ S ∧ S.card = n ∧ (G.induce (S : Set V)).Connected := by
  simp [animals]

@[simp]
theorem animals_zero [G.LocallyFinite] (x : V) : G.animals x 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun S hS => by
    obtain ⟨hx, hc, -⟩ := mem_animals.1 hS
    simp [Finset.card_eq_zero.1 hc] at hx

/-- **The number of lattice animals.** In a graph of maximal degree at most `Δ` there are at
most `Δ ^ (2 * (n - 1))` connected vertex sets of cardinality `n` containing a given vertex. -/
theorem card_animals_le [G.LocallyFinite] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) (n : ℕ) :
    (G.animals x n).card ≤ Δ ^ (2 * (n - 1)) := by
  classical
  have hsub : G.animals x n ⊆ (G.walkSupports x (2 * (n - 1))).image Prod.snd := by
    intro S hS
    obtain ⟨hx, rfl, hconn⟩ := mem_animals.1 hS
    obtain ⟨w, p, hlen, hsup⟩ := exists_walk_support_toFinset_eq hconn hx
    have := p.mem_walkSupports
    rw [hlen, hsup] at this
    exact Finset.mem_image.2 ⟨_, this, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (G.walkSupports x (2 * (n - 1))).card := Finset.card_image_le
    _ ≤ Δ ^ (2 * (n - 1)) := G.card_walkSupports_le hΔ _ x

end SimpleGraph
