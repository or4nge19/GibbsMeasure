/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Mayer

/-!
# The polymer gas modulo a hole

**Grouping polymers by a key.** For a map `g : α → β` and a graph `G` on `β`, the graph
`G.clusterGraph g` makes `x ≠ y` incompatible when `g x = g y` or `G.Adj (g x) (g y)`. Its
independent families are those on which `g` is injective with `G`-independent image
(`SimpleGraph.isIndepSet_clusterGraph_iff`), and its partition function is that of `G` on the
image with the activities summed over the fibres
(`SimpleGraph.indepPartitionFunction_clusterGraph`).

**Hole polymers.** Let `H` be a graph on a finite set of blocks `B` and `S₀ ⊆ B` the hole. A
*hole polymer* (`SimpleGraph.HolePolymer`) is an `H`-connected block set `X ⊄ S₀` that contains
each `H`-connected component of `S₀` it meets (`SimpleGraph.HoleClosed`). Its *charged support*
is `X \ S₀` (`SimpleGraph.holeSupp`), and two hole polymers are incompatible iff their charged
supports meet: the graph `(⊥ : SimpleGraph B).overlapGraph.clusterGraph (holeSupp H S₀)`. Grouping
them by the charged support turns the gas of hole polymers into a gas of block sets
(`indepPartitionFunction_clusterGraph`). The size of a hole polymer is the Steiner size of its
charged support, `SimpleGraph.steinerCard H (X \ S₀)`: the least cardinality of an `H`-connected
block set containing it.

The block count `#(X \ S₀)` obeys no entropy bound (many polymers share the charged part and
differ by huge components of the hole), but the Steiner size does: a charged support of Steiner
size `n + 1` through a block `b` lies in a lattice animal of `n + 1` blocks through `b` (at most
`Δ ^ (2n) 2 ^ (n + 1)` choices, `SimpleGraph.card_animals_le`), and the hole polymers with a given
charged support `Y` are determined by the hole blocks adjacent to `Y` that they contain (at most
`2 ^ (Δ #Y)`, `SimpleGraph.card_filter_holeSupp_eq_le`).

* `SimpleGraph.sum_ite_mem_holeSupp_le`: `∑_{X ∋ b} ε e^{(κ' + α - κ) steinerCard (X \ S₀)} ≤ α`
  when `ε 2^{Δ+1} e^{-(κ - κ' - α)} / (1 - Δ² 2^{Δ+1} e^{-(κ - κ' - α)}) ≤ α`;
* `SimpleGraph.pe_hole`: **the polymer expansion with a hole**: for activities
  `‖K X‖ ≤ ε e^{-κ steinerCard (X \ S₀)}`, `Z = exp L`, `L = ∑_Y P(Y)` over charged supports,
  `∑_{Y ∋ b} ‖P(Y)‖ e^{κ' steinerCard Y} ≤ α`, `‖L‖ ≤ #(B \ S₀) α` and
  `e^{-#(B \ S₀) α} ≤ ‖Z‖ ≤ e^{#(B \ S₀) α}`. It is an instance of the carrier's
  Kotecký–Preiss criterion (`SimpleGraph.KoteckyPreissCriterion.of_entropy`,
  `SimpleGraph.KoteckyPreissCriterion.sum_norm_localClusterSum_mul_exp_le`).

Connectedness is not decidable, so the finiteness of the hole polymers enters as an instance
argument `[Fintype (H.HolePolymer S₀)]` (any instance, e.g. `Fintype.ofFinite`).

## Provenance

Ported from scottnarmstrong/balaban-lean `ed64dadd`, `Balaban/Polymer/Hole.lean` and the section
`Fiber` of `Balaban/Polymer/HoleOperator.lean` (`xi_fiber` ↦
`SimpleGraph.indepPartitionFunction_clusterGraph`, for an arbitrary graph `G` on the keys and a
finite family of polymers). Translation onto the carrier: the origin's `IsAnimal H X` is
`(H.induce X).Connected`, its `animals`, `card_animals_le` are the carrier's
(`GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Animal`), its `isAnimal_biUnion` is
`SimpleGraph.connected_induce_biUnion_of_connected_clusterGraph`, its gas
`Xi (shareBlock holeSupp)` is `indepPartitionFunction` of
`(⊥ : SimpleGraph B).overlapGraph.clusterGraph (holeSupp H S₀)`, and its `pe_sized` is the
carrier's Kotecký–Preiss criterion with the local bound. Renamings: `steiner` ↦ `steinerCard`,
`card_fibre_le` ↦ `card_filter_holeSupp_eq_le`, `card_hole_class_le` ↦
`card_filter_steinerCard_eq_le`, `sum_hole_le` ↦ `sum_ite_mem_holeSupp_le_sum_range`,
`entropy_hole` ↦ `sum_ite_mem_holeSupp_le`; `steiner_union_le` is stated for clusters with a
connected incompatibility graph.
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

/-! ### Grouping the polymers of a gas by a key -/

section Fiber

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

instance decidableRel_clusterGraph_adj (G : SimpleGraph β) [DecidableRel G.Adj] (g : α → β) :
    DecidableRel (G.clusterGraph g).Adj := fun x y =>
  decidable_of_iff' _ (clusterGraph_adj G g x y)

omit [DecidableEq α] in
/-- A family is independent in the cluster graph of `g` iff `g` is injective on it and its image
is independent. -/
theorem isIndepSet_clusterGraph_iff (G : SimpleGraph β) (g : α → β) {S : Finset α} :
    (G.clusterGraph g).IsIndepSet (S : Set α) ↔
      Set.InjOn g S ∧ G.IsIndepSet ((S.image g : Finset β) : Set β) := by
  constructor
  · intro h
    refine ⟨fun x hx x' hx' hxx => by_contra fun hne =>
      h hx hx' hne ((clusterGraph_adj _ _ _ _).2 ⟨hne, Or.inl hxx⟩), ?_⟩
    rintro _ hy _ hy' hyy hadj
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨x', hx', rfl⟩ := mem_image.1 (mem_coe.1 hy')
    exact h (mem_coe.2 hx) (mem_coe.2 hx') (fun h' => hyy (congrArg g h'))
      ((clusterGraph_adj _ _ _ _).2 ⟨fun h' => hyy (congrArg g h'), Or.inr hadj⟩)
  · rintro ⟨hinj, hind⟩ x hx x' hx' hne hadj
    rcases ((clusterGraph_adj _ _ _ _).1 hadj).2 with h | h
    · exact hne (hinj hx hx' h)
    · exact hind (mem_coe.2 (mem_image_of_mem g hx)) (mem_coe.2 (mem_image_of_mem g hx'))
        (fun h' => hne (hinj hx hx' h')) h

omit [DecidableEq α] in
open Classical in
/-- **Sum over the sections of a key**: the subfamilies `S ⊆ Λ` on which `g` is injective with
image `Γ` contribute `∏_{y ∈ Γ} ∑_{x ∈ Λ, g x = y} w x`. -/
theorem sum_powerset_injOn_image_eq_prod {R : Type*} [CommSemiring R] (g : α → β) (w : α → R)
    (Λ : Finset α) (Γ : Finset β) :
    ∑ S ∈ Λ.powerset.filter (fun S : Finset α => Set.InjOn g (S : Set α) ∧ S.image g = Γ),
        ∏ x ∈ S, w x =
      ∏ y ∈ Γ, ∑ x ∈ Λ with g x = y, w x := by
  classical
  induction Γ using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_eq_single ∅]
    · simp
    · intro S hS hne
      exact absurd (image_eq_empty.1 (mem_filter.1 hS).2.2) hne
    · intro h
      exact absurd (mem_filter.2 ⟨empty_mem_powerset _, by simp⟩) h
  | insert y Γ hy ih =>
    rw [prod_insert hy, ← ih, sum_mul_sum, ← sum_product']
    symm
    have hfib : ∀ {S : Finset α}, S ∈ Λ.powerset.filter
        (fun S : Finset α => Set.InjOn g (S : Set α) ∧ S.image g = Γ) →
        ∀ {x : α}, g x = y → x ∉ S := fun {S} hS {x} hxy hxS =>
      hy ((mem_filter.1 hS).2.2 ▸ hxy ▸ mem_image_of_mem g hxS)
    refine sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨x, S⟩ hp
      rw [mem_product] at hp
      obtain ⟨hx, hS⟩ := hp
      obtain ⟨hxΛ, hxy⟩ := mem_filter.1 hx
      obtain ⟨hSΛ, hinj, himg⟩ := mem_filter.1 hS
      have hxS := hfib hS hxy
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hxΛ (mem_powerset.1 hSΛ)), ?_,
        by rw [image_insert, hxy, himg]⟩
      rw [coe_insert, Set.injOn_insert (mem_coe.not.2 hxS)]
      refine ⟨hinj, fun ⟨x', hx', h⟩ => hy ?_⟩
      rw [← himg, ← hxy, ← h]
      exact mem_image_of_mem g hx'
    · rintro ⟨x, S⟩ hp ⟨x', S'⟩ hp' heq
      simp only [mem_product] at hp hp' heq
      obtain ⟨hx, hS⟩ := hp
      obtain ⟨hx', hS'⟩ := hp'
      have hxS : x ∉ S := hfib hS (mem_filter.1 hx).2
      have hxx : x = x' := by
        have : x ∈ insert x' S' := heq ▸ mem_insert_self x S
        rcases mem_insert.1 this with h | h
        · exact h
        · exact absurd h (hfib hS' (mem_filter.1 hx).2)
      subst hxx
      have hxS' : x ∉ S' := hfib hS' (mem_filter.1 hx').2
      have hSS : S = S' :=
        (erase_insert hxS).symm.trans ((congrArg (·.erase x) heq).trans (erase_insert hxS'))
      rw [hSS]
    · intro S hS
      obtain ⟨hSΛ, hinj, himg⟩ := mem_filter.1 hS
      obtain ⟨x, hxS, hxy⟩ := mem_image.1 (himg ▸ mem_insert_self y Γ)
      refine ⟨(x, S.erase x), ?_, insert_erase hxS⟩
      rw [mem_product]
      refine ⟨mem_filter.2 ⟨mem_powerset.1 hSΛ hxS, hxy⟩,
        mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 hSΛ)),
          hinj.mono (by simp), ?_⟩⟩
      ext z
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨x', ⟨hx'x, hx'S⟩, rfl⟩
        have : g x' ∈ insert y Γ := himg ▸ mem_image_of_mem g hx'S
        rcases mem_insert.1 this with h | h
        · exact absurd (hinj (mem_coe.2 hx'S) (mem_coe.2 hxS) (h.trans hxy.symm)) hx'x
        · exact h
      · intro hz
        have : z ∈ S.image g := himg ▸ mem_insert_of_mem hz
        obtain ⟨x', hx'S, rfl⟩ := mem_image.1 this
        exact ⟨x', ⟨fun h => hy (by rw [← hxy, ← h]; exact hz), hx'S⟩, rfl⟩
    · rintro ⟨x, S⟩ hp
      rw [mem_product] at hp
      rw [prod_insert (hfib hp.2 (mem_filter.1 hp.1).2)]

/-- **Grouping the polymers of a gas by a key.** The partition function of the cluster graph of
`g` on `Λ` is the partition function of `G` on `g '' Λ` with the activities summed over the
fibres of `g`. -/
theorem indepPartitionFunction_clusterGraph (G : SimpleGraph β) [DecidableRel G.Adj] (g : α → β)
    [DecidableRel (G.clusterGraph g).Adj] {R : Type*} [CommSemiring R] (w : α → R)
    (Λ : Finset α) :
    (G.clusterGraph g).indepPartitionFunction w Λ =
      G.indepPartitionFunction (fun y => ∑ x ∈ Λ with g x = y, w x) (Λ.image g) := by
  classical
  unfold indepPartitionFunction
  refine (sum_fiberwise_of_maps_to (g := fun S : Finset α => S.image g) ?_ _).symm.trans
    (sum_congr rfl fun Γ hΓ => ?_)
  · intro S hS
    obtain ⟨hSΛ, hind⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨mem_powerset.2 (image_subset_image (mem_powerset.1 hSΛ)),
      ((isIndepSet_clusterGraph_iff G g).1 hind).2⟩
  · rw [← sum_powerset_injOn_image_eq_prod]
    refine sum_congr (ext fun S => ?_) fun _ _ => rfl
    simp only [mem_filter, isIndepSet_clusterGraph_iff]
    constructor
    · rintro ⟨⟨hS, hinj, -⟩, himg⟩
      exact ⟨hS, hinj, himg⟩
    · rintro ⟨hS, hinj, himg⟩
      exact ⟨⟨hS, hinj, himg ▸ (mem_filter.1 hΓ).2⟩, himg⟩

end Fiber

/-! ### Hole polymers and the Steiner size -/

variable {B : Type*} (H : SimpleGraph B) (S₀ : Finset B)

/-- `X` contains every `H`-connected component of the hole `S₀` that it meets. -/
def HoleClosed (X : Finset B) : Prop :=
  ∀ a b, a ∈ S₀ → b ∈ S₀ → H.Adj a b → a ∈ X → b ∈ X

/-- The **hole polymers**: `H`-connected block sets not contained in the hole that contain or miss
each component of the hole. -/
abbrev HolePolymer :=
  {X : Finset B // (H.induce (X : Set B)).Connected ∧ ¬ X ⊆ S₀ ∧ H.HoleClosed S₀ X}

/-- The charged support of a hole polymer: its blocks outside the hole. -/
def holeSupp [DecidableEq B] (X : H.HolePolymer S₀) : Finset B := X.1 \ S₀

open Classical in
/-- The **Steiner size** of a block set: the least cardinality of an `H`-connected block set
containing it (`0` if there is none). -/
def steinerCard (Y : Finset B) : ℕ :=
  sInf {n | ∃ W : Finset B, (H.induce (W : Set B)).Connected ∧ Y ⊆ W ∧ #W = n}

variable {H S₀}

theorem steinerCard_spec {Y : Finset B}
    (h : ∃ W : Finset B, (H.induce (W : Set B)).Connected ∧ Y ⊆ W) :
    ∃ W : Finset B, (H.induce (W : Set B)).Connected ∧ Y ⊆ W ∧ #W = H.steinerCard Y := by
  obtain ⟨W, hW, hYW⟩ := h
  exact Nat.sInf_mem (s := {n | ∃ W : Finset B, (H.induce (W : Set B)).Connected ∧ Y ⊆ W ∧
    #W = n}) ⟨#W, W, hW, hYW, rfl⟩

theorem steinerCard_le {Y W : Finset B} (hW : (H.induce (W : Set B)).Connected) (hYW : Y ⊆ W) :
    H.steinerCard Y ≤ #W :=
  Nat.sInf_le ⟨W, hW, hYW, rfl⟩

theorem card_le_steinerCard {Y : Finset B}
    (h : ∃ W : Finset B, (H.induce (W : Set B)).Connected ∧ Y ⊆ W) : #Y ≤ H.steinerCard Y := by
  obtain ⟨W, -, hYW, hc⟩ := steinerCard_spec h
  rw [← hc]
  exact card_le_card hYW

variable [DecidableEq B]

theorem exists_connected_superset_holeSupp (X : H.HolePolymer S₀) :
    ∃ W : Finset B, (H.induce (W : Set B)).Connected ∧ H.holeSupp S₀ X ⊆ W :=
  ⟨X.1, X.2.1, sdiff_subset⟩

theorem holeSupp_nonempty (X : H.HolePolymer S₀) : (H.holeSupp S₀ X).Nonempty := by
  rw [holeSupp, sdiff_nonempty]
  exact X.2.2.1

theorem holeSupp_subset_sdiff (X : H.HolePolymer S₀) [Fintype B] :
    H.holeSupp S₀ X ⊆ univ \ S₀ :=
  sdiff_subset_sdiff (subset_univ _) le_rfl

/-- **Subadditivity of the Steiner size** along clusters whose members' sets overlap along a
connected graph. -/
theorem steinerCard_biUnion_le {n : ℕ} (Y : Fin (n + 1) → Finset B)
    (hY : ∀ i, ∃ W : Finset B, (H.induce (W : Set B)).Connected ∧ Y i ⊆ W)
    (G : SimpleGraph (Fin (n + 1))) (hG : G.Connected)
    (hadj : ∀ i j, G.Adj i j → ¬ Disjoint (Y i) (Y j)) :
    H.steinerCard (univ.biUnion Y) ≤ ∑ i, H.steinerCard (Y i) := by
  choose W hW hYW hWc using fun i => steinerCard_spec (hY i)
  have hc : (H.overlapGraph.clusterGraph W).Connected := by
    refine hG.mono fun i j hij => (clusterGraph_adj _ _ _ _).2 ⟨hij.ne, ?_⟩
    obtain ⟨b, hbi, hbj⟩ := Finset.not_disjoint_iff.1 (hadj i j hij)
    by_cases hWW : W i = W j
    · exact Or.inl hWW
    · exact Or.inr (overlapGraph_adj.2 ⟨hWW, b, hYW i hbi, b, hYW j hbj, Or.inl rfl⟩)
  calc H.steinerCard (univ.biUnion Y) ≤ #(univ.biUnion W) :=
        steinerCard_le (connected_induce_biUnion_of_connected_clusterGraph hW hc)
          (biUnion_mono fun i _ => hYW i)
    _ ≤ ∑ i, #(W i) := card_biUnion_le
    _ = ∑ i, H.steinerCard (Y i) := sum_congr rfl fun i _ => hWc i

section Fibre

omit [DecidableEq B] in
/-- A path inside a connected `X` from a hole block `v` to a block `y` outside the hole leaves the
hole at a block `z ∈ X ∩ S₀`, reachable from `v` inside the hole and adjacent to a block of
`X \ S₀`. -/
theorem exists_exit {X : Finset B} (hX : (H.induce (X : Set B)).Connected) {v : B} (hv : v ∈ X)
    (hvS : v ∈ S₀) {y : B} (hy : y ∈ X) (hyS : y ∉ S₀) :
    ∃ z, z ∈ X ∧ z ∈ S₀ ∧
      Relation.ReflTransGen (fun a b => a ∈ S₀ ∧ b ∈ S₀ ∧ H.Adj a b) v z ∧
      ∃ y', y' ∈ X ∧ y' ∉ S₀ ∧ H.Adj z y' := by
  have hpath := (connected_induce_iff_reflTransGen.1 hX).2 v (mem_coe.2 hv) y (mem_coe.2 hy)
  have key : ∀ w, Relation.ReflTransGen (fun a b => a ∈ (X : Set B) ∧ b ∈ (X : Set B) ∧
      H.Adj a b) v w →
      (∃ z, z ∈ X ∧ z ∈ S₀ ∧
        Relation.ReflTransGen (fun a b => a ∈ S₀ ∧ b ∈ S₀ ∧ H.Adj a b) v z ∧
        ∃ y', y' ∈ X ∧ y' ∉ S₀ ∧ H.Adj z y') ∨
      (w ∈ S₀ ∧ w ∈ X ∧ Relation.ReflTransGen (fun a b => a ∈ S₀ ∧ b ∈ S₀ ∧ H.Adj a b) v w) := by
    intro w hw
    induction hw with
    | refl => exact Or.inr ⟨hvS, hv, Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ih | ⟨hbS, hbX, hbr⟩
      · exact Or.inl ih
      · by_cases hcS : c ∈ S₀
        · exact Or.inr ⟨hcS, mem_coe.1 hbc.2.1, hbr.tail ⟨hbS, hcS, hbc.2.2⟩⟩
        · exact Or.inl ⟨b, hbX, hbS, hbr, c, mem_coe.1 hbc.2.1, hcS, hbc.2.2⟩
  rcases key y hpath with h | ⟨hyS', -, -⟩
  · exact h
  · exact absurd hyS' hyS

omit [DecidableEq B] in
theorem reflTransGen_hole_symm {a b : B}
    (h : Relation.ReflTransGen (fun a b => a ∈ S₀ ∧ b ∈ S₀ ∧ H.Adj a b) a b) :
    Relation.ReflTransGen (fun a b => a ∈ S₀ ∧ b ∈ S₀ ∧ H.Adj a b) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail m c _ hbc ih =>
    exact (Relation.ReflTransGen.single ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ :
      Relation.ReflTransGen (fun a b => a ∈ S₀ ∧ b ∈ S₀ ∧ H.Adj a b) c m).trans ih

variable [DecidableRel H.Adj]

variable (H S₀) in
/-- The hole blocks adjacent to a block set `Y`. -/
def holeNeighbors (Y : Finset B) : Finset B := S₀.filter fun z => ∃ y ∈ Y, H.Adj z y

theorem subset_of_inter_holeNeighbors_subset {X X' : H.HolePolymer S₀}
    (hsupp : H.holeSupp S₀ X = H.holeSupp S₀ X')
    (hN : X.1 ∩ H.holeNeighbors S₀ (H.holeSupp S₀ X) ⊆ X'.1) : X.1 ⊆ X'.1 := by
  intro v hv
  by_cases hvS : v ∈ S₀
  · obtain ⟨y, hy⟩ := holeSupp_nonempty X
    rw [holeSupp, mem_sdiff] at hy
    obtain ⟨z, hzX, hzS, hr, y', hy'X, hy'S, hadj⟩ := exists_exit X.2.1 hv hvS hy.1 hy.2
    have hzN : z ∈ X.1 ∩ H.holeNeighbors S₀ (H.holeSupp S₀ X) := by
      refine mem_inter.2 ⟨hzX, ?_⟩
      rw [holeNeighbors, mem_filter]
      exact ⟨hzS, y', by rw [holeSupp, mem_sdiff]; exact ⟨hy'X, hy'S⟩, hadj⟩
    have hzX' := hN hzN
    have key : ∀ w, Relation.ReflTransGen (fun a b => a ∈ S₀ ∧ b ∈ S₀ ∧ H.Adj a b) z w →
        w ∈ X'.1 := by
      intro w hw
      induction hw with
      | refl => exact hzX'
      | @tail b c _ hbc ih => exact X'.2.2.2 b c hbc.1 hbc.2.1 hbc.2.2 ih
    exact key v (reflTransGen_hole_symm hr)
  · have : v ∈ H.holeSupp S₀ X := by rw [holeSupp, mem_sdiff]; exact ⟨hv, hvS⟩
    rw [hsupp, holeSupp, mem_sdiff] at this
    exact this.1

/-- A hole polymer is determined by its charged support and the hole blocks adjacent to it that it
contains. -/
theorem holePolymer_ext {X X' : H.HolePolymer S₀} (hsupp : H.holeSupp S₀ X = H.holeSupp S₀ X')
    (hN : X.1 ∩ H.holeNeighbors S₀ (H.holeSupp S₀ X) =
      X'.1 ∩ H.holeNeighbors S₀ (H.holeSupp S₀ X)) : X = X' := by
  refine Subtype.ext (Finset.Subset.antisymm ?_ ?_)
  · exact subset_of_inter_holeNeighbors_subset hsupp (by rw [hN]; exact inter_subset_left)
  · refine subset_of_inter_holeNeighbors_subset hsupp.symm ?_
    rw [← hsupp, ← hN]
    exact inter_subset_left

variable [Fintype B] {Δ : ℕ}

omit [DecidableEq B] in
theorem card_holeNeighbors_le (hdeg : ∀ v, H.degree v ≤ Δ) (Y : Finset B) :
    #(H.holeNeighbors S₀ Y) ≤ Δ * #Y := by
  classical
  have hsub : H.holeNeighbors S₀ Y ⊆ Y.biUnion fun y => H.neighborFinset y := by
    intro z hz
    rw [holeNeighbors, mem_filter] at hz
    obtain ⟨-, y, hy, hadj⟩ := hz
    exact mem_biUnion.2 ⟨y, hy, (mem_neighborFinset _ _ _).2 hadj.symm⟩
  calc #(H.holeNeighbors S₀ Y) ≤ #(Y.biUnion fun y => H.neighborFinset y) := card_le_card hsub
    _ ≤ ∑ y ∈ Y, #(H.neighborFinset y) := card_biUnion_le
    _ ≤ ∑ _y ∈ Y, Δ := sum_le_sum fun y _ => by
        rw [card_neighborFinset_eq_degree]; exact hdeg y
    _ = Δ * #Y := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The hole polymers with a given charged support `Y` are at most `2 ^ (Δ #Y)`: they are
determined by a subset of the hole blocks adjacent to `Y`. -/
theorem card_filter_holeSupp_eq_le [Fintype (H.HolePolymer S₀)] (hdeg : ∀ v, H.degree v ≤ Δ)
    (Y : Finset B) :
    #((univ : Finset (H.HolePolymer S₀)).filter fun X => H.holeSupp S₀ X = Y) ≤
      2 ^ (Δ * #Y) := by
  calc _ ≤ #(H.holeNeighbors S₀ Y).powerset := by
        refine card_le_card_of_injOn (fun X => X.1 ∩ H.holeNeighbors S₀ Y)
          (fun X _ => ?_) (fun X hX X' hX' h => ?_)
        · rw [mem_coe, mem_powerset]; exact inter_subset_right
        · rw [mem_coe, mem_filter] at hX hX'
          refine holePolymer_ext (hX.2.trans hX'.2.symm) ?_
          rw [hX.2]; exact h
    _ = 2 ^ #(H.holeNeighbors S₀ Y) := card_powerset _
    _ ≤ 2 ^ (Δ * #Y) := Nat.pow_le_pow_right (by norm_num) (card_holeNeighbors_le hdeg Y)

end Fibre

section Entropy

variable [Fintype B] [DecidableRel H.Adj] [Fintype (H.HolePolymer S₀)] {Δ : ℕ}

/-- The hole polymers through a block `b` with Steiner size `n + 1` are at most
`Δ ^ (2n) 2 ^ (n + 1) 2 ^ (Δ (n + 1))`. -/
theorem card_filter_steinerCard_eq_le (hdeg : ∀ v, H.degree v ≤ Δ) (b : B) (n : ℕ) :
    #(((univ : Finset (H.HolePolymer S₀)).filter fun X => b ∈ H.holeSupp S₀ X).filter
      fun X => H.steinerCard (H.holeSupp S₀ X) = n + 1) ≤
      Δ ^ (2 * n) * 2 ^ (n + 1) * 2 ^ (Δ * (n + 1)) := by
  classical
  set 𝒴 : Finset (Finset B) := (H.animals b (n + 1)).biUnion fun W => W.powerset with h𝒴
  have hmaps : ∀ X ∈ ((univ : Finset (H.HolePolymer S₀)).filter
      fun X => b ∈ H.holeSupp S₀ X).filter fun X => H.steinerCard (H.holeSupp S₀ X) = n + 1,
      H.holeSupp S₀ X ∈ 𝒴 := by
    intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    obtain ⟨W, hW, hYW, hWc⟩ := steinerCard_spec (exists_connected_superset_holeSupp X)
    rw [h𝒴, mem_biUnion]
    exact ⟨W, mem_animals.2 ⟨hYW hX.1, by rw [hWc, hX.2], hW⟩, mem_powerset.2 hYW⟩
  have hY𝒴 : ∀ Y ∈ 𝒴, #Y ≤ n + 1 := by
    intro Y hY
    rw [h𝒴, mem_biUnion] at hY
    obtain ⟨W, hW, hYW⟩ := hY
    exact (mem_animals.1 hW).2.1 ▸ card_le_card (mem_powerset.1 hYW)
  rw [card_eq_sum_card_fiberwise hmaps]
  calc _ ≤ ∑ _Y ∈ 𝒴, 2 ^ (Δ * (n + 1)) := by
        refine sum_le_sum fun Y hY => ?_
        calc _ ≤ #((univ : Finset (H.HolePolymer S₀)).filter fun X => H.holeSupp S₀ X = Y) := by
              refine card_le_card fun X hX => ?_
              simp only [mem_filter, mem_univ, true_and] at hX ⊢
              exact hX.2
          _ ≤ 2 ^ (Δ * #Y) := card_filter_holeSupp_eq_le hdeg Y
          _ ≤ 2 ^ (Δ * (n + 1)) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (hY𝒴 Y hY))
    _ = #𝒴 * 2 ^ (Δ * (n + 1)) := by rw [sum_const, smul_eq_mul]
    _ ≤ (Δ ^ (2 * n) * 2 ^ (n + 1)) * 2 ^ (Δ * (n + 1)) := by
        refine Nat.mul_le_mul_right _ ?_
        calc #𝒴 ≤ ∑ W ∈ H.animals b (n + 1), #W.powerset := card_biUnion_le
          _ = ∑ _W ∈ H.animals b (n + 1), 2 ^ (n + 1) := sum_congr rfl fun W hW => by
              rw [card_powerset, (mem_animals.1 hW).2.1]
          _ = #(H.animals b (n + 1)) * 2 ^ (n + 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ Δ ^ (2 * n) * 2 ^ (n + 1) := by
              refine Nat.mul_le_mul_right _ ?_
              simpa using card_animals_le hdeg b (n + 1)

/-- The entropy sum over the hole polymers through a block, layered by the Steiner size. -/
theorem sum_ite_mem_holeSupp_le_sum_range (hdeg : ∀ v, H.degree v ≤ Δ) (b : B) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) :
    ∑ X : H.HolePolymer S₀,
        (if b ∈ H.holeSupp S₀ X then f (H.steinerCard (H.holeSupp S₀ X)) else 0) ≤
      ∑ n ∈ range (Fintype.card B),
        ((Δ : ℝ) ^ (2 * n) * 2 ^ (n + 1) * 2 ^ (Δ * (n + 1))) * f (n + 1) := by
  classical
  rw [← sum_filter]
  have hpos : ∀ X : H.HolePolymer S₀, b ∈ H.holeSupp S₀ X →
      1 ≤ H.steinerCard (H.holeSupp S₀ X) := fun X hb =>
    (card_pos.2 ⟨b, hb⟩).trans_le (card_le_steinerCard (exists_connected_superset_holeSupp X))
  have hmaps : ∀ X ∈ (univ : Finset (H.HolePolymer S₀)).filter fun X => b ∈ H.holeSupp S₀ X,
      H.steinerCard (H.holeSupp S₀ X) - 1 ∈ range (Fintype.card B) := by
    intro X hX
    rw [mem_filter] at hX
    have h3 : H.steinerCard (H.holeSupp S₀ X) ≤ Fintype.card B :=
      (steinerCard_le X.2.1 sdiff_subset).trans (card_le_univ _)
    have h4 := hpos X hX.2
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun n _ => ?_
  have hterm : ∀ X ∈ ((univ : Finset (H.HolePolymer S₀)).filter
      fun X => b ∈ H.holeSupp S₀ X).filter fun X => H.steinerCard (H.holeSupp S₀ X) - 1 = n,
      f (H.steinerCard (H.holeSupp S₀ X)) = f (n + 1) := by
    intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    have h4 := hpos X hX.1
    congr 1
    omega
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have hcard : #(((univ : Finset (H.HolePolymer S₀)).filter fun X => b ∈ H.holeSupp S₀ X).filter
      fun X => H.steinerCard (H.holeSupp S₀ X) - 1 = n) ≤
      Δ ^ (2 * n) * 2 ^ (n + 1) * 2 ^ (Δ * (n + 1)) := by
    refine le_trans (le_of_eq ?_) (card_filter_steinerCard_eq_le (S₀ := S₀) hdeg b n)
    congr 1
    ext X
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hb, h⟩; exact ⟨hb, by have := hpos X hb; omega⟩
    · rintro ⟨hb, h⟩; exact ⟨hb, by omega⟩
  calc _ ≤ ((Δ ^ (2 * n) * 2 ^ (n + 1) * 2 ^ (Δ * (n + 1)) : ℕ) : ℝ) * f (n + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf _)
    _ = _ := by push_cast; ring

/-- **The entropy bound for hole polymers in the Steiner size**: if
`q = Δ² 2^{Δ+1} e^{-(κ - κ' - α)} < 1` and `ε 2^{Δ+1} e^{-(κ - κ' - α)} / (1 - q) ≤ α`, then the
hole polymers through every block `b` satisfy
`∑_{X ∋ b} ε e^{(κ' + α - κ) steinerCard (X \ S₀)} ≤ α`. -/
theorem sum_ite_mem_holeSupp_le (hdeg : ∀ v, H.degree v ≤ Δ) {ε κ κ' α : ℝ} (hε : 0 ≤ ε)
    (hq : (Δ : ℝ) ^ 2 * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) < 1)
    (hcond : ε * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) /
      (1 - (Δ : ℝ) ^ 2 * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α))) ≤ α) (b : B) :
    ∑ X : H.HolePolymer S₀, (if b ∈ H.holeSupp S₀ X then
      ε * Real.exp ((κ' + α - κ) * (H.steinerCard (H.holeSupp S₀ X) : ℝ)) else 0) ≤ α := by
  set q : ℝ := (Δ : ℝ) ^ 2 * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  refine (sum_ite_mem_holeSupp_le_sum_range (S₀ := S₀) hdeg b
    (fun n => ε * Real.exp ((κ' + α - κ) * (n : ℝ))) fun n => by positivity).trans ?_
  have h2 : ∀ n ∈ range (Fintype.card B),
      ((Δ : ℝ) ^ (2 * n) * 2 ^ (n + 1) * 2 ^ (Δ * (n + 1))) *
        (ε * Real.exp ((κ' + α - κ) * ((n + 1 : ℕ) : ℝ))) =
      ε * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) * q ^ n := by
    intro n _
    have eexp : Real.exp ((κ' + α - κ) * ((n + 1 : ℕ) : ℝ)) =
        Real.exp (-(κ - κ' - α)) * Real.exp (-(κ - κ' - α)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e2 : (2 : ℝ) ^ (n + 1) * 2 ^ (Δ * (n + 1)) = 2 ^ (Δ + 1) * (2 ^ (Δ + 1)) ^ n := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    have e3 : (Δ : ℝ) ^ (2 * n) = ((Δ : ℝ) ^ 2) ^ n := pow_mul _ _ _
    calc _ = ((Δ : ℝ) ^ 2) ^ n * ((2 : ℝ) ^ (n + 1) * 2 ^ (Δ * (n + 1))) *
          (ε * (Real.exp (-(κ - κ' - α)) * Real.exp (-(κ - κ' - α)) ^ n)) := by
          rw [e3, eexp]; ring
      _ = _ := by rw [e2, hqdef, mul_pow, mul_pow]; ring
  rw [sum_congr rfl h2, ← mul_sum]
  have h3 : ∑ i ∈ range (Fintype.card B), q ^ i ≤ (1 - q)⁻¹ :=
    sum_le_hasSum _ (fun i _ => by positivity) (hasSum_geometric_of_lt_one hq0 hq)
  calc ε * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) * ∑ i ∈ range (Fintype.card B), q ^ i
      ≤ ε * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ε * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) / (1 - q) := by rw [div_eq_mul_inv]
    _ ≤ α := hcond

omit [Fintype B] [DecidableRel H.Adj] [Fintype (H.HolePolymer S₀)] in
/-- Hole polymers that coincide or are incompatible have meeting charged supports. -/
theorem not_disjoint_holeSupp {X Y : H.HolePolymer S₀}
    (h : X = Y ∨ ((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).Adj X Y) :
    ¬ Disjoint (H.holeSupp S₀ X) (H.holeSupp S₀ Y) := by
  have hself : ∀ X : H.HolePolymer S₀, ¬ Disjoint (H.holeSupp S₀ X) (H.holeSupp S₀ X) :=
    fun X hd => (holeSupp_nonempty X).ne_empty (disjoint_self_iff_empty _ |>.1 hd)
  rcases h with rfl | h
  · exact hself X
  · rcases ((clusterGraph_adj _ _ _ _).1 h).2 with h | h
    · exact h ▸ hself X
    · obtain ⟨-, y, hy, z, hz, hyz⟩ := overlapGraph_adj.1 h
      rcases hyz with rfl | hyz
      · exact Finset.not_disjoint_iff.2 ⟨y, hy, hz⟩
      · exact hyz.elim

/-- **The polymer expansion with a hole**, with decay in the Steiner size. Let the activities of
the hole polymers satisfy `‖K X‖ ≤ ε e^{-κ steinerCard (X \ S₀)}`, with
`q = Δ² 2^{Δ+1} e^{-(κ - κ' - α)} < 1` and `ε 2^{Δ+1} e^{-(κ - κ' - α)} / (1 - q) ≤ α`, for a
block graph of degree at most `Δ`. Then for the gas of hole polymers incompatible when their
charged supports meet: `Z = exp L` with `L = ∑ₙ clusterTerm K n`, `L = ∑_Y P(Y)` over the charged
supports `Y`, `∑_{Y ∋ b} ‖P(Y)‖ e^{κ' steinerCard Y} ≤ α` for every block `b`,
`‖L‖ ≤ #(B \ S₀) α` and `e^{-#(B \ S₀) α} ≤ ‖Z‖ ≤ e^{#(B \ S₀) α}`. -/
theorem pe_hole (hdeg : ∀ v, H.degree v ≤ Δ) {ε κ κ' α : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hq : (Δ : ℝ) ^ 2 * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) < 1)
    (hcond : ε * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) /
      (1 - (Δ : ℝ) ^ 2 * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α))) ≤ α)
    (K : H.HolePolymer S₀ → ℂ)
    (hK : ∀ X, ‖K X‖ ≤ ε * Real.exp (-κ * (H.steinerCard (H.holeSupp S₀ X) : ℝ))) :
    ((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).indepPartitionFunction K
        univ = Complex.exp (∑' n,
          ((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).clusterTerm K univ n) ∧
    ∑' n, ((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).clusterTerm K univ n =
      ∑ Y ∈ (univ.biUnion (H.holeSupp S₀)).powerset,
        ((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).localClusterSum
          (H.holeSupp S₀) K univ Y ∧
    (∀ b : B, ∑ Y ∈ (univ.biUnion (H.holeSupp S₀)).powerset with b ∈ Y,
      ‖((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).localClusterSum
        (H.holeSupp S₀) K univ Y‖ * Real.exp (κ' * (H.steinerCard Y : ℝ)) ≤ α) ∧
    ‖∑' n, ((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).clusterTerm K univ n‖ ≤
      #(univ \ S₀) * α ∧
    Real.exp (-(#(univ \ S₀) * α)) ≤
      ‖((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).indepPartitionFunction K
        univ‖ ∧
    ‖((⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀)).indepPartitionFunction K
        univ‖ ≤ Real.exp (#(univ \ S₀) * α) := by
  classical
  set G := (⊥ : SimpleGraph B).overlapGraph.clusterGraph (H.holeSupp S₀) with hGdef
  set s : H.HolePolymer S₀ → ℝ := fun X => (H.steinerCard (H.holeSupp S₀ X) : ℝ) with hs
  have hα : 0 ≤ α := by
    refine le_trans ?_ hcond
    have : 0 < 1 - (Δ : ℝ) ^ 2 * 2 ^ (Δ + 1) * Real.exp (-(κ - κ' - α)) := by linarith
    positivity
  set W : H.HolePolymer S₀ → ℝ := fun X =>
    ε * Real.exp (-κ * s X) * Real.exp (κ' * (H.steinerCard (H.holeSupp S₀ X) : ℝ) + 0) with hW
  have hW0 : ∀ X, 0 ≤ W X := fun X => by positivity
  have hWexp : ∀ X, W X * Real.exp (α * #(H.holeSupp S₀ X)) ≤
      ε * Real.exp ((κ' + α - κ) * s X) := by
    intro X
    have h1 : (#(H.holeSupp S₀ X) : ℝ) ≤ s X := by
      simp only [hs]
      exact_mod_cast card_le_steinerCard (exists_connected_superset_holeSupp X)
    have h2 : α * (#(H.holeSupp S₀ X) : ℝ) ≤ α * s X := mul_le_mul_of_nonneg_left h1 hα
    rw [hW, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε
    simp only [hs, add_zero] at h2 ⊢
    nlinarith
  have hent := sum_ite_mem_holeSupp_le (S₀ := S₀) hdeg hε hq hcond
  have hent' : ∀ (b : B) (t : Finset (H.HolePolymer S₀)),
      ∑ X ∈ t with b ∈ H.holeSupp S₀ X, W X * Real.exp (α * #(H.holeSupp S₀ X)) ≤ α := by
    intro b t
    refine le_trans ?_ (hent b)
    rw [← sum_filter]
    calc ∑ X ∈ t with b ∈ H.holeSupp S₀ X, W X * Real.exp (α * #(H.holeSupp S₀ X))
        ≤ ∑ X ∈ univ.filter fun X => b ∈ H.holeSupp S₀ X,
            W X * Real.exp (α * #(H.holeSupp S₀ X)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
            fun X _ _ => by positivity
      _ ≤ ∑ X ∈ univ.filter fun X => b ∈ H.holeSupp S₀ X, ε * Real.exp ((κ' + α - κ) * s X) :=
          sum_le_sum fun X _ => hWexp X
  have hKP : G.KoteckyPreissCriterion W fun X => α * #(H.holeSupp S₀ X) :=
    KoteckyPreissCriterion.of_entropy (H.holeSupp S₀) holeSupp_nonempty
      (fun X Y h => not_disjoint_holeSupp (Or.inr h)) W hW0 hent'
  have hKW : ∀ X, ‖K X‖ ≤ W X := fun X => by
    refine (hK X).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_))
    positivity
  have hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → H.HolePolymer S₀), (G.clusterGraph X).Connected →
      κ' * (H.steinerCard (univ.biUnion fun i => H.holeSupp S₀ (X i)) : ℝ) ≤
        ∑ i, κ' * (H.steinerCard (H.holeSupp S₀ (X i)) : ℝ) + 0 * n := by
    intro n X hX
    have h := steinerCard_biUnion_le (H := H) (fun i => H.holeSupp S₀ (X i))
      (fun i => exists_connected_superset_holeSupp (X i)) (G.clusterGraph X) hX
      fun i j hij => not_disjoint_holeSupp ((clusterGraph_adj _ _ _ _).1 hij).2
    rw [zero_mul, add_zero, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hκ'
  have hloc := fun b => hKP.sum_norm_localClusterSum_mul_exp_le (H.holeSupp S₀)
    (κ₀ := fun X => ε * Real.exp (-κ * s X)) (fun Y => κ' * (H.steinerCard Y : ℝ)) le_rfl
    (fun Y => by positivity) hG3 (fun X => rfl) (fun X => hK X) univ b
  have hloc' : ∀ b : B, ∑ Y ∈ (univ.biUnion (H.holeSupp S₀)).powerset with b ∈ Y,
      ‖G.localClusterSum (H.holeSupp S₀) K univ Y‖ * Real.exp (κ' * (H.steinerCard Y : ℝ)) ≤
        α := fun b =>
    (hloc b).trans (hent' b univ)
  have hZ := hKP.indepPartitionFunction_eq_exp hKW univ
  have hL := hKP.tsum_clusterTerm_eq_sum_localClusterSum (H.holeSupp S₀) hKW univ
  have hnorm : ‖∑' n, G.clusterTerm K univ n‖ ≤ #(univ \ S₀) * α := by
    rw [hL]
    refine (norm_sum_localClusterSum_le_card_mul G (H.holeSupp S₀) K
      (fun X _ => holeSupp_nonempty X) (fun Y => κ' * (H.steinerCard Y : ℝ))
      (fun Y => by positivity) fun b _ => hloc' b).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hα
    exact_mod_cast card_le_card (biUnion_subset.2 fun X _ => holeSupp_subset_sdiff X)
  have hre := Complex.abs_re_le_norm (∑' n, G.clusterTerm K univ n)
  refine ⟨hZ, hL, hloc', hnorm, ?_, ?_⟩
  · rw [hZ, Complex.norm_exp]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hre).1])
  · rw [hZ, Complex.norm_exp]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hre).2])

end Entropy

end SimpleGraph
