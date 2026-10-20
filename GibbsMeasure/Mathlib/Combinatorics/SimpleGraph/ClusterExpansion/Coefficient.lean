/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Penrose
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Pi

/-!
# Cluster coefficients of a polymer gas

For a graph `G` of incompatibilities on polymers `α` (as in `SimpleGraph.indepPartitionFunction`,
where a polymer is also incompatible with itself), a *cluster* is a tuple `X : Fin n → α`, with
repetitions allowed. Its incompatibility graph `G.clusterGraph X` joins two distinct positions
whose polymers coincide or are adjacent in `G`, and its **cluster coefficient** is the Ursell
function of that graph,

`G.clusterCoeff X = φᵀ(X) = ∑_{E ⊆ E(G.clusterGraph X), connected spanning} (-1) ^ #E`,

the coefficient of `∏ w (X i) / n!` in the cluster series `L` of the partition function,
`Z = exp L` (CMP 116 (2.12); `SimpleGraph.KoteckyPreissCriterion.indepPartitionFunction_eq_exp`).

* `SimpleGraph.neg_one_pow_mul_clusterCoeff_nonneg`, `SimpleGraph.abs_clusterCoeff`: the sign,
  `|φᵀ(X)| = (-1) ^ n φᵀ(X)` for `n + 1` polymers;
* `SimpleGraph.clusterCoeff_comp_perm`: symmetry under permutations of the positions;
* `SimpleGraph.clusterCoeff_eq_zero_of_not_connected`: only connected clusters contribute;
* `SimpleGraph.abs_clusterCoeff_le_spanningTreeEdgeSubsetCount`: **Penrose's tree-graph
  inequality**, `|φᵀ(X)|` is at most the number of spanning trees of `G.clusterGraph X`, and
  `SimpleGraph.abs_clusterCoeff_le_card_filter_spanningTreeEdgeSubsetFinset`: at most the number
  of trees on the positions whose every edge joins two incompatible polymers.

The namespace `SimpleGraph.ClusterExpansion` holds the rooted recursion behind the
Kotecký–Preiss bound: the sum over clusters with a distinguished first polymer `Y`,
`rootedSum G Y K N = ∑_{X'} φᵀ(Y, X') ∏ K (X' i)`, satisfies the convolution recursion
`rootedSum G Y K = blockRec (blockSum G Y K)` (`ClusterExpansion.rootedSum_eq`), where
`blockSum G Y K m` sums over the clusters of `m` polymers incompatible with `Y` at some position.
It comes from the vertex-removal recursion of the Ursell function (`SimpleGraph.ursellOn_insert`)
at the root.

## Provenance

Ported from scottnarmstrong/balaban-lean (Apache 2.0, Scott Armstrong),
`Balaban/Polymer/Cluster.lean` at `7721834`, with the origin's incompatibility relation `inc`
replaced by `x = y ∨ G.Adj x y` for a graph `G` (the convention of
`SimpleGraph.indepPartitionFunction`), the cluster Ursell function by `SimpleGraph.ursellOn` of
`SimpleGraph.clusterGraph`, and renamings: `Fn` ↦ `frozen`, `merge` ↦ `merge`, `blkc` ↦
`blockSum`, `ZZ` ↦ `blockRec`, `Zr` ↦ `rootedOn`.
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {α : Type*} (G : SimpleGraph α)

/-- The incompatibility graph of a tuple of polymers: two distinct positions are adjacent iff
their polymers coincide or are adjacent in `G`. -/
def clusterGraph {ι : Type*} (X : ι → α) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (X i = X j ∨ G.Adj (X i) (X j))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm fun h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem clusterGraph_adj {ι : Type*} (X : ι → α) (i j : ι) :
    (G.clusterGraph X).Adj i j ↔ i ≠ j ∧ (X i = X j ∨ G.Adj (X i) (X j)) := Iff.rfl

open Classical in
/-- The **cluster coefficient** `φᵀ(X)` of a tuple of polymers: the Ursell function of its
incompatibility graph. -/
def clusterCoeff {n : ℕ} (X : Fin n → α) : ℤ := (G.clusterGraph X).ursellFunction

theorem clusterCoeff_eq_ursellOn {n : ℕ} (X : Fin (n + 1) → α) :
    G.clusterCoeff X = (G.clusterGraph X).ursellOn Finset.univ := by
  classical
  rw [clusterCoeff, ursellOn_univ]

theorem clusterGraph_comap {ι ι' : Type*} (f : ι' ↪ ι) (X : ι → α) :
    (G.clusterGraph X).comap f = G.clusterGraph (X ∘ f) := by
  ext i j
  simp only [SimpleGraph.comap_adj, clusterGraph_adj, Function.comp_apply]
  rw [f.injective.ne_iff]

theorem ursellOn_clusterGraph_comp {ι ι' : Type*} (f : ι' ↪ ι) (X : ι → α)
    (S' : Finset ι') :
    (G.clusterGraph (X ∘ f)).ursellOn S' = (G.clusterGraph X).ursellOn (S'.map f) := by
  rw [← clusterGraph_comap, ursellOn_comap]

theorem ursellOn_clusterGraph_congr {ι : Type*} {X X' : ι → α} {S : Finset ι}
    (h : ∀ i ∈ S, X i = X' i) :
    (G.clusterGraph X).ursellOn S = (G.clusterGraph X').ursellOn S := by
  refine ursellOn_congr (fun x hx y hy => ?_)
  rw [clusterGraph_adj, clusterGraph_adj, h x hx, h y hy]

/-- **The sign of the cluster coefficients**: `0 ≤ (-1) ^ n φᵀ(X)` for `n + 1` polymers. -/
theorem neg_one_pow_mul_clusterCoeff_nonneg {n : ℕ} (X : Fin (n + 1) → α) :
    0 ≤ (-1 : ℤ) ^ n * G.clusterCoeff X := by
  rw [clusterCoeff_eq_ursellOn]
  exact neg_one_pow_mul_ursellOn_nonneg _ n Finset.univ (by simp)

theorem abs_clusterCoeff {n : ℕ} (X : Fin (n + 1) → α) :
    |G.clusterCoeff X| = (-1 : ℤ) ^ n * G.clusterCoeff X := by
  rw [← abs_of_nonneg (G.neg_one_pow_mul_clusterCoeff_nonneg X), abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]

/-- The cluster coefficients are symmetric in the positions. -/
theorem clusterCoeff_comp_perm {n : ℕ} (X : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    G.clusterCoeff (X ∘ σ) = G.clusterCoeff X := by
  rcases n with _ | n
  · rw [Subsingleton.elim (X ∘ σ) X]
  rw [clusterCoeff_eq_ursellOn, clusterCoeff_eq_ursellOn]
  have := G.ursellOn_clusterGraph_comp σ.toEmbedding X Finset.univ
  rw [Finset.map_univ_equiv] at this
  exact this

/-- Only clusters with a connected incompatibility graph contribute. -/
theorem clusterCoeff_eq_zero_of_not_connected {n : ℕ} {X : Fin n → α}
    (hX : ¬ (G.clusterGraph X).Connected) : G.clusterCoeff X = 0 := by
  classical
  exact ursellFunction_eq_zero_of_not_connected _ hX

open Classical in
/-- **Penrose's tree-graph inequality for clusters**: `|φᵀ(X)|` is at most the number of spanning
trees of the incompatibility graph of the cluster. -/
theorem abs_clusterCoeff_le_spanningTreeEdgeSubsetCount {n : ℕ} (X : Fin n → α) :
    |G.clusterCoeff X| ≤ ((G.clusterGraph X).spanningTreeEdgeSubsetCount : ℤ) :=
  (G.clusterGraph X).abs_ursellFunction_le_spanningTreeEdgeSubsetCount

open Classical in
/-- **Penrose's tree-graph inequality, summed over the trees on the positions**: `|φᵀ(X)|` is at
most the number of spanning trees `T` of the complete graph on `Fin n` all of whose edges `{i, j}`
join incompatible polymers `X i`, `X j` (for the coefficient `ρᵀ` of CMP 116 (2.12)). -/
theorem abs_clusterCoeff_le_card_filter_spanningTreeEdgeSubsetFinset {n : ℕ} (X : Fin n → α) :
    |G.clusterCoeff X| ≤ (((⊤ : SimpleGraph (Fin n)).spanningTreeEdgeSubsetFinset.filter
      (· ⊆ (G.clusterGraph X).edgeFinset)).card : ℤ) := by
  refine (G.abs_clusterCoeff_le_spanningTreeEdgeSubsetCount X).trans_eq ?_
  rw [spanningTreeEdgeSubsetCount,
    spanningTreeEdgeSubsetFinset_eq_filter_subset_of_le ⊤ _ le_top]

/-! ### The rooted recursion -/

namespace ClusterExpansion

/-! #### Tuples frozen outside a set -/

section Frozen

variable [Fintype α] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tuples that equal `b` outside `R`. -/
def frozen (b : ι → α) (R : Finset ι) : Finset (ι → α) :=
  Fintype.piFinset (fun i => if i ∈ R then Finset.univ else {b i})

theorem mem_frozen {b : ι → α} {R : Finset ι} {X : ι → α} :
    X ∈ frozen b R ↔ ∀ i, i ∉ R → X i = b i := by
  simp only [frozen, Fintype.mem_piFinset]
  refine forall_congr' (fun i => ?_)
  by_cases hi : i ∈ R <;> simp [hi]

theorem frozen_empty (b : ι → α) : frozen b ∅ = {b} := by
  ext X
  rw [mem_frozen, Finset.mem_singleton]
  simp only [Finset.notMem_empty, not_false_eq_true, forall_const]
  exact ⟨fun h => funext h, fun h i => by rw [h]⟩

/-- Merge two tuples along a set. -/
def merge (T : Finset ι) (X X' : ι → α) : ι → α := fun i => if i ∈ T then X i else X' i

theorem sum_frozen_union {A : Type*} [AddCommMonoid A] (b : ι → α) {T R : Finset ι}
    (hdisj : Disjoint T R) (f : (ι → α) → A) :
    ∑ X ∈ frozen b (T ∪ R), f X = ∑ X ∈ frozen b T, ∑ X' ∈ frozen b R, f (merge T X X') := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => merge T p.1 p.2)
    (fun X => (fun i => if i ∈ T then X i else b i, fun i => if i ∈ R then X i else b i))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X, X'⟩ hp
    rw [Finset.mem_product, mem_frozen, mem_frozen] at hp
    obtain ⟨hp1, hp2⟩ := hp
    dsimp only at hp1 hp2
    rw [mem_frozen]
    intro i hi
    rw [Finset.mem_union, not_or] at hi
    simp [merge, hi.1, hp2 i hi.2]
  · intro X hX
    rw [mem_frozen] at hX
    rw [Finset.mem_product, mem_frozen, mem_frozen]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp [hi]
    · simp [hi]
  · rintro ⟨X, X'⟩ hp
    rw [Finset.mem_product, mem_frozen, mem_frozen] at hp
    obtain ⟨hp1, hp2⟩ := hp
    dsimp only at hp1 hp2
    ext i
    · by_cases hi : i ∈ T
      · simp [merge, hi]
      · simp [hi, hp1 i hi]
    · by_cases hi : i ∈ R
      · have : i ∉ T := Finset.disjoint_right.mp hdisj hi
        simp [merge, hi, this]
      · simp [hi, hp2 i hi]
  · intro X hX
    rw [mem_frozen] at hX
    ext i
    by_cases hi : i ∈ T
    · simp [merge, hi]
    · by_cases hiR : i ∈ R
      · simp [merge, hi, hiR]
      · have := hX i (by rw [Finset.mem_union, not_or]; exact ⟨hi, hiR⟩)
        simp [merge, hi, hiR, this]
  · intro p _
    rfl

end Frozen

/-! #### Block sums and the rooted sums -/

section Rooted

variable [Fintype α] {A : Type*} [CommRing A]

open Classical in
/-- The block sums `c_m` of the recursion: clusters of `m` polymers, one of which is incompatible
with `Y`, weighted by `φᵀ` and the activities `K`. -/
def blockSum (Y : α) (K : α → A) (m : ℕ) : A :=
  ∑ X : Fin m → α, (if ∃ i, Y = X i ∨ G.Adj Y (X i) then (1 : A) else 0) *
    ((G.clusterGraph X).ursellOn Finset.univ : A) * ∏ i, K (X i)

/-- The solution of the block recursion
`z (n + 1) = -∑_{m ≤ n} (n choose m) c (m + 1) z (n - m)`, `z 0 = 1`. -/
def blockRec (c : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => -∑ m : Fin (n + 1), ((n.choose m : ℕ) : A) * c (m + 1) * blockRec c (n - m)
termination_by n => n
decreasing_by omega

theorem blockRec_zero (c : ℕ → A) : blockRec c 0 = 1 := by rw [blockRec]

theorem blockRec_succ (c : ℕ → A) (n : ℕ) :
    blockRec c (n + 1) = -∑ m ∈ Finset.range (n + 1),
      ((n.choose m : ℕ) : A) * c (m + 1) * blockRec c (n - m) := by
  rw [blockRec, Fin.sum_univ_eq_sum_range
    (fun m => ((n.choose m : ℕ) : A) * c (m + 1) * blockRec c (n - m))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
theorem sum_frozen_eq_blockSum (Y : α) (K : α → A) (T : Finset ι) :
    ∑ X ∈ frozen (fun _ => Y) T, (if ∃ i ∈ T, Y = X i ∨ G.Adj Y (X i) then (1 : A) else 0) *
      ((G.clusterGraph X).ursellOn T : A) * ∏ i ∈ T, K (X i) = blockSum G Y K T.card := by
  let e : Fin T.card ≃ T := T.equivFin.symm
  let f : Fin T.card ↪ ι := ⟨fun k => (e k).1, fun a b h => e.injective (Subtype.ext h)⟩
  have hfe : ∀ k, f k = (e k).1 := fun _ => rfl
  have hfs : ∀ (j : ι) (hj : j ∈ T), f (e.symm ⟨j, hj⟩) = j := by
    intro j hj; rw [hfe]; simp
  have hfk : ∀ (k : Fin T.card) (hk : f k ∈ T), e.symm ⟨f k, hk⟩ = k := by
    intro k hk
    have : (⟨f k, hk⟩ : T) = e k := Subtype.ext rfl
    rw [this, e.symm_apply_apply]
  have hT : (Finset.univ : Finset (Fin T.card)).map f = T := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact (e k).2
    · intro hj; exact ⟨e.symm ⟨j, hj⟩, hfs j hj⟩
  rw [blockSum]
  refine Finset.sum_nbij' (fun X => X ∘ f)
    (fun X' => fun j => if h : j ∈ T then X' (e.symm ⟨j, h⟩) else Y) ?_ ?_ ?_ ?_ ?_
  · intro X _; exact Finset.mem_univ _
  · intro X' _
    rw [mem_frozen]
    intro j hj
    simp [hj]
  · intro X hX
    rw [mem_frozen] at hX
    ext j
    by_cases hj : j ∈ T
    · simp only [hj, dite_true, Function.comp_apply, hfs j hj]
    · simp [hj, hX j hj]
  · intro X' _
    ext k
    have hk : f k ∈ T := (e k).2
    simp only [Function.comp_apply, hk, dite_true, hfk k hk]
  · intro X _
    have h1 : (G.clusterGraph (X ∘ f)).ursellOn Finset.univ = (G.clusterGraph X).ursellOn T := by
      rw [ursellOn_clusterGraph_comp, hT]
    have h2 : (∃ i ∈ T, Y = X i ∨ G.Adj Y (X i)) ↔
        ∃ k, Y = (X ∘ f) k ∨ G.Adj Y ((X ∘ f) k) := by
      constructor
      · rintro ⟨i, hi, h⟩
        rw [← hT] at hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
        exact ⟨k, h⟩
      · rintro ⟨k, h⟩
        exact ⟨f k, (e k).2, h⟩
    have h3 : ∏ i ∈ T, K (X i) = ∏ k, K ((X ∘ f) k) := by
      calc ∏ i ∈ T, K (X i) = ∏ i ∈ Finset.map f Finset.univ, K (X i) := by rw [hT]
        _ = _ := by rw [Finset.prod_map]; rfl
    rw [h1, h3]
    simp only [h2]

end Rooted

section RootedSum

variable [Fintype α] {A : Type*} [CommRing A] {N : ℕ}

/-- The rooted cluster sum over the positions `R` (the root is the position `0`). -/
def rootedOn (Y : α) (K : α → A) (R : Finset (Fin (N + 1))) : A :=
  ∑ X ∈ frozen (fun _ => Y) R, ((G.clusterGraph X).ursellOn (insert 0 R) : A) *
    ∏ i ∈ R, K (X i)

theorem adj_root {Y : α} {R T : Finset (Fin (N + 1))} (h0 : (0 : Fin (N + 1)) ∉ R)
    (hT : T ⊆ R) {X : Fin (N + 1) → α} (hX : X ∈ frozen (fun _ => Y) R)
    [DecidableRel (G.clusterGraph X).Adj] :
    (T.filter ((G.clusterGraph X).Adj 0)).Nonempty ↔ ∃ i ∈ T, Y = X i ∨ G.Adj Y (X i) := by
  have hX0 : X 0 = Y := (mem_frozen.mp hX) 0 h0
  constructor
  · rintro ⟨w, hw⟩
    rw [Finset.mem_filter, clusterGraph_adj, hX0] at hw
    exact ⟨w, hw.1, hw.2.2⟩
  · rintro ⟨w, hw, h⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩⟩
    rw [clusterGraph_adj, hX0]
    exact ⟨fun h' => h0 (h' ▸ hT hw), h⟩

open Classical in
theorem rootedOn_term (Y : α) (K : α → A) {R T : Finset (Fin (N + 1))}
    (h0 : (0 : Fin (N + 1)) ∉ R) (hT : T ⊆ R) :
    ∑ X ∈ frozen (fun _ => Y) R,
      ((-(if (T.filter ((G.clusterGraph X).Adj 0)).Nonempty then 1 else 0 : ℤ) : ℤ) : A) *
        ((G.clusterGraph X).ursellOn T : A) *
        ((G.clusterGraph X).ursellOn (insert 0 (R \ T)) : A) *
        ∏ i ∈ R, K (X i) = -(blockSum G Y K T.card) * rootedOn G Y K (R \ T) := by
  have hdisj : Disjoint T (R \ T) := Finset.disjoint_sdiff
  have hR : R = T ∪ (R \ T) := (Finset.union_sdiff_of_subset hT).symm
  have h0' : (0 : Fin (N + 1)) ∉ R \ T := fun h => h0 (Finset.sdiff_subset h)
  rw [show frozen (fun _ => Y) R = frozen (fun _ => Y) (T ∪ (R \ T)) from by rw [← hR],
    sum_frozen_union _ hdisj, ← sum_frozen_eq_blockSum G Y K T, rootedOn, neg_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun X hX => ?_)
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun X' hX' => ?_)
  have hX1 : X ∈ frozen (fun _ => Y) R := by
    rw [mem_frozen] at hX ⊢
    intro i hi
    exact hX i (fun h => hi (hT h))
  have hZ : merge T X X' ∈ frozen (fun _ => Y) R := by
    rw [mem_frozen] at hX hX' ⊢
    intro i hi
    by_cases hiT : i ∈ T
    · exact absurd (hT hiT) hi
    · simp only [merge, hiT, ite_false]
      exact hX' i (fun h => hi (by rw [hR]; exact Finset.mem_union_right _ h))
  have e1 : (T.filter ((G.clusterGraph (merge T X X')).Adj 0)).Nonempty ↔
      ∃ i ∈ T, Y = X i ∨ G.Adj Y (X i) := by
    rw [adj_root G h0 hT hZ]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by simpa [merge, hi] using h⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by simpa [merge, hi] using h⟩
  have e2 : (G.clusterGraph (merge T X X')).ursellOn T = (G.clusterGraph X).ursellOn T :=
    ursellOn_clusterGraph_congr G (fun i hi => by simp [merge, hi])
  have e3 : (G.clusterGraph (merge T X X')).ursellOn (insert 0 (R \ T)) =
      (G.clusterGraph X').ursellOn (insert 0 (R \ T)) := by
    refine ursellOn_clusterGraph_congr G (fun i hi => ?_)
    have : i ∉ T := by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact fun h => h0 (hT h)
      · exact (Finset.mem_sdiff.mp hi').2
    simp [merge, this]
  have e4 : ∏ i ∈ R, K (merge T X X' i) = (∏ i ∈ T, K (X i)) * ∏ i ∈ R \ T, K (X' i) := by
    rw [← Finset.prod_sdiff hT, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl (fun i hi => by simp [merge, hi])
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      have : i ∉ T := (Finset.mem_sdiff.mp hi).2
      simp [merge, this]
  rw [e2, e3, e4]
  simp only [e1, Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero]
  ring_nf

theorem sum_powerset_contains {B : Type*} [AddCommMonoid B] (R : Finset (Fin (N + 1)))
    {u0 : Fin (N + 1)} (hu0 : u0 ∈ R) (F : ℕ → B) :
    ∑ T ∈ R.powerset.filter (fun T => u0 ∈ T), F T.card =
      ∑ j ∈ Finset.range R.card, (R.card - 1).choose j • F (j + 1) := by
  have h1 : ∑ T ∈ R.powerset.filter (fun T => u0 ∈ T), F T.card =
      ∑ T' ∈ (R.erase u0).powerset, F (T'.card + 1) := by
    refine Finset.sum_nbij' (fun T => T.erase u0) (fun T' => insert u0 T') ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase _ hT.1
    · intro T' hT'
      rw [Finset.mem_powerset] at hT'
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hu0 (hT'.trans (Finset.erase_subset _ _)),
        Finset.mem_insert_self _ _⟩
    · intro T hT
      rw [Finset.mem_filter] at hT
      exact Finset.insert_erase hT.2
    · intro T' hT'
      rw [Finset.mem_powerset] at hT'
      exact Finset.erase_insert (fun h => (Finset.notMem_erase u0 R) (hT' h))
    · intro T hT
      rw [Finset.mem_filter] at hT
      rw [Finset.card_erase_of_mem hT.2]
      have : 1 ≤ T.card := Finset.card_pos.mpr ⟨u0, hT.2⟩
      congr 1; omega
  rw [h1, Finset.sum_powerset_apply_card (fun m => F (m + 1))]
  have hc : (R.erase u0).card = R.card - 1 := Finset.card_erase_of_mem hu0
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨u0, hu0⟩
  rw [hc, show R.card = R.card - 1 + 1 by omega]
  simp

theorem rootedOn_eq (Y : α) (K : α → A) :
    ∀ (n : ℕ) (R : Finset (Fin (N + 1))), (0 : Fin (N + 1)) ∉ R → R.card = n →
      rootedOn G Y K R = blockRec (blockSum G Y K) n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R h0 hcard
    rcases R.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
    · have : n = 0 := by rw [← hcard]; rfl
      subst this
      rw [blockRec_zero, rootedOn, frozen_empty]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
        ⟨n - 1, by have := Finset.card_pos.mpr ⟨u0, hu0⟩; omega⟩
      have hrec : ∀ X : Fin (N + 1) → α, ((G.clusterGraph X).ursellOn (insert 0 R) : A) =
          ∑ T ∈ R.powerset.filter (fun T => u0 ∈ T),
            ((-(if (T.filter ((G.clusterGraph X).Adj 0)).Nonempty then 1 else 0 : ℤ) : ℤ) : A) *
              ((G.clusterGraph X).ursellOn T : A) *
              ((G.clusterGraph X).ursellOn (insert 0 (R \ T)) : A) := by
        intro X
        rw [ursellOn_insert _ h0 hu0]
        push_cast
        rfl
      have step : rootedOn G Y K R = ∑ T ∈ R.powerset.filter (fun T => u0 ∈ T),
          (-(blockSum G Y K T.card) * rootedOn G Y K (R \ T)) := by
        rw [rootedOn]
        simp_rw [hrec, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact rootedOn_term G Y K h0 hT.1
      rw [step]
      have hZ : ∀ T ∈ R.powerset.filter (fun T => u0 ∈ T),
          (-(blockSum G Y K T.card) * rootedOn G Y K (R \ T)) =
            -(blockSum G Y K T.card * blockRec (blockSum G Y K) (m + 1 - T.card)) := by
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        have hTc : 1 ≤ T.card := Finset.card_pos.mpr ⟨u0, hT.2⟩
        have hlt : m + 1 - T.card < m + 1 := by omega
        rw [ih _ hlt (R \ T) (fun h => h0 (Finset.sdiff_subset h))
          (by rw [Finset.card_sdiff_of_subset hT.1, hcard]), neg_mul]
      rw [Finset.sum_congr rfl hZ, Finset.sum_neg_distrib,
        sum_powerset_contains R hu0
          (fun k => blockSum G Y K k * blockRec (blockSum G Y K) (m + 1 - k)),
        hcard, blockRec_succ]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp only [nsmul_eq_mul, Nat.add_sub_cancel]
      rw [show m + 1 - (j + 1) = m - j by omega]
      ring

/-- The cluster sum with a distinguished first polymer `Y`. -/
def rootedSum (Y : α) (K : α → A) (N : ℕ) : A :=
  ∑ X' : Fin N → α, ((G.clusterGraph (Fin.cons Y X' : Fin (N + 1) → α)).ursellOn
    Finset.univ : A) * ∏ i, K (X' i)

theorem erase_zero_eq_map (N : ℕ) :
    (Finset.univ : Finset (Fin (N + 1))).erase 0 = Finset.univ.map (Fin.succEmb N) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

/-- **The rooted recursion**: the rooted cluster sums solve the block recursion. -/
theorem rootedSum_eq (Y : α) (K : α → A) (N : ℕ) :
    rootedSum G Y K N = blockRec (blockSum G Y K) N := by
  rw [← rootedOn_eq (N := N) G Y K N (Finset.univ.erase 0) (by simp) (by simp), rootedOn,
    rootedSum]
  refine (Finset.sum_nbij' (fun X' => (Fin.cons Y X' : Fin (N + 1) → α))
    (fun X => Fin.tail X) ?_ ?_ ?_ ?_ ?_)
  · intro X' _
    rw [mem_frozen]
    intro i hi
    have : i = 0 := by simpa using hi
    subst this
    simp
  · intro X _; exact Finset.mem_univ _
  · intro X' _; exact Fin.tail_cons _ _
  · intro X hX
    have h0 : X 0 = Y := (mem_frozen.mp hX) 0 (by simp)
    change Fin.cons Y (Fin.tail X) = X
    rw [← h0]; exact Fin.cons_self_tail X
  · intro X' _
    rw [Finset.insert_erase (Finset.mem_univ _), erase_zero_eq_map, Finset.prod_map]
    rfl

end RootedSum

end ClusterExpansion

end SimpleGraph
