/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.AnimalSum
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Family

/-!
# Polymer gases of connected vertex sets

The polymers are the finite vertex sets of a graph `G` of degree at most `Δ`, two of them
incompatible when they **touch**: they share a vertex or contain adjacent vertices
(`SimpleGraph.overlapGraph`). Equivalently their stars overlap, the star of `X` being its vertices
together with the edges incident to them (`SimpleGraph.starFinset`,
`SimpleGraph.overlapGraph_adj_iff_not_disjoint_starFinset`). For the wall graph of the cubes of
`ℤᵈ`, transcribing a wall as the edge joining the two cubes it separates, this is Bałaban's
incompatibility of localization domains: `Z ∩ Z'` contains a cube or a wall (CMP 116 (2.11)).

Let `size ≥ 0` control the cardinality of the polymers, `#X ≤ c (size X + 1)`, put
`κ₀ = c (2 log Δ + 1)` and `K₀ = e^{κ₀} / (Δ² (e - 1))` (the constants of the domain count
`SimpleGraph.sum_exp_neg_mul_le_of_card_le`), and let `Λ` be a finite family of connected sets
with activities `‖w X‖ ≤ ε e^{-κ size X}`.

* `SimpleGraph.indepPartitionFunction_overlapGraph_eq_exp`: if `κ ≥ κ₀ + (Δ + 1) c` and
  `2 ε K₀ e^{(Δ + 1) c} ≤ 1`, then `Z_Λ = exp L`, `L = ∑ₙ clusterTerm n` (CMP 116 (2.11)–(2.12));
* `SimpleGraph.tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum`: `L = ∑_X 𝐄(X)` over the
  vertex sets `X ⊆ ⋃ Λ`, where `𝐄(X) = G.overlapGraph.localClusterSum id w Λ X` collects the
  clusters with union `X` (CMP 116 (2.13));
* `SimpleGraph.localClusterSum_overlapGraph_eq_zero`: `𝐄(X) = 0` unless `X` is connected;
* `SimpleGraph.sum_norm_localClusterSum_overlapGraph_mul_exp_le`: if moreover
  `size (⋃ D) + c₃ ≤ ∑_{Y ∈ D} (size Y + c₃)` for the subfamilies `D ⊆ Λ` with connected union
  (CMP 116 (2.27)), `κ ≥ κ' + κ₀ + (Δ + 1) c` and `2 ε K₀ e^{(Δ + 1) c + κ' c₃} ≤ 1`, then
  `∑_{X ∋ v} ‖𝐄(X)‖ e^{κ' size X} ≤ 2 ε K₀ e^{(Δ + 1) c}` for every vertex `v`
  (CMP 116 (2.39)–(2.40)), and `SimpleGraph.norm_localClusterSum_overlapGraph_le`:
  `‖𝐄(X)‖ ≤ 2 ε K₀ e^{(Δ + 1) c} e^{-κ' size X}` (CMP 116 (2.41)).

Each statement has an `_of_entropy` form assuming only the entropy estimate of the stars,
`∑_{X ∈ Λ, b ∈ star X} sizeMajorant X e^{A #star X} ≤ A`, with the bound `A e^{-κ' c₃}`. Besides the
domain count, `SimpleGraph.sum_sizeMajorant_starFinset_mul_exp_le_of_count` gives it from a count
per vertex `∑_{X ∈ Λ, v ∈ X} e^{-κ₀ size X} ≤ K₀` with `A = 2 ε K₀ e^{θ + κ' c₃}` and any loss
`θ ≥ A (Δ + 1) c` (`SimpleGraph.sum_exp_neg_mul_starFinset_le_of_count`).

Proof: the stars carry the incompatibility; `#star X ≤ (Δ + 1) #X` gives (G1) with
`c₁ = (Δ + 1) c`; the domain count gives (G2) with `2 K₀`, an edge being in the star of `X` iff
one of its ends is in `X`; the union of a connected cluster of connected sets is connected
(`SimpleGraph.connected_induce_biUnion_of_connected_clusterGraph`), which turns (2.27) into (G3).
The size corollaries of `GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Family`
apply to the stars, and `SimpleGraph.localClusterSum_comp` groups the clusters by the union of
their vertex sets.
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The **overlap graph** on the finite vertex sets of `G`: `Y ≠ Z` are adjacent when they share a
vertex or contain adjacent vertices. -/
def overlapGraph : SimpleGraph (Finset V) :=
  fromRel fun Y Z => ∃ y ∈ Y, ∃ z ∈ Z, y = z ∨ G.Adj y z

variable {G}

theorem overlapGraph_adj {Y Z : Finset V} :
    G.overlapGraph.Adj Y Z ↔ Y ≠ Z ∧ ∃ y ∈ Y, ∃ z ∈ Z, y = z ∨ G.Adj y z := by
  rw [overlapGraph, fromRel_adj]
  refine and_congr_right fun _ => ⟨fun h => h.elim id fun ⟨z, hz, y, hy, h⟩ =>
    ⟨y, hy, z, hz, h.imp Eq.symm Adj.symm⟩, Or.inl⟩

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel G.overlapGraph.Adj := fun _ _ =>
  decidable_of_iff' _ overlapGraph_adj

/-- **The union of a connected cluster of connected sets is connected**: if the sets `X i` induce
connected graphs and the incompatibility graph of the cluster `X` (for `G.overlapGraph`) is
connected, then `⋃ᵢ X i` induces a connected graph. -/
theorem connected_induce_biUnion_of_connected_clusterGraph [DecidableEq V] {ι : Type*}
    [Fintype ι] {X : ι → Finset V} (hX : ∀ i, (G.induce (X i : Set V)).Connected)
    (hc : (G.overlapGraph.clusterGraph X).Connected) :
    (G.induce ((univ.biUnion X : Finset V) : Set V)).Connected := by
  set U : Set V := ((univ.biUnion X : Finset V) : Set V) with hU
  have hmem : ∀ {i u}, u ∈ X i → u ∈ U := fun {i u} hu => by
    rw [hU, mem_coe, mem_biUnion]
    exact ⟨i, mem_univ i, hu⟩
  have hin : ∀ i {u v} (hu : u ∈ X i) (hv : v ∈ X i),
      (G.induce U).Reachable ⟨u, hmem hu⟩ ⟨v, hmem hv⟩ := fun i u v hu hv =>
    ((hX i).preconnected ⟨u, hu⟩ ⟨v, hv⟩).map (induceHomOfLE G fun _ hx => hmem hx).toHom
  have htouch : ∀ {i j}, (G.overlapGraph.clusterGraph X).Adj i j →
      ∃ a ∈ X i, ∃ b ∈ X j, a = b ∨ G.Adj a b := by
    intro i j h
    rcases ((clusterGraph_adj _ _ _ _).1 h).2 with h | h
    · obtain ⟨⟨a, ha⟩⟩ := (hX i).nonempty
      exact ⟨a, ha, a, h ▸ ha, Or.inl rfl⟩
    · exact (overlapGraph_adj.1 h).2
  have key : ∀ {i j} (_ : (G.overlapGraph.clusterGraph X).Walk i j) {u v} (hu : u ∈ X i)
      (hv : v ∈ X j), (G.induce U).Reachable ⟨u, hmem hu⟩ ⟨v, hmem hv⟩ := by
    intro i j p
    induction p with
    | nil => exact fun hu hv => hin _ hu hv
    | cons h _ ih =>
      intro u v hu hv
      obtain ⟨a, ha, b, hb, hab⟩ := htouch h
      refine (hin _ hu ha).trans (Reachable.trans ?_ (ih hb hv))
      rcases hab with rfl | hab
      · rfl
      · exact Adj.reachable (induce_adj.2 hab)
  obtain ⟨i⟩ := hc.nonempty
  obtain ⟨⟨a, ha⟩⟩ := (hX i).nonempty
  refine (connected_iff _).2 ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, ⟨⟨a, hmem ha⟩⟩⟩
  obtain ⟨i, -, hui⟩ := mem_biUnion.1 (mem_coe.1 hu)
  obtain ⟨j, -, hvj⟩ := mem_biUnion.1 (mem_coe.1 hv)
  obtain ⟨p⟩ := hc.preconnected i j
  exact key p hui hvj

/-! ### Stars -/

variable [DecidableEq V] [G.LocallyFinite]

variable (G) in
/-- The **star** of a finite vertex set `X`: its vertices (`Sum.inl`) and the edges of `G`
incident to them (`Sum.inr`). For the wall graph of the cubes of `ℤᵈ`: the cubes of a localization
domain and their walls. -/
def starFinset (X : Finset V) : Finset (V ⊕ Sym2 V) :=
  X.disjSum (X.biUnion fun v => G.incidenceFinset v)

@[simp]
theorem toLeft_starFinset (X : Finset V) : (G.starFinset X).toLeft = X :=
  toLeft_disjSum

theorem inl_mem_starFinset {v : V} {X : Finset V} : Sum.inl v ∈ G.starFinset X ↔ v ∈ X :=
  inl_mem_disjSum

theorem inr_mem_starFinset {e : Sym2 V} {X : Finset V} :
    Sum.inr e ∈ G.starFinset X ↔ ∃ v ∈ X, e ∈ G.incidenceSet v := by
  simp [starFinset]

theorem starFinset_injective : Function.Injective G.starFinset := fun X Y h => by
  rw [← toLeft_starFinset (G := G) X, h, toLeft_starFinset]

theorem starFinset_union (X Y : Finset V) :
    G.starFinset (X ∪ Y) = G.starFinset X ∪ G.starFinset Y := by
  ext (v | e) <;> simp [inl_mem_starFinset, inr_mem_starFinset, or_and_right, exists_or]

@[simp]
theorem starFinset_empty : G.starFinset ∅ = ∅ := by
  simp [starFinset]

theorem starFinset_biUnion {ι : Type*} (s : Finset ι) (X : ι → Finset V) :
    G.starFinset (s.biUnion X) = s.biUnion fun i => G.starFinset (X i) := by
  rw [← sup_eq_biUnion, ← sup_eq_biUnion]
  exact apply_sup_eq_sup_comp _ starFinset_union starFinset_empty

theorem starFinset_mono {X Y : Finset V} (h : X ⊆ Y) : G.starFinset X ⊆ G.starFinset Y :=
  disjSum_mono h (biUnion_subset_biUnion_of_subset_left _ h)

/-- A vertex set of a graph of degree at most `Δ` has at most `(Δ + 1) #X` vertices and incident
edges. -/
theorem card_starFinset_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (X : Finset V) :
    #(G.starFinset X) ≤ (Δ + 1) * #X := by
  rw [starFinset, card_disjSum]
  have h1 := card_biUnion_le (s := X) (t := fun v => G.incidenceFinset v)
  have h2 : ∑ v ∈ X, #(G.incidenceFinset v) ≤ ∑ _v ∈ X, Δ :=
    sum_le_sum fun v _ => (card_incidenceFinset_eq_degree G v).trans_le (hΔ v)
  rw [sum_const, smul_eq_mul] at h2
  nlinarith

theorem starFinset_nonempty {X : Finset V} (hX : (G.induce (X : Set V)).Connected) :
    (G.starFinset X).Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := hX.nonempty
  exact ⟨Sum.inl v, inl_mem_starFinset.2 hv⟩

/-- (G1) for the stars: a volume bound `#X ≤ c (s + 1)` gives `#star X ≤ (Δ + 1) c (1 + s)`. -/
theorem card_starFinset_le_mul {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {X : Finset V} {c s : ℝ}
    (hvol : (#X : ℝ) ≤ c * (s + 1)) : (#(G.starFinset X) : ℝ) ≤ (Δ + 1) * c * (1 + s) := by
  have h : (#(G.starFinset X) : ℝ) ≤ (Δ + 1) * #X := by exact_mod_cast card_starFinset_le hΔ X
  have hΔ0 : (0 : ℝ) ≤ Δ + 1 := by positivity
  nlinarith

/-- **Touching sets are those with overlapping stars** (Bałaban's incompatibility, CMP 116
(2.11): `Z ∩ Z'` contains a cube or a wall). -/
theorem overlapGraph_adj_iff_not_disjoint_starFinset {Y Z : Finset V} :
    G.overlapGraph.Adj Y Z ↔ Y ≠ Z ∧ ¬ Disjoint (G.starFinset Y) (G.starFinset Z) := by
  rw [overlapGraph_adj]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨y, hy, z, hz, rfl | h⟩
    · exact not_disjoint_iff.2 ⟨Sum.inl y, inl_mem_starFinset.2 hy, inl_mem_starFinset.2 hz⟩
    · exact not_disjoint_iff.2 ⟨Sum.inr s(y, z),
        inr_mem_starFinset.2 ⟨y, hy, (mk'_mem_incidenceSet_left_iff G).2 h⟩,
        inr_mem_starFinset.2 ⟨z, hz, (mk'_mem_incidenceSet_right_iff G).2 h⟩⟩
  · obtain ⟨b, hbY, hbZ⟩ := not_disjoint_iff.1 h
    rcases b with v | e
    · exact ⟨v, inl_mem_starFinset.1 hbY, v, inl_mem_starFinset.1 hbZ, Or.inl rfl⟩
    · obtain ⟨y, hy, hey⟩ := inr_mem_starFinset.1 hbY
      obtain ⟨z, hz, hez⟩ := inr_mem_starFinset.1 hbZ
      induction e using Sym2.ind with
      | h a b =>
        rw [mk'_mem_incidenceSet_iff] at hey hez
        obtain ⟨hab, rfl | rfl⟩ := hey <;> obtain ⟨-, rfl | rfl⟩ := hez
        · exact ⟨_, hy, _, hz, Or.inl rfl⟩
        · exact ⟨_, hy, _, hz, Or.inr hab⟩
        · exact ⟨_, hy, _, hz, Or.inr hab.symm⟩
        · exact ⟨_, hy, _, hz, Or.inl rfl⟩

/-! ### The cluster expansion -/

section ClusterExpansion

variable {Δ : ℕ} (size : Finset V → ℝ) {Λ : Finset (Finset V)} {c : ℝ} {𝔸 : Type*}
  [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]

/-- (G2) for the stars, from a count per vertex: if the sets of `Λ` containing a vertex satisfy
`∑_{X ∈ Λ, v ∈ X} e^{-κ₀ size X} ≤ K₀`, then those whose star contains a vertex sum to at most
`K₀ ≤ 2 K₀`, and those whose star contains an edge to at most `2 K₀`. -/
theorem sum_exp_neg_mul_starFinset_le_of_count {κ₀ K₀ : ℝ}
    (hcount : ∀ v : V, ∑ X ∈ Λ with v ∈ X, Real.exp (-κ₀ * size X) ≤ K₀) (b : V ⊕ Sym2 V) :
    ∑ X ∈ Λ with b ∈ G.starFinset X, Real.exp (-κ₀ * size X) ≤ 2 * K₀ := by
  have hpos : ∀ X : Finset V, 0 ≤ Real.exp (-κ₀ * size X) := fun _ => (Real.exp_pos _).le
  have hK₀ : ∀ v : V, 0 ≤ K₀ := fun v => (sum_nonneg fun X _ => hpos X).trans (hcount v)
  rcases b with v | e
  · simp_rw [inl_mem_starFinset]
    linarith [hcount v, hK₀ v]
  · induction e using Sym2.ind with
    | h a a' =>
      have hsub : Λ.filter (fun X => Sum.inr s(a, a') ∈ G.starFinset X) ⊆
          Λ.filter (a ∈ ·) ∪ Λ.filter (a' ∈ ·) := by
        intro X hX
        obtain ⟨hXΛ, hX⟩ := mem_filter.1 hX
        obtain ⟨u, hu, hue⟩ := inr_mem_starFinset.1 hX
        rw [mk'_mem_incidenceSet_iff] at hue
        rcases hue.2 with rfl | rfl
        · exact mem_union_left _ (mem_filter.2 ⟨hXΛ, hu⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hXΛ, hu⟩)
      calc _ ≤ ∑ X ∈ Λ.filter (a ∈ ·) ∪ Λ.filter (a' ∈ ·), Real.exp (-κ₀ * size X) :=
            sum_le_sum_of_subset_of_nonneg hsub fun X _ _ => hpos X
        _ ≤ ∑ X ∈ Λ.filter (a ∈ ·), Real.exp (-κ₀ * size X) +
            ∑ X ∈ Λ.filter (a' ∈ ·), Real.exp (-κ₀ * size X) := by
            rw [← sum_union_inter]
            exact le_add_of_nonneg_right (sum_nonneg fun X _ => hpos X)
        _ ≤ K₀ + K₀ := add_le_add (hcount a) (hcount a')
        _ = 2 * K₀ := by ring

/-- (G2) for the stars: the domain count `SimpleGraph.sum_exp_neg_mul_le_of_card_le` bounds the
connected sets of `Λ` whose star contains a vertex by `K₀`, and those whose star contains an edge
by `2 K₀`. -/
theorem sum_exp_neg_mul_starFinset_le (hΔ₁ : 1 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) (b : V ⊕ Sym2 V) :
    ∑ X ∈ Λ with b ∈ G.starFinset X, Real.exp (-(c * (2 * Real.log Δ + 1)) * size X) ≤
      2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1))) :=
  sum_exp_neg_mul_starFinset_le_of_count size (fun v =>
    sum_exp_neg_mul_le_of_card_le hΔ₁ hΔ v _
      (fun S hS => ⟨(mem_filter.1 hS).2, hΛ S (mem_filter.1 hS).1⟩) size
      (fun S _ => hsize₀ S) (fun S hS => hvol S (mem_filter.1 hS).1) le_rfl) b

/-- The majorant of the stars, with the size read on their vertices, is that of the sets. -/
theorem sizeMajorant_starFinset {ε κ κ' c₃ : ℝ} (X : Finset V) :
    sizeMajorant G.starFinset (fun S => size S.toLeft) ε κ κ' c₃ X =
      sizeMajorant id size ε κ κ' c₃ X := by
  simp only [sizeMajorant, toLeft_starFinset, id]

/-- **The entropy estimate for the stars, from a count per vertex and a small budget**: if the
sets `X ∈ Λ` satisfy `#X ≤ c (size X + 1)` and `∑_{X ∈ Λ, v ∈ X} e^{-κ₀ size X} ≤ K₀` for every
vertex, then with `A = 2 ε K₀ e^{θ + κ' c₃}`, `κ ≥ κ' + κ₀ + θ` and `A (Δ + 1) c ≤ θ`,
`∑_{X ∈ Λ, b ∈ star X} sizeMajorant X e^{A #star X} ≤ A` for every vertex or edge `b`. -/
theorem sum_sizeMajorant_starFinset_mul_exp_le_of_count (hΔ : ∀ v, G.degree v ≤ Δ)
    (hsize₀ : ∀ S, 0 ≤ size S) (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) {κ₀ K₀ : ℝ}
    (hcount : ∀ v : V, ∑ X ∈ Λ with v ∈ X, Real.exp (-κ₀ * size X) ≤ K₀) {ε κ κ' c₃ θ : ℝ}
    (hε : 0 ≤ ε) (hK₀ : 0 ≤ K₀) (hκ : κ' + κ₀ + θ ≤ κ)
    (hθ : ε * (2 * K₀) * Real.exp (θ + κ' * c₃) * ((Δ + 1) * c) ≤ θ) (b : V ⊕ Sym2 V) :
    ∑ X ∈ Λ with b ∈ G.starFinset X, sizeMajorant id size ε κ κ' c₃ X *
      Real.exp (ε * (2 * K₀) * Real.exp (θ + κ' * c₃) * #(G.starFinset X)) ≤
        ε * (2 * K₀) * Real.exp (θ + κ' * c₃) := by
  have h := sum_sizeMajorant_mul_exp_le_of_mul_le G.starFinset (fun S => size S.toLeft)
    (c₁ := (Δ + 1) * c) (K₀ := 2 * K₀) (κ₀ := κ₀) (κ := κ) (κ' := κ') (c := c₃) hε
    (by positivity) (fun _ => hsize₀ _) (b := b) (s := Λ)
    (fun X hX _ => by simpa using card_starFinset_le_mul hΔ (hvol X hX))
    (by simpa using sum_exp_neg_mul_starFinset_le_of_count size hcount b) hκ hθ
  simpa only [sizeMajorant_starFinset] using h

/-- The entropy estimate for the stars from the domain count, with `A ≤ 1` and the loss
`θ = (Δ + 1) c`. -/
theorem sum_sizeMajorant_starFinset_mul_exp_le (hΔ₁ : 1 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) {ε κ κ' c₃ : ℝ} (hε : 0 ≤ ε)
    (hκ : κ' + c * (2 * Real.log Δ + 1) + (Δ + 1) * c ≤ κ)
    (hA : ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
      Real.exp ((Δ + 1) * c + κ' * c₃) ≤ 1) (b : V ⊕ Sym2 V) :
    ∑ X ∈ Λ with b ∈ G.starFinset X, sizeMajorant id size ε κ κ' c₃ X *
      Real.exp (ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) /
        ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) * Real.exp ((Δ + 1) * c + κ' * c₃) *
          #(G.starFinset X)) ≤
      ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
        Real.exp ((Δ + 1) * c + κ' * c₃) := by
  have h := sum_sizeMajorant_mul_exp_le_of_forall G.starFinset (fun S => size S.toLeft)
    (K₀ := 2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1))))
    (κ₀ := c * (2 * Real.log Δ + 1)) (κ := κ) (κ' := κ') (c := c₃) (θ := (Δ + 1) * c) hε
    (fun _ => hsize₀ _) (b := b) (s := Λ)
    (fun X hX _ => (mul_le_of_le_one_left (Nat.cast_nonneg _) hA).trans
      (by simpa using card_starFinset_le_mul hΔ (hvol X hX)))
    (by simpa using sum_exp_neg_mul_starFinset_le size hΔ₁ hΔ hsize₀ hΛ hvol b) hκ
  simpa only [sizeMajorant_starFinset] using h

variable {size}

omit [G.LocallyFinite] in
/-- (G3) for the stars: Bałaban's composition inequality (CMP 116 (2.27)) for subfamilies of `Λ`
with connected union gives the subadditivity of the size along connected clusters. -/
theorem size_biUnion_le_of_connected_clusterGraph {c₃ : ℝ}
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    (hsize₀ : ∀ S, 0 ≤ size S) (hc₃ : 0 ≤ c₃) {n : ℕ} {X : Fin (n + 1) → Finset V}
    (hXΛ : ∀ i, X i ∈ Λ) (hX : (G.overlapGraph.clusterGraph X).Connected) :
    size (univ.biUnion X) ≤ ∑ i, size (X i) + c₃ * n := by
  have hD : (univ.image X).biUnion id = univ.biUnion X := by
    ext v
    simp
  have hconn := connected_induce_biUnion_of_connected_clusterGraph (fun i => hΛ _ (hXΛ i)) hX
  have h := hcomp (univ.image X) (fun Y hY => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hY
    exact hXΛ i) (by rwa [hD])
  rw [hD] at h
  have himg : ∑ Y ∈ univ.image X, (size Y + c₃) ≤ ∑ i, (size (X i) + c₃) :=
    sum_image_le_of_nonneg fun Y _ => add_nonneg (hsize₀ Y) hc₃
  have hsum : ∑ i, (size (X i) + c₃) = ∑ i, size (X i) + (n + 1) * c₃ := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  linarith

variable [DecidableRel G.Adj]

/-- **The cluster expansion of a polymer gas of connected sets, from the entropy estimate of the
stars**, with activities in a commutative complex Banach algebra: if the connected sets `X ∈ Λ`
satisfy `‖w X‖ ≤ ε e^{-κ size X}` and `∑_{X ∈ Λ, b ∈ star X} sizeMajorant X e^{A #star X} ≤ A` for
every vertex or edge `b`, then `Z_Λ = exp (∑ₙ clusterTerm n)` for the overlap graph. -/
theorem indepPartitionFunction_overlapGraph_eq_normedSpaceExp_of_entropy [CompleteSpace 𝔸]
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    {ε κ κ' c₃ A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) :
    G.overlapGraph.indepPartitionFunction w Λ =
      NormedSpace.exp (∑' n, G.overlapGraph.clusterTerm w Λ n) :=
  indepPartitionFunction_eq_normedSpaceExp_of_entropy (supp := G.starFinset)
    (d := fun S => size S.toLeft) (fun X hX => starFinset_nonempty (hΛ X hX))
    (fun X _ Y _ h => (overlapGraph_adj_iff_not_disjoint_starFinset.1 h).2) hε hκ' hc₃
    (fun _ => hsize₀ _) (fun b => by simpa only [sizeMajorant_starFinset] using hent b)
    (fun X hX => by simpa using hw X hX)

/-- **The cluster expansion of a polymer gas of connected sets** (CMP 116 (2.11)–(2.12)), with
activities in a commutative complex Banach algebra: with `κ₀ = c (2 log Δ + 1)`,
`K₀ = e^{κ₀} / (Δ² (e - 1))`, if the connected sets `X ∈ Λ` satisfy `#X ≤ c (size X + 1)` and
`‖w X‖ ≤ ε e^{-κ size X}`, `κ ≥ κ₀ + (Δ + 1) c` and `2 ε K₀ e^{(Δ + 1) c} ≤ 1`, then
`Z_Λ = exp (∑ₙ clusterTerm n)` for the overlap graph. -/
theorem indepPartitionFunction_overlapGraph_eq_normedSpaceExp [CompleteSpace 𝔸] (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ)
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) {ε κ : ℝ} (hε : 0 ≤ ε)
    (hκ : c * (2 * Real.log Δ + 1) + (Δ + 1) * c ≤ κ)
    (hA : ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
      Real.exp ((Δ + 1) * c) ≤ 1)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) :
    G.overlapGraph.indepPartitionFunction w Λ =
      NormedSpace.exp (∑' n, G.overlapGraph.clusterTerm w Λ n) :=
  indepPartitionFunction_overlapGraph_eq_normedSpaceExp_of_entropy hsize₀ hΛ hε le_rfl le_rfl
    (sum_sizeMajorant_starFinset_mul_exp_le (κ' := 0) (c₃ := 0) size hΔ₁ hΔ hsize₀ hΛ hvol hε
      (by linarith) (by simpa using hA)) hw

omit [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] in
/-- **The cluster expansion of a polymer gas of connected sets** (CMP 116 (2.11)–(2.12)): with
`κ₀ = c (2 log Δ + 1)`, `K₀ = e^{κ₀} / (Δ² (e - 1))`, if the connected sets `X ∈ Λ` satisfy
`#X ≤ c (size X + 1)` and `‖w X‖ ≤ ε e^{-κ size X}`, `κ ≥ κ₀ + (Δ + 1) c` and
`2 ε K₀ e^{(Δ + 1) c} ≤ 1`, then `Z_Λ = exp (∑ₙ clusterTerm n)` for the overlap graph. -/
theorem indepPartitionFunction_overlapGraph_eq_exp (hΔ₁ : 1 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) {ε κ : ℝ} (hε : 0 ≤ ε)
    (hκ : c * (2 * Real.log Δ + 1) + (Δ + 1) * c ≤ κ)
    (hA : ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
      Real.exp ((Δ + 1) * c) ≤ 1)
    {w : Finset V → ℂ} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) :
    G.overlapGraph.indepPartitionFunction w Λ =
      Complex.exp (∑' n, G.overlapGraph.clusterTerm w Λ n) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact indepPartitionFunction_overlapGraph_eq_normedSpaceExp hΔ₁ hΔ hsize₀ hΛ hvol hε hκ hA hw

omit [DecidableRel G.Adj] in
/-- **The local decomposition of a polymer gas of connected sets, from the entropy estimate of
the stars**: under the hypotheses of
`indepPartitionFunction_overlapGraph_eq_normedSpaceExp_of_entropy`, the cluster series is the
sum, over the vertex sets `X ⊆ ⋃ Λ`, of `𝐄(X) = G.overlapGraph.localClusterSum id w Λ X`, and
each series `∑ₙ ‖localClusterTerm X n‖` defining `𝐄(X)` converges. -/
theorem tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum_of_entropy [CompleteSpace 𝔸]
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    {ε κ κ' c₃ A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) :
    ∑' n, G.overlapGraph.clusterTerm w Λ n =
      ∑ X ∈ (Λ.biUnion id).powerset, G.overlapGraph.localClusterSum id w Λ X ∧
    ∀ X : Finset V, Summable fun n => ‖G.overlapGraph.localClusterTerm id w Λ X n‖ := by
  classical
  have hent' : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant G.starFinset (fun S => size S.toLeft) ε κ κ' c₃ X *
        Real.exp (A * #(G.starFinset X)) ≤ A := fun b => by
    simpa only [sizeMajorant_starFinset] using hent b
  have hne := fun X hX => starFinset_nonempty (G := G) (hΛ X hX)
  have hG := fun X (_ : X ∈ Λ) Y (_ : Y ∈ Λ) (h : G.overlapGraph.Adj X Y) =>
    (overlapGraph_adj_iff_not_disjoint_starFinset.1 h).2
  have hw' : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size (G.starFinset X).toLeft) := fun X hX => by
    simpa using hw X hX
  refine ⟨?_, fun X => summable_localClusterTerm_of_entropy (G := G.overlapGraph)
    (supp := G.starFinset) (d := fun S => size S.toLeft) hne hG hε hκ' hc₃ (fun _ => hsize₀ _)
    hent' hw' id X⟩
  have hKP := KoteckyPreissCriterion.comap_val_of_entropy G.overlapGraph G.starFinset
    (fun S => size S.toLeft) hne hG hε hent'
  have h := hKP.tsum_clusterTerm_eq_sum_localClusterSum (fun x : Λ => id (x : Finset V))
    (fun x => norm_le_sizeMajorant (fun _ => hsize₀ _) hε hκ' hc₃ (hw' x x.2)) univ
  rw [biUnion_univ_comap_val] at h
  simp_rw [clusterTerm_comap_val, localClusterSum_comap_val] at h
  exact h

omit [DecidableRel G.Adj] in
/-- **The local decomposition of a polymer gas of connected sets** (CMP 116 (2.13)): under the
hypotheses of `indepPartitionFunction_overlapGraph_eq_exp`, the cluster series is the sum, over
the vertex sets `X ⊆ ⋃ Λ`, of `𝐄(X) = G.overlapGraph.localClusterSum id w Λ X`, the clusters of
polymers of `Λ` whose union is `X`. -/
theorem tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum [CompleteSpace 𝔸] (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) {ε κ : ℝ} (hε : 0 ≤ ε)
    (hκ : c * (2 * Real.log Δ + 1) + (Δ + 1) * c ≤ κ)
    (hA : ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
      Real.exp ((Δ + 1) * c) ≤ 1)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) :
    ∑' n, G.overlapGraph.clusterTerm w Λ n =
      ∑ X ∈ (Λ.biUnion id).powerset, G.overlapGraph.localClusterSum id w Λ X :=
  (tsum_clusterTerm_overlapGraph_eq_sum_localClusterSum_of_entropy hsize₀ hΛ hε le_rfl le_rfl
    (sum_sizeMajorant_starFinset_mul_exp_le (κ' := 0) (c₃ := 0) size hΔ₁ hΔ hsize₀ hΛ hvol hε
      (by linarith) (by simpa using hA)) hw).1

omit [G.LocallyFinite] [DecidableRel G.Adj] [NormOneClass 𝔸] in
/-- The local terms of every order live on connected sets. -/
theorem localClusterTerm_overlapGraph_eq_zero (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    {Y : Finset V} (hY : ¬ (G.induce (Y : Set V)).Connected) (w : Finset V → 𝔸) (n : ℕ) :
    G.overlapGraph.localClusterTerm id w Λ Y n = 0 := by
  rw [localClusterTerm, sum_eq_zero, smul_zero]
  intro X hX
  rw [mem_filter, Fintype.mem_piFinset] at hX
  rw [clusterCoeff_eq_zero_of_not_connected _ fun hc => hY ?_, Int.cast_zero, zero_mul]
  rw [← hX.2]
  exact connected_induce_biUnion_of_connected_clusterGraph (fun i => hΛ _ (hX.1 i)) hc

omit [G.LocallyFinite] [DecidableRel G.Adj] [NormOneClass 𝔸] in
/-- **The local terms live on connected sets**: if the polymers of `Λ` are connected, then
`𝐄(X) = G.overlapGraph.localClusterSum id w Λ X` vanishes unless `X` is connected, since a
connected cluster has a connected union. -/
theorem localClusterSum_overlapGraph_eq_zero (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    {Y : Finset V} (hY : ¬ (G.induce (Y : Set V)).Connected) (w : Finset V → 𝔸) :
    G.overlapGraph.localClusterSum id w Λ Y = 0 := by
  unfold localClusterSum
  simp_rw [localClusterTerm_overlapGraph_eq_zero hΛ hY w, tsum_zero]

omit [DecidableRel G.Adj] in
/-- **Absolute convergence of the local terms of a gas of connected sets**: under the hypotheses
of `indepPartitionFunction_overlapGraph_eq_normedSpaceExp_of_entropy`, each series
`∑ₙ ‖localClusterTerm X n‖` defining `𝐄(X)` converges. -/
theorem summable_localClusterTerm_overlapGraph_of_entropy (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    {ε κ κ' c₃ A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) (X : Finset V) :
    Summable fun n => ‖G.overlapGraph.localClusterTerm id w Λ X n‖ :=
  summable_localClusterTerm_of_entropy (G := G.overlapGraph) (supp := G.starFinset)
    (d := fun S => size S.toLeft) (fun X hX => starFinset_nonempty (hΛ X hX))
    (fun X _ Y _ h => (overlapGraph_adj_iff_not_disjoint_starFinset.1 h).2) hε hκ' hc₃
    (fun _ => hsize₀ _) (fun b => by simpa only [sizeMajorant_starFinset] using hent b)
    (fun X hX => by simpa using hw X hX) id X

omit [DecidableRel G.Adj] in
/-- **The localized cluster expansion of a polymer gas of connected sets, from the entropy
estimate of the stars, absolutely**: if the connected sets `X ∈ Λ` satisfy the composition
inequality `size (⋃ D) + c₃ ≤ ∑_{Y ∈ D} (size Y + c₃)` for `D ⊆ Λ` with connected union
(CMP 116 (2.27)), `‖w X‖ ≤ ε e^{-κ size X}` and
`∑_{X ∈ Λ, b ∈ star X} sizeMajorant X e^{A #star X} ≤ A` for every vertex or edge `b`, then
`∑_{X ∋ v} (∑ₙ ‖𝐄ₙ(X)‖) e^{κ' size X} ≤ A e^{-κ' c₃}` for every vertex `v`, where
`𝐄ₙ(X) = G.overlapGraph.localClusterTerm id w Λ X n`. -/
theorem sum_tsum_norm_localClusterTerm_overlapGraph_mul_exp_le_of_entropy (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) (v : V) :
    ∑ X ∈ (Λ.biUnion id).powerset with v ∈ X,
        (∑' n, ‖G.overlapGraph.localClusterTerm id w Λ X n‖) * Real.exp (κ' * size X) ≤
      A * Real.exp (-(κ' * c₃)) := by
  classical
  have h := sum_tsum_norm_localClusterTerm_mul_exp_le_of_entropy_of_forall_mem
    (G := G.overlapGraph)
    (supp := G.starFinset) (d := fun S => size S.toLeft) (c := c₃) (κ := κ) (κ' := κ') (ε := ε)
    (fun X hX => starFinset_nonempty (hΛ X hX))
    (fun X _ Y _ h => (overlapGraph_adj_iff_not_disjoint_starFinset.1 h).2) hε hκ' hc₃
    (fun _ => hsize₀ _)
    (fun n X hXΛ hX => by
      rw [← starFinset_biUnion, toLeft_starFinset]
      simpa using size_biUnion_le_of_connected_clusterGraph hΛ hcomp hsize₀ hc₃ hXΛ hX)
    (fun b => by simpa only [sizeMajorant_starFinset] using hent b)
    (w := w) (fun X hX => by simpa using hw X hX) (Sum.inl v)
  set g : Finset (V ⊕ Sym2 V) → ℝ := fun Y =>
    (∑' n, ‖G.overlapGraph.localClusterTerm G.starFinset w Λ Y n‖) *
      Real.exp (κ' * size Y.toLeft) with hg
  have hstar : ∀ X : Finset V, (∑' n, ‖G.overlapGraph.localClusterTerm id w Λ X n‖) *
      Real.exp (κ' * size X) = g (G.starFinset X) := fun X => by
    simp only [hg, toLeft_starFinset]
    congr 1
    exact tsum_congr fun n => congrArg norm (localClusterTerm_comp G.overlapGraph id
      starFinset_injective starFinset_union starFinset_empty w Λ X n).symm
  calc ∑ X ∈ (Λ.biUnion id).powerset with v ∈ X,
        (∑' n, ‖G.overlapGraph.localClusterTerm id w Λ X n‖) * Real.exp (κ' * size X)
      = ∑ Y ∈ ((Λ.biUnion id).powerset.filter (v ∈ ·)).image G.starFinset, g Y := by
        rw [sum_image fun X _ Y _ h => starFinset_injective h]
        exact sum_congr rfl fun X _ => hstar X
    _ ≤ ∑ Y ∈ (Λ.biUnion G.starFinset).powerset with Sum.inl v ∈ Y, g Y := by
        refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => by positivity
        obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
        obtain ⟨hXΛ, hvX⟩ := mem_filter.1 hX
        refine mem_filter.2 ⟨mem_powerset.2 ((starFinset_mono (mem_powerset.1 hXΛ)).trans ?_),
          inl_mem_starFinset.2 hvX⟩
        rw [starFinset_biUnion]
        rfl
    _ ≤ _ := h

omit [DecidableRel G.Adj] in
/-- **The localized cluster expansion of a polymer gas of connected sets, from the entropy
estimate of the stars**: under the hypotheses of
`sum_tsum_norm_localClusterTerm_overlapGraph_mul_exp_le_of_entropy`,
`∑_{X ∋ v} ‖𝐄(X)‖ e^{κ' size X} ≤ A e^{-κ' c₃}` for every vertex `v`. -/
theorem sum_norm_localClusterSum_overlapGraph_mul_exp_le_of_entropy (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) (v : V) :
    ∑ X ∈ (Λ.biUnion id).powerset with v ∈ X,
        ‖G.overlapGraph.localClusterSum id w Λ X‖ * Real.exp (κ' * size X) ≤
      A * Real.exp (-(κ' * c₃)) :=
  le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm
    (summable_localClusterTerm_overlapGraph_of_entropy hsize₀ hΛ hε hκ' hc₃ hent hw X))
      (Real.exp_pos _).le)
    (sum_tsum_norm_localClusterTerm_overlapGraph_mul_exp_le_of_entropy hsize₀ hΛ hcomp hε hκ' hc₃
      hent hw v)

omit [DecidableRel G.Adj] in
/-- **The localized cluster expansion of a polymer gas of connected sets** (CMP 116
(2.39)–(2.41), with the corrections of [CA] II (d2), (d3)). Let `G` have degree at most `Δ ≥ 1`,
`κ₀ = c (2 log Δ + 1)`, `K₀ = e^{κ₀} / (Δ² (e - 1))`, and let the connected sets `X ∈ Λ` satisfy
the volume bound `#X ≤ c (size X + 1)`, the composition inequality
`size (⋃ D) + c₃ ≤ ∑_{Y ∈ D} (size Y + c₃)` for `D ⊆ Λ` with connected union (CMP 116 (2.27)),
and `‖w X‖ ≤ ε e^{-κ size X}`. If `κ ≥ κ' + κ₀ + (Δ + 1) c` and
`2 ε K₀ e^{(Δ + 1) c + κ' c₃} ≤ 1`, then for every vertex `v`
`∑_{X ∋ v} ‖𝐄(X)‖ e^{κ' size X} ≤ 2 ε K₀ e^{(Δ + 1) c}`. -/
theorem sum_norm_localClusterSum_overlapGraph_mul_exp_le (hΔ₁ : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hκ : κ' + c * (2 * Real.log Δ + 1) + (Δ + 1) * c ≤ κ)
    (hA : ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
      Real.exp ((Δ + 1) * c + κ' * c₃) ≤ 1)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) (v : V) :
    ∑ X ∈ (Λ.biUnion id).powerset with v ∈ X,
        ‖G.overlapGraph.localClusterSum id w Λ X‖ * Real.exp (κ' * size X) ≤
      ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
        Real.exp ((Δ + 1) * c) := by
  have h := sum_norm_localClusterSum_overlapGraph_mul_exp_le_of_entropy hsize₀ hΛ hcomp hε hκ'
    hc₃ (sum_sizeMajorant_starFinset_mul_exp_le size hΔ₁ hΔ hsize₀ hΛ hvol hε hκ hA) hw v
  rwa [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, add_neg_cancel_right] at h

omit [DecidableRel G.Adj] in
/-- **The bound on each local series, from the entropy estimate of the stars**: under the
hypotheses of `sum_tsum_norm_localClusterTerm_overlapGraph_mul_exp_le_of_entropy`, every nonempty
vertex set `X` has `∑ₙ ‖𝐄ₙ(X)‖ ≤ A e^{-κ' c₃} e^{-κ' size X}`. -/
theorem tsum_norm_localClusterTerm_overlapGraph_le_of_entropy (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) {X : Finset V}
    (hX : X.Nonempty) :
    ∑' n, ‖G.overlapGraph.localClusterTerm id w Λ X n‖ ≤
      A * Real.exp (-(κ' * c₃)) * Real.exp (-κ' * size X) := by
  obtain ⟨v, hv⟩ := hX
  have hA0 : 0 ≤ A := (sum_nonneg fun Y _ => mul_nonneg
    (sizeMajorant_nonneg id size hε Y) (Real.exp_pos _).le).trans (hent (Sum.inl v))
  by_cases hXc : (G.induce (X : Set V)).Connected
  swap
  · simp_rw [localClusterTerm_overlapGraph_eq_zero hΛ hXc, norm_zero, tsum_zero]
    positivity
  by_cases hXΛ : X ⊆ Λ.biUnion id
  swap
  · simp_rw [localClusterTerm_eq_zero_of_not_subset _ _ _ hXΛ, norm_zero, tsum_zero]
    positivity
  have hsum := sum_tsum_norm_localClusterTerm_overlapGraph_mul_exp_le_of_entropy hsize₀ hΛ hcomp
    hε hκ' hc₃ hent hw v
  have hterm := single_le_sum (f := fun X => (∑' n, ‖G.overlapGraph.localClusterTerm id w Λ X n‖) *
      Real.exp (κ' * size X)) (s := ((Λ.biUnion id).powerset.filter (v ∈ ·)))
    (fun _ _ => mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (Real.exp_pos _).le)
    (mem_filter.2 ⟨mem_powerset.2 hXΛ, hv⟩)
  rw [neg_mul, Real.exp_neg (κ' * size X), ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hterm.trans hsum

omit [DecidableRel G.Adj] in
/-- **The bound on each local term, from the entropy estimate of the stars**: under the
hypotheses of `sum_norm_localClusterSum_overlapGraph_mul_exp_le_of_entropy`, every nonempty vertex
set `X` has `‖𝐄(X)‖ ≤ A e^{-κ' c₃} e^{-κ' size X}`. -/
theorem norm_localClusterSum_overlapGraph_le_of_entropy (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) {X : Finset V}
    (hX : X.Nonempty) :
    ‖G.overlapGraph.localClusterSum id w Λ X‖ ≤
      A * Real.exp (-(κ' * c₃)) * Real.exp (-κ' * size X) :=
  (norm_tsum_le_tsum_norm (summable_localClusterTerm_overlapGraph_of_entropy hsize₀ hΛ hε hκ' hc₃
    hent hw X)).trans
    (tsum_norm_localClusterTerm_overlapGraph_le_of_entropy hsize₀ hΛ hcomp hε hκ' hc₃ hent hw hX)

omit [DecidableRel G.Adj] in
/-- **The tail of the local series**: if the entropy estimate of the stars holds for the doubled
activities (`sizeMajorant` with `2 ε`), then for every nonempty vertex set `X` and every `N` the
terms of order `> N` satisfy `∑_{n > N} ‖𝐄ₙ(X)‖ ≤ 2^{-(N+1)} A e^{-κ' c₃} e^{-κ' size X}`. The local
term `𝐄ₙ` is homogeneous of degree `n` in the activities (`localClusterTerm_smul`). -/
theorem tsum_norm_localClusterTerm_overlapGraph_add_le_of_entropy (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size (2 * ε) κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) {X : Finset V}
    (hX : X.Nonempty) (N : ℕ) :
    ∑' k, ‖G.overlapGraph.localClusterTerm id w Λ X (k + (N + 1))‖ ≤
      (2 : ℝ)⁻¹ ^ (N + 1) * (A * Real.exp (-(κ' * c₃)) * Real.exp (-κ' * size X)) := by
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : Finset V → 𝔸, w₂ = fun Y => (2 : ℂ) • w Y := ⟨_, rfl⟩
  have hw₂b : ∀ Y ∈ Λ, ‖w₂ Y‖ ≤ 2 * ε * Real.exp (-κ * size Y) := fun Y hY => by
    rw [hw₂, norm_smul, Complex.norm_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw Y hY) zero_le_two
  have hε₂ : 0 ≤ 2 * ε := by positivity
  set t₂ : ℕ → ℝ := fun m => ‖G.overlapGraph.localClusterTerm id w₂ Λ X m‖ with ht₂
  have hs : Summable t₂ :=
    summable_localClusterTerm_overlapGraph_of_entropy hsize₀ hΛ hε₂ hκ' hc₃ hent hw₂b X
  have hM : ∑' m, t₂ m ≤ A * Real.exp (-(κ' * c₃)) * Real.exp (-κ' * size X) :=
    tsum_norm_localClusterTerm_overlapGraph_le_of_entropy hsize₀ hΛ hcomp hε₂ hκ' hc₃ hent hw₂b hX
  have hterm : ∀ m, ‖G.overlapGraph.localClusterTerm id w Λ X m‖ = (2 : ℝ)⁻¹ ^ m * t₂ m :=
    fun m => by
      simp only [ht₂, hw₂]
      rw [localClusterTerm_smul (r := 2) (w := w), norm_smul, norm_pow, Complex.norm_ofNat,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  have hs' : Summable fun k => t₂ (k + (N + 1)) := (summable_nat_add_iff (N + 1)).2 hs
  have htail : ∑' k, t₂ (k + (N + 1)) ≤ ∑' m, t₂ m := by
    rw [← hs.sum_add_tsum_nat_add (N + 1)]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)
  have hle : ∀ k, (2 : ℝ)⁻¹ ^ (k + (N + 1)) * t₂ (k + (N + 1)) ≤
      (2 : ℝ)⁻¹ ^ (N + 1) * t₂ (k + (N + 1)) := fun k =>
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_add_left _ _)) (norm_nonneg _)
  calc ∑' k, ‖G.overlapGraph.localClusterTerm id w Λ X (k + (N + 1))‖
      = ∑' k, (2 : ℝ)⁻¹ ^ (k + (N + 1)) * t₂ (k + (N + 1)) := tsum_congr fun k => hterm _
    _ ≤ ∑' k, (2 : ℝ)⁻¹ ^ (N + 1) * t₂ (k + (N + 1)) :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun k => by positivity) hle
          (hs'.mul_left _)) (hs'.mul_left _)
    _ = (2 : ℝ)⁻¹ ^ (N + 1) * ∑' k, t₂ (k + (N + 1)) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (htail.trans hM) (by positivity)

omit [G.LocallyFinite] [DecidableRel G.Adj] [NormOneClass 𝔸] in
/-- The absolute local terms of every order live on connected sets. -/
theorem localClusterTermAbs_overlapGraph_eq_zero
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {Y : Finset V}
    (hY : ¬ (G.induce (Y : Set V)).Connected) (κ : Finset V → ℝ) (n : ℕ) :
    G.overlapGraph.localClusterTermAbs id κ Λ Y n = 0 := by
  rw [localClusterTermAbs, sum_eq_zero, mul_zero]
  intro X hX
  rw [mem_filter, Fintype.mem_piFinset] at hX
  rw [clusterCoeff_eq_zero_of_not_connected _ fun hc => hY ?_, Int.cast_zero, abs_zero, zero_mul]
  rw [← hX.2]
  exact connected_induce_biUnion_of_connected_clusterGraph (fun i => hΛ _ (hX.1 i)) hc

omit [DecidableRel G.Adj] [NormOneClass 𝔸] in
/-- **The absolute local terms of a gas of connected sets, from the entropy estimate of the
stars**: under the hypotheses of `sum_tsum_norm_localClusterTerm_overlapGraph_mul_exp_le_of_entropy`
other than the activities, the absolute local series of the majorant `ε e^{-κ size X}` satisfy
`∑_{X ∋ v} (∑ₙ 𝐄ₙ^{abs}(X)) e^{κ' size X} ≤ A e^{-κ' c₃}` for every vertex `v`. -/
theorem sum_tsum_localClusterTermAbs_overlapGraph_mul_exp_le_of_entropy
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A) (v : V) :
    ∑ X ∈ (Λ.biUnion id).powerset with v ∈ X,
        (∑' n, G.overlapGraph.localClusterTermAbs id (fun Y => ε * Real.exp (-κ * size Y)) Λ X n) *
          Real.exp (κ' * size X) ≤
      A * Real.exp (-(κ' * c₃)) := by
  classical
  have h := sum_tsum_localClusterTermAbs_mul_exp_le_of_entropy_of_forall_mem
    (G := G.overlapGraph) (supp := G.starFinset) (d := fun S => size S.toLeft) (c := c₃) (κ := κ)
    (κ' := κ') (ε := ε) (fun X hX => starFinset_nonempty (hΛ X hX))
    (fun X _ Y _ h => (overlapGraph_adj_iff_not_disjoint_starFinset.1 h).2) hε hκ' hc₃
    (fun _ => hsize₀ _)
    (fun n X hXΛ hX => by
      rw [← starFinset_biUnion, toLeft_starFinset]
      simpa using size_biUnion_le_of_connected_clusterGraph hΛ hcomp hsize₀ hc₃ hXΛ hX)
    (fun b => by simpa only [sizeMajorant_starFinset] using hent b) (Sum.inl v)
  simp only [toLeft_starFinset] at h
  set g : Finset (V ⊕ Sym2 V) → ℝ := fun Y =>
    (∑' n, G.overlapGraph.localClusterTermAbs G.starFinset
      (fun Y => ε * Real.exp (-κ * size Y)) Λ Y n) * Real.exp (κ' * size Y.toLeft) with hg
  have hstar : ∀ X : Finset V,
      (∑' n, G.overlapGraph.localClusterTermAbs id (fun Y => ε * Real.exp (-κ * size Y)) Λ X n) *
        Real.exp (κ' * size X) = g (G.starFinset X) := fun X => by
    simp only [hg, toLeft_starFinset]
    congr 1
    exact tsum_congr fun n => (localClusterTermAbs_comp G.overlapGraph id
      starFinset_injective starFinset_union starFinset_empty _ Λ X n).symm
  calc ∑ X ∈ (Λ.biUnion id).powerset with v ∈ X,
        (∑' n, G.overlapGraph.localClusterTermAbs id (fun Y => ε * Real.exp (-κ * size Y)) Λ X n) *
          Real.exp (κ' * size X)
      = ∑ Y ∈ ((Λ.biUnion id).powerset.filter (v ∈ ·)).image G.starFinset, g Y := by
        rw [sum_image fun X _ Y _ h => starFinset_injective h]
        exact sum_congr rfl fun X _ => hstar X
    _ ≤ ∑ Y ∈ (Λ.biUnion G.starFinset).powerset with Sum.inl v ∈ Y, g Y := by
        refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun Y _ _ => mul_nonneg
          (tsum_nonneg fun n => localClusterTermAbs_nonneg _ (fun x _ => by positivity) _ _)
          (Real.exp_pos _).le
        obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
        obtain ⟨hXΛ, hvX⟩ := mem_filter.1 hX
        refine mem_filter.2 ⟨mem_powerset.2 ((starFinset_mono (mem_powerset.1 hXΛ)).trans ?_),
          inl_mem_starFinset.2 hvX⟩
        rw [starFinset_biUnion]
        rfl
    _ ≤ _ := h

omit [DecidableRel G.Adj] [NormOneClass 𝔸] in
/-- **The bound on each absolute local series**: under the hypotheses of
`sum_tsum_localClusterTermAbs_overlapGraph_mul_exp_le_of_entropy`, every nonempty vertex set `X`
has `∑ₙ 𝐄ₙ^{abs}(X) ≤ A e^{-κ' c₃} e^{-κ' size X}`. -/
theorem tsum_localClusterTermAbs_overlapGraph_le_of_entropy (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size ε κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A) {X : Finset V}
    (hX : X.Nonempty) :
    ∑' n, G.overlapGraph.localClusterTermAbs id (fun Y => ε * Real.exp (-κ * size Y)) Λ X n ≤
      A * Real.exp (-(κ' * c₃)) * Real.exp (-κ' * size X) := by
  obtain ⟨v, hv⟩ := hX
  have hA0 : 0 ≤ A := (sum_nonneg fun Y _ => mul_nonneg
    (sizeMajorant_nonneg id size hε Y) (Real.exp_pos _).le).trans (hent (Sum.inl v))
  by_cases hXc : (G.induce (X : Set V)).Connected
  swap
  · simp_rw [localClusterTermAbs_overlapGraph_eq_zero hΛ hXc, tsum_zero]
    positivity
  by_cases hXΛ : X ⊆ Λ.biUnion id
  swap
  · simp_rw [localClusterTermAbs_eq_zero_of_not_subset _ _ _ hXΛ, tsum_zero]
    positivity
  have hsum := sum_tsum_localClusterTermAbs_overlapGraph_mul_exp_le_of_entropy hsize₀ hΛ hcomp hε
    hκ' hc₃ hent v
  have hterm := single_le_sum (f := fun X =>
      (∑' n, G.overlapGraph.localClusterTermAbs id (fun Y => ε * Real.exp (-κ * size Y)) Λ X n) *
        Real.exp (κ' * size X)) (s := ((Λ.biUnion id).powerset.filter (v ∈ ·)))
    (fun _ _ => mul_nonneg (tsum_nonneg fun n => localClusterTermAbs_nonneg _
      (fun x _ => by positivity) _ _) (Real.exp_pos _).le)
    (mem_filter.2 ⟨mem_powerset.2 hXΛ, hv⟩)
  rw [neg_mul, Real.exp_neg (κ' * size X), ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hterm.trans hsum

omit [DecidableRel G.Adj] in
/-- **The local series is Lipschitz in the activities**: if the entropy estimate of the stars
holds for the doubled activities (`sizeMajorant` with `2 ε`), the activities `w, w'` satisfy
`‖w X‖, ‖w' X‖ ≤ ε e^{-κ size X}` and `‖w X - w' X‖ ≤ η ε e^{-κ size X}` on `Λ`, then for every
nonempty `X`, `∑ₙ ‖𝐄ₙ(w)(X) - 𝐄ₙ(w')(X)‖ ≤ η A e^{-κ' c₃} e^{-κ' size X}`. -/
theorem tsum_norm_localClusterTerm_overlapGraph_sub_le_of_entropy (hsize₀ : ∀ S, 0 ≤ size S)
    (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size (2 * ε) κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w w' : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X))
    (hw' : ∀ X ∈ Λ, ‖w' X‖ ≤ ε * Real.exp (-κ * size X)) {η : ℝ} (hη : 0 ≤ η)
    (hww : ∀ X ∈ Λ, ‖w X - w' X‖ ≤ η * (ε * Real.exp (-κ * size X))) {X : Finset V}
    (hX : X.Nonempty) :
    ∑' n, ‖G.overlapGraph.localClusterTerm id w Λ X n -
        G.overlapGraph.localClusterTerm id w' Λ X n‖ ≤
      η * (A * Real.exp (-(κ' * c₃)) * Real.exp (-κ' * size X)) := by
  have hε₂ : 0 ≤ 2 * ε := by positivity
  have e₂ : ∀ n, G.overlapGraph.localClusterTermAbs id (fun Y => 2 * ε * Real.exp (-κ * size Y))
      Λ X n = 2 ^ n * G.overlapGraph.localClusterTermAbs id
        (fun Y => ε * Real.exp (-κ * size Y)) Λ X n := fun n => by
    rw [← localClusterTermAbs_const_mul]
    simp_rw [mul_assoc]
  have hs : Summable fun n => G.overlapGraph.localClusterTermAbs id
      (fun Y => 2 * ε * Real.exp (-κ * size Y)) Λ X n :=
    summable_localClusterTermAbs_of_entropy (G := G.overlapGraph) (supp := G.starFinset)
      (d := fun S => size S.toLeft) (fun X hX => starFinset_nonempty (hΛ X hX))
      (fun X _ Y _ h => (overlapGraph_adj_iff_not_disjoint_starFinset.1 h).2) hε₂ hκ' hc₃
      (fun _ => hsize₀ _) (fun b => by simpa only [sizeMajorant_starFinset] using hent b) id X
      |>.congr fun n => by simp only [toLeft_starFinset]
  have hterm : ∀ n, ‖G.overlapGraph.localClusterTerm id w Λ X n -
      G.overlapGraph.localClusterTerm id w' Λ X n‖ ≤
      η * G.overlapGraph.localClusterTermAbs id (fun Y => 2 * ε * Real.exp (-κ * size Y)) Λ X n :=
    fun n => by
      refine (norm_localClusterTerm_sub_le_abs id hη hw hw' hww X n).trans ?_
      rw [e₂ n]
      have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
      have h0 := localClusterTermAbs_nonneg (G := G.overlapGraph) id
        (κ := fun Y => ε * Real.exp (-κ * size Y)) (Λ := Λ) (fun x _ => by positivity) X n
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hn) hη) h0]
  calc ∑' n, ‖G.overlapGraph.localClusterTerm id w Λ X n -
        G.overlapGraph.localClusterTerm id w' Λ X n‖
      ≤ ∑' n, η * G.overlapGraph.localClusterTermAbs id
          (fun Y => 2 * ε * Real.exp (-κ * size Y)) Λ X n :=
        Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
          (hs.mul_left η)) (hs.mul_left η)
    _ = η * ∑' n, G.overlapGraph.localClusterTermAbs id
          (fun Y => 2 * ε * Real.exp (-κ * size Y)) Λ X n := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (tsum_localClusterTermAbs_overlapGraph_le_of_entropy hsize₀
        hΛ hcomp hε₂ hκ' hc₃ hent hX) hη

omit [DecidableRel G.Adj] in
/-- **Approximating the local term by a truncated local series of nearby activities**: if the
entropy estimate of the stars holds for the doubled activities, `‖w X‖, ‖w' X‖ ≤ ε e^{-κ size X}`
and `‖w X - w' X‖ ≤ η ε e^{-κ size X}` on `Λ`, then for every nonempty `X` and every `N`,
`‖𝐄(w)(X) - ∑_{n ≤ N} 𝐄ₙ(w')(X)‖ ≤ (η + 2^{-(N+1)}) A e^{-κ' c₃} e^{-κ' size X}`. -/
theorem norm_localClusterSum_sub_sum_localClusterTerm_le_of_entropy [CompleteSpace 𝔸]
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' A : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hent : ∀ b : V ⊕ Sym2 V, ∑ X ∈ Λ with b ∈ G.starFinset X,
      sizeMajorant id size (2 * ε) κ κ' c₃ X * Real.exp (A * #(G.starFinset X)) ≤ A)
    {w w' : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X))
    (hw' : ∀ X ∈ Λ, ‖w' X‖ ≤ ε * Real.exp (-κ * size X)) {η : ℝ} (hη : 0 ≤ η)
    (hww : ∀ X ∈ Λ, ‖w X - w' X‖ ≤ η * (ε * Real.exp (-κ * size X))) {X : Finset V}
    (hX : X.Nonempty) (N : ℕ) :
    ‖G.overlapGraph.localClusterSum id w Λ X -
        ∑ n ∈ range (N + 1), G.overlapGraph.localClusterTerm id w' Λ X n‖ ≤
      (η + (2 : ℝ)⁻¹ ^ (N + 1)) * (A * Real.exp (-(κ' * c₃)) * Real.exp (-κ' * size X)) := by
  have hε₂ : 0 ≤ 2 * ε := by positivity
  have hw₂ : ∀ X ∈ Λ, ‖w X‖ ≤ 2 * ε * Real.exp (-κ * size X) := fun X hX =>
    (hw X hX).trans (by nlinarith [Real.exp_pos (-κ * size X)])
  have hw₂' : ∀ X ∈ Λ, ‖w' X‖ ≤ 2 * ε * Real.exp (-κ * size X) := fun X hX =>
    (hw' X hX).trans (by nlinarith [Real.exp_pos (-κ * size X)])
  have hs := summable_localClusterTerm_overlapGraph_of_entropy hsize₀ hΛ hε₂ hκ' hc₃ hent hw₂ X
  have hs' := summable_localClusterTerm_overlapGraph_of_entropy hsize₀ hΛ hε₂ hκ' hc₃ hent hw₂' X
  have hsd : Summable fun n => ‖G.overlapGraph.localClusterTerm id w Λ X n -
      G.overlapGraph.localClusterTerm id w' Λ X n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_sub_le _ _) (hs.add hs')
  have hlip := tsum_norm_localClusterTerm_overlapGraph_sub_le_of_entropy hsize₀ hΛ hcomp hε hκ'
    hc₃ hent hw hw' hη hww hX
  have htail := tsum_norm_localClusterTerm_overlapGraph_add_le_of_entropy hsize₀ hΛ hcomp hε hκ'
    hc₃ hent hw hX N
  have hsplit : G.overlapGraph.localClusterSum id w Λ X =
      ∑ n ∈ range (N + 1), G.overlapGraph.localClusterTerm id w Λ X n +
        ∑' k, G.overlapGraph.localClusterTerm id w Λ X (k + (N + 1)) :=
    (hs.of_norm.sum_add_tsum_nat_add (N + 1)).symm
  have htail' : ‖∑' k, G.overlapGraph.localClusterTerm id w Λ X (k + (N + 1))‖ ≤
      ∑' k, ‖G.overlapGraph.localClusterTerm id w Λ X (k + (N + 1))‖ :=
    norm_tsum_le_tsum_norm ((summable_nat_add_iff (N + 1)
      (f := fun n => ‖G.overlapGraph.localClusterTerm id w Λ X n‖)).2 hs)
  have hd1 : ‖∑ n ∈ range (N + 1), (G.overlapGraph.localClusterTerm id w Λ X n -
      G.overlapGraph.localClusterTerm id w' Λ X n)‖ ≤
      η * (A * Real.exp (-(κ' * c₃)) * Real.exp (-κ' * size X)) := by
    have h1 : ∑ n ∈ range (N + 1), ‖G.overlapGraph.localClusterTerm id w Λ X n -
        G.overlapGraph.localClusterTerm id w' Λ X n‖ ≤ ∑' n, ‖G.overlapGraph.localClusterTerm id
          w Λ X n - G.overlapGraph.localClusterTerm id w' Λ X n‖ :=
      Summable.sum_le_tsum (range (N + 1)) (fun n _ => norm_nonneg _) hsd
    exact (norm_sum_le _ _).trans (h1.trans hlip)
  rw [hsplit, add_sub_right_comm, ← sum_sub_distrib, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hd1 (htail'.trans htail))

omit [DecidableRel G.Adj] in
/-- **The bound on each local term** (CMP 116 (2.41)): under the hypotheses of
`sum_norm_localClusterSum_overlapGraph_mul_exp_le`, every vertex set `X` has
`‖𝐄(X)‖ ≤ 2 ε K₀ e^{(Δ + 1) c} e^{-κ' size X}`. -/
theorem norm_localClusterSum_overlapGraph_le (hΔ₁ : 1 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hsize₀ : ∀ S, 0 ≤ size S) (hΛ : ∀ X ∈ Λ, (G.induce (X : Set V)).Connected)
    (hvol : ∀ X ∈ Λ, (#X : ℝ) ≤ c * (size X + 1)) {c₃ : ℝ}
    (hcomp : ∀ D ⊆ Λ, (G.induce ((D.biUnion id : Finset V) : Set V)).Connected →
      size (D.biUnion id) + c₃ ≤ ∑ Y ∈ D, (size Y + c₃))
    {ε κ κ' : ℝ} (hε : 0 ≤ ε) (hκ' : 0 ≤ κ') (hc₃ : 0 ≤ c₃)
    (hκ : κ' + c * (2 * Real.log Δ + 1) + (Δ + 1) * c ≤ κ)
    (hA : ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
      Real.exp ((Δ + 1) * c + κ' * c₃) ≤ 1)
    {w : Finset V → 𝔸} (hw : ∀ X ∈ Λ, ‖w X‖ ≤ ε * Real.exp (-κ * size X)) (X : Finset V) :
    ‖G.overlapGraph.localClusterSum id w Λ X‖ ≤
      ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) / ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) *
        Real.exp ((Δ + 1) * c) * Real.exp (-κ' * size X) := by
  have hB : 0 ≤ ε * (2 * (Real.exp (c * (2 * Real.log Δ + 1)) /
      ((Δ : ℝ) ^ 2 * (Real.exp 1 - 1)))) * Real.exp ((Δ + 1) * c) := by
    have : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  rcases X.eq_empty_or_nonempty with rfl | hX
  · rw [localClusterSum_empty_eq_zero _ _ _ fun Y hY => (hΛ Y hY).nonempty.elim fun v =>
      ⟨v, v.2⟩, norm_zero]
    positivity
  have h := norm_localClusterSum_overlapGraph_le_of_entropy hsize₀ hΛ hcomp hε hκ' hc₃
    (sum_sizeMajorant_starFinset_mul_exp_le size hΔ₁ hΔ hsize₀ hΛ hvol hε hκ hA) hw hX
  rwa [mul_assoc _ (Real.exp _) (Real.exp (-(κ' * c₃))), ← Real.exp_add,
    add_neg_cancel_right] at h

end ClusterExpansion

end SimpleGraph
