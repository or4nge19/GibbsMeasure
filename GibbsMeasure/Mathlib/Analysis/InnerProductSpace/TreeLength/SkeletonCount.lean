/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Skeleton
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Animal

/-!
# The entropy count of cube domains by their edge size

For a wall-connected set `X` of cubes (of the discrete torus `(ℤ/N)^ι`, or of `ℤ^ι`), the edge size
`d_j(X)` is the least number of cube edges in a connected union of edges contained in `X` meeting
every cube of `X` (`torusTreeLengthIn cubeSkeleton N X`, identified with this sentence by
`isLeast_torusTreeLengthIn_cubeSkeleton`). This file proves YM3's entropy count
(`YM3/YM3_main.tex` at `5d883a6`, Proposition II-18-26, L34995–35004, and its proof
L35027–35041), with `d = #ι`:

* `exists_finset_card_le_of_isLeast_network`: the sets `X ∋ n₀` whose least edge network has `k`
  edges lie in a finset of at most `2ᵈ (2d)^{2k} 2^{2ᵈ (k + 1)}` sets. A least network with
  vertex set `S` has `#S ≤ k + 1` (`card_le_card_add_one_of_network`), `S` is the vertex set of a
  walk of length `2k` from a corner of `n₀` (`mem_image_walkSupports_of_card_le`; `2ᵈ` starting
  corners, `2d` choices per step, `walkSupports`), and `X` is a set of cubes having a corner in
  `S` (at most `2ᵈ (k + 1)` of them);
* `ncard_setOf_torusTreeLengthIn_cubeSkeleton_eq_le` (II-18-27 at `d = #ι`) and its printed case
  `ncard_setOf_torusTreeLengthIn_cubeSkeleton_eq_le_fin_three`:
  `#{X ∈ 𝒟_j : □ ⊂ X, d_j(X) = k} ≤ 2048 · 9216^k` at `d = 3`;
* `tsum_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le_entropy` (II-18-29 at `d = #ι`) and the
  printed case `..._fin_three`: `∑_{X ∋ □} e^{-c d_j(X)} ≤ C_E = 4096` for
  `c ≥ c_E = log 18432`;
* the same on `ℤ^ι` (the infinite lattice of the companion families), where the edge size is
  `treeLength (⋃ n ∈ X, cubeSkeleton n) (unitCube '' X)`: `torusTreeLengthIn_zero` (at `N = 0`,
  `ZMod 0 = ℤ`), `exists_isLeast_treeLength_cubeSkeleton`,
  `summable_exp_neg_mul_treeLength_cubeSkeleton`, `tsum_exp_neg_mul_treeLength_cubeSkeleton_le`.

The carrier's rate for this size (`tsum_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le`,
`κ ≥ 5ᵈ (2 log 2d + 1)`, from the volume bound and the animal count) is not the source's; the
walk encoding of the source gives the rate `log ((2d)² 2^{2ᵈ}) = log 9216` at `d = 3`.
-/

@[expose] public section

open Set SimpleGraph
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **A connected finite set is the vertex set of a walk of every even length `2k`** with
`#S ≤ k + 1`, from any of its points, provided `k = 0` when `S` is a single point: a walk of length
`2 (#S - 1)` (`exists_walk_support_toFinset_eq`) extended by back-and-forth steps inside `S`
(`Walk.exists_detour`). -/
theorem mem_image_walkSupports_of_card_le [DecidableEq V] [G.LocallyFinite] {S : Finset V}
    {x : V} {k : ℕ} (hconn : (G.induce (S : Set V)).Connected) (hx : x ∈ S)
    (hk : S.card ≤ k + 1) (h1 : S.card = 1 → k = 0) :
    S ∈ (G.walkSupports x (2 * k)).image Prod.snd := by
  obtain ⟨w, p, hlen, hsup⟩ := exists_walk_support_toFinset_eq hconn hx
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨x, hx⟩
  by_cases hS : S.card = 1
  · have hk0 := h1 hS
    have := p.mem_walkSupports
    rw [hlen, hsup, hS, Nat.sub_self] at this
    rw [hk0]
    exact Finset.mem_image.2 ⟨_, this, rfl⟩
  · have hnt : (S : Set V).Nontrivial := Finset.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨u, huS, hxu⟩ := exists_adj_mem_of_connected_induce hconn hnt hx
    have key : ∀ t : ℕ, ∃ (w' : V) (q : G.Walk x w'),
        q.length = 2 * (S.card - 1) + 2 * t ∧ q.support.toFinset = S := by
      intro t
      induction t with
      | zero => exact ⟨w, p, by rw [hlen]; ring, hsup⟩
      | succ t ih =>
        obtain ⟨w', q, hq, hqs⟩ := ih
        obtain ⟨q', hl, hs⟩ := q.exists_detour q.start_mem_support hxu
        exact ⟨w', q', by rw [hl, hq]; ring, by rw [hs, hqs, Finset.insert_eq_of_mem huS]⟩
    obtain ⟨w', q, hq, hqs⟩ := key (k - (S.card - 1))
    have := q.mem_walkSupports
    rw [hq, hqs, show 2 * (S.card - 1) + 2 * (k - (S.card - 1)) = 2 * k by omega] at this
    exact Finset.mem_image.2 ⟨_, this, rfl⟩

end SimpleGraph

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Network

variable {R : Type*} [Ring R]

omit [Fintype ι] in
/-- **A connected edge network has at most one vertex more than edges**: if the edges `E` (from
`v` to `v + e_μ`) have their endpoints in `S` and connect `S`, then `#S ≤ #E + 1`
(`Connected.card_vert_le_card_edgeSet_add_one`; each edge of the graph on `S` is one of `E`). -/
theorem card_le_card_add_one_of_network {S : Finset (ι → R)} {E : Finset ((ι → R) × ι)}
    (hE : ∀ e ∈ E, e.1 ∈ S ∧ e.1 + Pi.single e.2 1 ∈ S)
    (hc : ((SimpleGraph.fromRel fun u w : ι → R =>
      ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce (S : Set (ι → R))).Connected) :
    S.card ≤ E.card + 1 := by
  classical
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  have hV : Nat.card ↥(S : Set (ι → R)) = S.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let f : ↥E → Sym2 ↥(S : Set (ι → R)) := fun e ↦
    s(⟨e.1.1, (hE e.1 e.2).1⟩, ⟨e.1.1 + Pi.single e.1.2 1, (hE e.1 e.2).2⟩)
  have hsub : ((SimpleGraph.fromRel fun u w : ι → R =>
      ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce (S : Set (ι → R))).edgeSet ⊆
      ((E.attach.image f : Finset (Sym2 ↥(S : Set (ι → R)))) : Set _) := by
    intro s hs
    induction s using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, SimpleGraph.fromRel_adj] at hs
      rw [Finset.coe_image, Set.mem_image]
      rcases hs.2 with ⟨e, he, hea, heb⟩ | ⟨e, he, heb, hea⟩
      · refine ⟨⟨e, he⟩, Finset.mem_coe.2 (Finset.mem_attach _ _), ?_⟩
        exact Sym2.eq_iff.2 (Or.inl ⟨Subtype.ext hea, Subtype.ext heb⟩)
      · refine ⟨⟨e, he⟩, Finset.mem_coe.2 (Finset.mem_attach _ _), ?_⟩
        exact Sym2.eq_iff.2 (Or.inr ⟨Subtype.ext heb, Subtype.ext hea⟩)
  have h2 := Nat.card_mono (Finset.finite_toSet _) hsub
  have h4 : Nat.card ↥(↑(E.attach.image f) : Set (Sym2 ↥(S : Set (ι → R)))) =
      (E.attach.image f).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h3 := (Finset.card_image_le (s := E.attach) (f := f)).trans_eq E.card_attach
  omega

omit [Fintype ι] in
/-- The vertex set of a connected edge network is connected in the nearest-neighbour graph. -/
theorem connected_induce_cubeWallGraph_of_network {S : Finset (ι → R)}
    {E : Finset ((ι → R) × ι)}
    (hc : ((SimpleGraph.fromRel fun u w : ι → R =>
      ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce (S : Set (ι → R))).Connected) :
    ((cubeWallGraph ι R).induce (S : Set (ι → R))).Connected := by
  refine hc.mono fun a b h ↦ ?_
  rw [SimpleGraph.induce_adj, SimpleGraph.fromRel_adj] at h
  rw [SimpleGraph.induce_adj, cubeWallGraph_adj_iff]
  rcases h.2 with ⟨e, -, hea, heb⟩ | ⟨e, -, heb, hea⟩
  · exact ⟨h.1, e.2, Or.inl (by rw [← hea, heb])⟩
  · exact ⟨h.1, e.2, Or.inr (by rw [← hea, heb])⟩

/-- **The walk encoding of the cube domains** (YM3 II-18-26, proof of (II-18-27), L35027–35041):
every set `X ∋ n₀` of cubes whose least admissible edge network (as in
`isLeast_torusTreeLengthIn_cubeSkeleton`) has `k` edges lies in one finset of at most
`2ᵈ (2d)^{2k} 2^{2ᵈ (k + 1)}` sets, `d = #ι`: the network's vertex set `S` (`#S ≤ k + 1`) is the
vertex set of a walk of length `2k` from one of the `2ᵈ` corners of `n₀`, and `X` is a set of the
at most `2ᵈ (k + 1)` cubes with a corner in `S`. -/
theorem exists_finset_card_le_of_isLeast_network (n₀ : ι → R) (k : ℕ) :
    ∃ 𝒴 : Finset (Finset (ι → R)),
      𝒴.card ≤ 2 ^ Fintype.card ι * (2 * Fintype.card ι) ^ (2 * k) *
        2 ^ (2 ^ Fintype.card ι * (k + 1)) ∧
      ∀ X : Finset (ι → R), n₀ ∈ X →
        IsLeast {k' : ℕ | ∃ (S : Finset (ι → R)) (E : Finset ((ι → R) × ι)),
          ((∀ e ∈ E, e.1 ∈ S ∧ e.1 + Pi.single e.2 1 ∈ S) ∧
            ((SimpleGraph.fromRel fun u w : ι → R =>
              ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce
                (S : Set (ι → R))).Connected ∧
            (∀ e ∈ E, ∃ c ∈ X, (∀ i, e.1 i = c i ∨ e.1 i = c i + 1) ∧ e.1 e.2 = c e.2) ∧
            ∀ c ∈ X, ∃ v ∈ S, ∀ i, v i = c i ∨ v i = c i + 1) ∧ E.card = k'} k →
        X ∈ 𝒴 := by
  classical
  set d := Fintype.card ι
  set G := cubeWallGraph ι R
  let cc : Finset (ι → R) → Finset (ι → R) := fun S ↦
    S.biUnion fun v ↦ Fintype.piFinset fun i ↦ ({v i - 1, v i} : Finset R)
  let 𝒮 : Finset (Finset (ι → R)) :=
    (Fintype.piFinset fun i ↦ ({n₀ i, n₀ i + 1} : Finset R)).biUnion fun v ↦
      ((G.walkSupports v (2 * k)).image Prod.snd).filter fun S ↦ S.card ≤ k + 1
  refine ⟨𝒮.biUnion fun S ↦ (cc S).powerset, ?_, fun X hn₀ hk ↦ ?_⟩
  · have hpi : ∀ t : ι → Finset R, (∀ i, (t i).card ≤ 2) →
        (Fintype.piFinset t).card ≤ 2 ^ d := fun t ht ↦ by
      rw [Fintype.card_piFinset]
      calc ∏ i, (t i).card ≤ ∏ _i : ι, 2 :=
            Finset.prod_le_prod fun i _ ↦ ht i
        _ = 2 ^ d := by rw [Finset.prod_const, Finset.card_univ]
    have hcc : ∀ S ∈ 𝒮, (cc S).card ≤ 2 ^ d * (k + 1) := fun S hS ↦ by
      obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 hS
      have hSk := (Finset.mem_filter.1 hv).2
      calc (cc S).card ≤ ∑ v ∈ S, (Fintype.piFinset fun i ↦
              ({v i - 1, v i} : Finset R)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ S, 2 ^ d := Finset.sum_le_sum fun v _ ↦ hpi _ fun _ ↦ Finset.card_le_two
        _ = S.card * 2 ^ d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ d * (k + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hSk
    have h𝒮 : 𝒮.card ≤ 2 ^ d * (2 * d) ^ (2 * k) := by
      calc 𝒮.card ≤ ∑ v ∈ Fintype.piFinset (fun i ↦ ({n₀ i, n₀ i + 1} : Finset R)),
            (((G.walkSupports v (2 * k)).image Prod.snd).filter
              fun S ↦ S.card ≤ k + 1).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Fintype.piFinset (fun i ↦ ({n₀ i, n₀ i + 1} : Finset R)),
            (2 * d) ^ (2 * k) := Finset.sum_le_sum fun v _ ↦
          (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
            (G.card_walkSupports_le (fun x ↦ degree_addCayley_range_single_le x) _ v))
        _ ≤ 2 ^ d * (2 * d) ^ (2 * k) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hpi _ fun _ ↦ Finset.card_le_two)
    calc (𝒮.biUnion fun S ↦ (cc S).powerset).card
        ≤ ∑ S ∈ 𝒮, ((cc S).powerset).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ 𝒮, 2 ^ (2 ^ d * (k + 1)) := Finset.sum_le_sum fun S hS ↦ by
          rw [Finset.card_powerset]
          exact Nat.pow_le_pow_right (by norm_num) (hcc S hS)
      _ = 𝒮.card * 2 ^ (2 ^ d * (k + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ h𝒮
  · obtain ⟨S, E, ⟨hE, hc, -, hX⟩, hEk⟩ := hk.1
    have hSk : S.card ≤ k + 1 := hEk ▸ card_le_card_add_one_of_network hE hc
    obtain ⟨v₀, hv₀S, hv₀⟩ := hX n₀ hn₀
    have h1 : S.card = 1 → k = 0 := fun hS ↦ by
      have hsub : Subsingleton ↥(S : Set (ι → R)) :=
        Finset.card_le_one_iff_subsingleton_coe.1 hS.le
      have hne : Nonempty ↥(S : Set (ι → R)) := ⟨⟨v₀, hv₀S⟩⟩
      have hc0 : ((SimpleGraph.fromRel fun u w : ι → R =>
          ∃ e ∈ (∅ : Finset ((ι → R) × ι)), e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce
            (S : Set (ι → R))).Connected :=
        Connected.mk Preconnected.of_subsingleton
      have := hk.2 ⟨S, ∅, ⟨fun e he ↦ absurd he (Finset.notMem_empty e), hc0,
        fun e he ↦ absurd he (Finset.notMem_empty e), hX⟩, rfl⟩
      simpa using this
    have hS𝒮 : S ∈ 𝒮 := Finset.mem_biUnion.2 ⟨v₀, Fintype.mem_piFinset.2 fun i ↦ by
        rcases hv₀ i with h | h <;> simp [h],
      Finset.mem_filter.2 ⟨mem_image_walkSupports_of_card_le
        (connected_induce_cubeWallGraph_of_network hc) hv₀S hSk h1, hSk⟩⟩
    refine Finset.mem_biUnion.2 ⟨S, hS𝒮, Finset.mem_powerset.2 fun c hc ↦ ?_⟩
    obtain ⟨v, hvS, hv⟩ := hX c hc
    refine Finset.mem_biUnion.2 ⟨v, hvS, Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    rcases hv i with h | h
    · simp [h]
    · simp [h]

/-- The count of `exists_finset_card_le_of_isLeast_network` as a geometric sequence:
`2ᵈ (2d)^{2k} 2^{2ᵈ (k + 1)} = 2ᵈ 2^{2ᵈ} ((2d)² 2^{2ᵈ})ᵏ`. -/
theorem entropy_count_eq (d k : ℕ) :
    2 ^ d * (2 * d) ^ (2 * k) * 2 ^ (2 ^ d * (k + 1)) =
      2 ^ d * 2 ^ 2 ^ d * ((2 * d) ^ 2 * 2 ^ 2 ^ d) ^ k := by
  rw [mul_add, mul_one, pow_add, pow_mul (2 * d) 2 k, pow_mul 2 (2 ^ d) k, mul_pow]
  ring

end Network

/-! ### Summing over the domains through a cube -/

/-- **The entropy sum from an encoding** (the summation in the proof of (II-18-29), L35042): if the
members of a family `P` of size `k` lie in a finset `𝒴 k` of at most `A qᵏ` elements, every member
has a natural size, and `q e^{-c} ≤ 1/2`, then every finite subfamily has
`∑ e^{-c size} ≤ 2 A`. -/
theorem sum_exp_neg_mul_le_of_encoding {α : Type*} {P : α → Prop} (size : α → ℝ)
    (𝒴 : ℕ → Finset α) {A q c : ℝ} (h𝒴 : ∀ k, ((𝒴 k).card : ℝ) ≤ A * q ^ k)
    (hP : ∀ X, P X → ∃ k : ℕ, size X = k ∧ X ∈ 𝒴 k) (hq : 0 ≤ q)
    (hc : q * Real.exp (-c) ≤ 1 / 2) (F : Finset {X // P X}) :
    ∑ X ∈ F, Real.exp (-c * size X.1) ≤ 2 * A := by
  classical
  choose κ hκ hκ𝒴 using hP
  have hA : 0 ≤ A := by
    have := (Nat.cast_nonneg _).trans (h𝒴 0)
    simpa using this
  have hr₀ : 0 ≤ q * Real.exp (-c) := mul_nonneg hq (Real.exp_pos _).le
  have hlayer : ∀ k : ℕ, ∑ X ∈ F.filter (fun X ↦ κ X.1 X.2 = k), Real.exp (-c * size X.1) ≤
      A * (1 / 2) ^ k := fun k ↦ by
    have hcard : ((F.filter (fun X ↦ κ X.1 X.2 = k)).card : ℝ) ≤ A * q ^ k := by
      refine le_trans ?_ (h𝒴 k)
      have hmaps : ∀ X ∈ F.filter (fun X ↦ κ X.1 X.2 = k), X.1 ∈ 𝒴 k := fun X hX ↦ by
        have hk := (Finset.mem_filter.1 hX).2
        have := hκ𝒴 X.1 X.2
        rw [hk] at this
        exact this
      exact_mod_cast Finset.card_le_card_of_injOn (fun X : {X // P X} ↦ X.1) hmaps
        Subtype.val_injective.injOn
    calc ∑ X ∈ F.filter (fun X ↦ κ X.1 X.2 = k), Real.exp (-c * size X.1)
        = ∑ _X ∈ F.filter (fun X ↦ κ X.1 X.2 = k), Real.exp (-c) ^ k := by
          refine Finset.sum_congr rfl fun X hX ↦ ?_
          rw [hκ X.1 X.2, (Finset.mem_filter.1 hX).2, ← Real.exp_nat_mul]
          ring_nf
      _ = ((F.filter (fun X ↦ κ X.1 X.2 = k)).card : ℝ) * Real.exp (-c) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ A * q ^ k * Real.exp (-c) ^ k := by gcongr
      _ = A * (q * Real.exp (-c)) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ A * (1 / 2) ^ k := by gcongr
  have hsumm : Summable fun k : ℕ ↦ A * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A
  calc ∑ X ∈ F, Real.exp (-c * size X.1)
      = ∑ k ∈ F.image (fun X ↦ κ X.1 X.2),
          ∑ X ∈ F.filter (fun X ↦ κ X.1 X.2 = k), Real.exp (-c * size X.1) :=
        (Finset.sum_fiberwise_of_maps_to (fun X hX ↦ Finset.mem_image_of_mem _ hX) _).symm
    _ ≤ ∑ k ∈ F.image (fun X ↦ κ X.1 X.2), A * (1 / 2) ^ k :=
        Finset.sum_le_sum fun k _ ↦ hlayer k
    _ ≤ ∑' k : ℕ, A * (1 / 2 : ℝ) ^ k := hsumm.sum_le_tsum _ fun k _ ↦ by positivity
    _ = 2 * A := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
        ring

/-- `q e^{-c} ≤ 1/2` as soon as `c ≥ log (2q)`, `q ≥ 0`. -/
theorem mul_exp_neg_le_half {q c : ℝ} (hq : 0 ≤ q) (hc : Real.log (2 * q) ≤ c) :
    q * Real.exp (-c) ≤ 1 / 2 := by
  rcases hq.eq_or_lt with h | h
  · rw [← h, zero_mul]
    norm_num
  · have h2q : 0 < 2 * q := by positivity
    calc q * Real.exp (-c) ≤ q * Real.exp (-Real.log (2 * q)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hc)) hq
      _ = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log h2q]
          field_simp

section Torus

variable {N : ℕ}

/-- The encoding of the torus domains of edge size `k` (`isLeast_torusTreeLengthIn_cubeSkeleton`,
`exists_finset_card_le_of_isLeast_network`). -/
theorem exists_finset_card_le_torusTreeLengthIn_cubeSkeleton (n₀ : ι → ZMod N) (k : ℕ) :
    ∃ 𝒴 : Finset (Finset (ι → ZMod N)),
      𝒴.card ≤ 2 ^ Fintype.card ι * (2 * Fintype.card ι) ^ (2 * k) *
        2 ^ (2 ^ Fintype.card ι * (k + 1)) ∧
      ∀ X : Finset (ι → ZMod N), n₀ ∈ X →
        ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected →
        torusTreeLengthIn cubeSkeleton N X = k → X ∈ 𝒴 := by
  obtain ⟨𝒴, h𝒴, hmem⟩ := exists_finset_card_le_of_isLeast_network n₀ k
  refine ⟨𝒴, h𝒴, fun X hn₀ hX hk ↦ hmem X hn₀ ?_⟩
  obtain ⟨m, hm, hleast⟩ := isLeast_torusTreeLengthIn_cubeSkeleton hX
  rw [hm] at hk
  rwa [← Nat.cast_inj.1 hk]

/-- **The entropy count** (YM3 Proposition II-18-26, (II-18-27), L35000–35004, at `d = #ι`): for
every cube `n₀` of the torus and `k ≥ 0`, the wall-connected sets `X ∋ n₀` of edge size
`d_j(X) = k` are finitely many, at most `2ᵈ (2d)^{2k} 2^{2ᵈ (k + 1)}`. -/
theorem ncard_setOf_torusTreeLengthIn_cubeSkeleton_eq_le (n₀ : ι → ZMod N) (k : ℕ) :
    {X : Finset (ι → ZMod N) | n₀ ∈ X ∧
        ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected ∧
        torusTreeLengthIn cubeSkeleton N X = k}.Finite ∧
      {X : Finset (ι → ZMod N) | n₀ ∈ X ∧
        ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected ∧
        torusTreeLengthIn cubeSkeleton N X = k}.ncard ≤
      2 ^ Fintype.card ι * (2 * Fintype.card ι) ^ (2 * k) *
        2 ^ (2 ^ Fintype.card ι * (k + 1)) := by
  obtain ⟨𝒴, h𝒴, hmem⟩ := exists_finset_card_le_torusTreeLengthIn_cubeSkeleton n₀ k
  have hsub : {X : Finset (ι → ZMod N) | n₀ ∈ X ∧
      ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected ∧
      torusTreeLengthIn cubeSkeleton N X = k} ⊆ (𝒴 : Set (Finset (ι → ZMod N))) :=
    fun X hX ↦ hmem X hX.1 hX.2.1 hX.2.2
  refine ⟨(Finset.finite_toSet 𝒴).subset hsub, ?_⟩
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet 𝒴)).trans
    ((Set.ncard_coe_finset 𝒴).trans_le h𝒴)

/-- **The entropy count as printed** (YM3 (II-18-27), L35000–35004): at `d = 3`,
`#{X ∈ 𝒟_j : □ ⊂ X, d_j(X) = n} ≤ 2048 · 9216ⁿ`. -/
theorem ncard_setOf_torusTreeLengthIn_cubeSkeleton_eq_le_fin_three (n₀ : Fin 3 → ZMod N)
    (k : ℕ) :
    {X : Finset (Fin 3 → ZMod N) | n₀ ∈ X ∧
        ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected ∧
        torusTreeLengthIn cubeSkeleton N X = k}.ncard ≤ 2048 * 9216 ^ k := by
  refine (ncard_setOf_torusTreeLengthIn_cubeSkeleton_eq_le n₀ k).2.trans_eq ?_
  rw [Fintype.card_fin, entropy_count_eq]
  norm_num

/-- **The entropy sum** (YM3 (II-18-29), L35005–35011, at `d = #ι`): the wall-connected sets
`X ∋ n₀` of torus cubes weighted by `e^{-c d_j(X)}` form a summable family with sum at most
`C_E = 2^{d + 2ᵈ + 1}` for `c ≥ c_E = log (2 (2d)² 2^{2ᵈ})`. -/
theorem summable_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_entropy (n₀ : ι → ZMod N) {c : ℝ}
    (hc : Real.log (2 * ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι)) ≤ c) :
    Summable fun X : {X : Finset (ι → ZMod N) // n₀ ∈ X ∧
        ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected} ↦
      Real.exp (-c * (torusTreeLengthIn cubeSkeleton N X.1).toReal) := by
  choose 𝒴 h𝒴 hmem using exists_finset_card_le_torusTreeLengthIn_cubeSkeleton (N := N) n₀
  refine summable_of_sum_le (c := 2 * (2 ^ Fintype.card ι * 2 ^ 2 ^ Fintype.card ι))
    (fun _ ↦ (Real.exp_pos _).le) fun F ↦ sum_exp_neg_mul_le_of_encoding
      (fun X ↦ (torusTreeLengthIn cubeSkeleton N X).toReal) 𝒴 (fun k ↦ ?_)
      (fun X hX ↦ ?_) (by positivity) (mul_exp_neg_le_half (by positivity) hc) F
  · have := h𝒴 k
    rw [entropy_count_eq] at this
    exact_mod_cast this
  · obtain ⟨m, hm, -⟩ := isLeast_torusTreeLengthIn_cubeSkeleton hX.2
    exact ⟨m, by rw [hm, ENNReal.toReal_natCast], hmem m X hX.1 hX.2 hm⟩

/-- **The entropy sum** (YM3 (II-18-29), L35005–35011, at `d = #ι`), its bound
`∑_{X ∋ n₀} e^{-c d_j(X)} ≤ C_E = 2^{d + 2ᵈ + 1}` for `c ≥ log (2 (2d)² 2^{2ᵈ})`. -/
theorem tsum_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le_entropy (n₀ : ι → ZMod N) {c : ℝ}
    (hc : Real.log (2 * ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι)) ≤ c) :
    ∑' X : {X : Finset (ι → ZMod N) // n₀ ∈ X ∧
        ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected},
      Real.exp (-c * (torusTreeLengthIn cubeSkeleton N X.1).toReal) ≤
      2 * (2 ^ Fintype.card ι * 2 ^ 2 ^ Fintype.card ι) := by
  choose 𝒴 h𝒴 hmem using exists_finset_card_le_torusTreeLengthIn_cubeSkeleton (N := N) n₀
  refine Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) fun F ↦
    sum_exp_neg_mul_le_of_encoding (fun X ↦ (torusTreeLengthIn cubeSkeleton N X).toReal) 𝒴
      (fun k ↦ ?_) (fun X hX ↦ ?_) (by positivity)
      (mul_exp_neg_le_half (by positivity) hc) F
  · have := h𝒴 k
    rw [entropy_count_eq] at this
    exact_mod_cast this
  · obtain ⟨m, hm, -⟩ := isLeast_torusTreeLengthIn_cubeSkeleton hX.2
    exact ⟨m, by rw [hm, ENNReal.toReal_natCast], hmem m X hX.1 hX.2 hm⟩

/-- **The entropy sum as printed** (YM3 (II-18-29), L35005–35011): at `d = 3`, with
`c_E = log 18432` and `C_E = 4096`, `∑_{X ∋ □} e^{-c d_j(X)} ≤ C_E` for `c ≥ c_E`. -/
theorem tsum_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le_fin_three (n₀ : Fin 3 → ZMod N)
    {c : ℝ} (hc : Real.log 18432 ≤ c) :
    ∑' X : {X : Finset (Fin 3 → ZMod N) // n₀ ∈ X ∧
        ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected},
      Real.exp (-c * (torusTreeLengthIn cubeSkeleton N X.1).toReal) ≤ 4096 := by
  refine (tsum_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le_entropy n₀ ?_).trans_eq ?_
  · rw [Fintype.card_fin]
    norm_num
    exact hc
  · rw [Fintype.card_fin]
    norm_num

end Torus

section Lattice

omit [DecidableEq ι] in
/-- **The torus at `N = 0` is the lattice**: `ZMod 0 = ℤ`, the reduction is the identity, and the
tree length of a set of torus cubes at `N = 0` in a region `R` is that of the set itself. -/
theorem torusTreeLengthIn_zero (R : (ι → ℤ) → Set (EuclideanSpace ℝ ι)) (X : Finset (ι → ℤ)) :
    torusTreeLengthIn R 0 (@id (Finset (ι → ZMod 0)) X) =
      treeLength (⋃ n ∈ X, R n) (unitCube '' (X : Set (ι → ℤ))) := by
  have hc : ∀ Z : Finset (ι → ℤ),
      Z.image (fun n i ↦ (n i : ZMod 0)) = @id (Finset (ι → ZMod 0)) Z :=
    fun Z ↦ Finset.image_id' (s := Z)
  unfold torusTreeLengthIn
  refine le_antisymm (iInf₂_le_of_le X (hc X) le_rfl) (le_iInf₂ fun Z hZ ↦ ?_)
  have hZX : Z = X := (hc Z).symm.trans hZ
  subst hZX
  exact le_rfl

/-- **The edge size of a wall-connected set of cubes of `ℤ^ι`** (YM3 L34980–34985, on the infinite
lattice): `treeLength (⋃ n ∈ X, cubeSkeleton n) (unitCube '' X)` is a natural number, the least
number of edges of an admissible edge network (`isLeast_torusTreeLengthIn_cubeSkeleton` at
`N = 0`). -/
theorem exists_isLeast_treeLength_cubeSkeleton {X : Finset (ι → ℤ)}
    (hX : ((cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected) :
    ∃ n : ℕ, treeLength (⋃ c ∈ X, cubeSkeleton c) (unitCube '' (X : Set (ι → ℤ))) = n ∧
      IsLeast {k : ℕ | ∃ (S : Finset (ι → ℤ)) (E : Finset ((ι → ℤ) × ι)),
        ((∀ e ∈ E, e.1 ∈ S ∧ e.1 + Pi.single e.2 1 ∈ S) ∧
          ((SimpleGraph.fromRel fun u w : ι → ℤ =>
            ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce
              (S : Set (ι → ℤ))).Connected ∧
          (∀ e ∈ E, ∃ c ∈ X, (∀ i, e.1 i = c i ∨ e.1 i = c i + 1) ∧ e.1 e.2 = c e.2) ∧
          ∀ c ∈ X, ∃ v ∈ S, ∀ i, v i = c i ∨ v i = c i + 1) ∧ E.card = k} n := by
  have h := isLeast_torusTreeLengthIn_cubeSkeleton (N := 0)
    (X := @id (Finset (ι → ZMod 0)) X) hX
  rw [torusTreeLengthIn_zero] at h
  exact h

/-- The encoding of the lattice domains of edge size `k`. -/
theorem exists_finset_card_le_treeLength_cubeSkeleton (n₀ : ι → ℤ) (k : ℕ) :
    ∃ 𝒴 : Finset (Finset (ι → ℤ)),
      (𝒴.card : ℝ) ≤ 2 ^ Fintype.card ι * 2 ^ 2 ^ Fintype.card ι *
        ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι) ^ k ∧
      ∀ X : Finset (ι → ℤ), n₀ ∈ X →
        ((cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
        treeLength (⋃ c ∈ X, cubeSkeleton c) (unitCube '' (X : Set (ι → ℤ))) = k → X ∈ 𝒴 := by
  obtain ⟨𝒴, h𝒴, hmem⟩ := exists_finset_card_le_of_isLeast_network n₀ k
  refine ⟨𝒴, ?_, fun X hn₀ hX hk ↦ hmem X hn₀ ?_⟩
  · rw [entropy_count_eq] at h𝒴
    exact_mod_cast h𝒴
  · obtain ⟨m, hm, hleast⟩ := exists_isLeast_treeLength_cubeSkeleton hX
    rw [hm] at hk
    rwa [← Nat.cast_inj.1 hk]

/-- **The entropy sum on `ℤ^ι`** (YM3 (II-18-29) for the domains of the infinite lattice, used in
the proof of II-56-86, L42998–43007): the wall-connected sets `X ∋ n₀` of cubes of `ℤ^ι` weighted
by `e^{-c d_j(X)}` are summable for `c ≥ log (2 (2d)² 2^{2ᵈ})`. -/
theorem summable_exp_neg_mul_treeLength_cubeSkeleton (n₀ : ι → ℤ) {c : ℝ}
    (hc : Real.log (2 * ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι)) ≤ c) :
    Summable fun X : {X : Finset (ι → ℤ) // n₀ ∈ X ∧
        ((cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected} ↦
      Real.exp (-c * (treeLength (⋃ n ∈ X.1, cubeSkeleton n)
        (unitCube '' (X.1 : Set (ι → ℤ)))).toReal) := by
  choose 𝒴 h𝒴 hmem using exists_finset_card_le_treeLength_cubeSkeleton (ι := ι) n₀
  refine summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) fun F ↦
    sum_exp_neg_mul_le_of_encoding (fun X : Finset (ι → ℤ) ↦ (treeLength
      (⋃ n ∈ X, cubeSkeleton n) (unitCube '' (X : Set (ι → ℤ)))).toReal) 𝒴 h𝒴
      (fun X hX ↦ ?_) (by positivity)
      (mul_exp_neg_le_half (by positivity) hc) F
  obtain ⟨m, hm, -⟩ := exists_isLeast_treeLength_cubeSkeleton hX.2
  exact ⟨m, by rw [hm, ENNReal.toReal_natCast], hmem m X hX.1 hX.2 hm⟩

/-- **The entropy sum on `ℤ^ι`**, its bound: `∑_{X ∋ n₀} e^{-c d_j(X)} ≤ 2^{d + 2ᵈ + 1}` for
`c ≥ log (2 (2d)² 2^{2ᵈ})` (`C_E = 4096`, `c_E = log 18432` at `d = 3`). -/
theorem tsum_exp_neg_mul_treeLength_cubeSkeleton_le (n₀ : ι → ℤ) {c : ℝ}
    (hc : Real.log (2 * ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι)) ≤ c) :
    ∑' X : {X : Finset (ι → ℤ) // n₀ ∈ X ∧
        ((cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected},
      Real.exp (-c * (treeLength (⋃ n ∈ X.1, cubeSkeleton n)
        (unitCube '' (X.1 : Set (ι → ℤ)))).toReal) ≤
      2 * (2 ^ Fintype.card ι * 2 ^ 2 ^ Fintype.card ι) := by
  choose 𝒴 h𝒴 hmem using exists_finset_card_le_treeLength_cubeSkeleton (ι := ι) n₀
  refine Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) fun F ↦
    sum_exp_neg_mul_le_of_encoding (fun X : Finset (ι → ℤ) ↦ (treeLength
      (⋃ n ∈ X, cubeSkeleton n) (unitCube '' (X : Set (ι → ℤ)))).toReal) 𝒴 h𝒴
      (fun X hX ↦ ?_) (by positivity)
      (mul_exp_neg_le_half (by positivity) hc) F
  obtain ⟨m, hm, -⟩ := exists_isLeast_treeLength_cubeSkeleton hX.2
  exact ⟨m, by rw [hm, ENNReal.toReal_natCast], hmem m X hX.1 hX.2 hm⟩

end Lattice

end EuclideanSpace
