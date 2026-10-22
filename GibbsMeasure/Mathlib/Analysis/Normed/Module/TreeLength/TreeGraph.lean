/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.TreeLength
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Tree graphs: Bałaban's linear size is the tree length

Bałaban's linear size of a domain (CMP 109, p. 257) is the length of a shortest *tree graph* in
the domain meeting all of its cubes, the graphs living in continuous space. A graph drawn in a real
normed space `E` with straight edges is a finite simple graph `G` on a finite set `V` of points;
its points are its vertices and the segments of its edges (`SimpleGraph.drawing`), and its length
is the sum of the lengths of its edges (`SimpleGraph.drawnLength`). Bałaban's length relative to
`S` and `𝒬` is the infimum over the trees drawn in `S` that meet every `Q ∈ 𝒬`
(`treeGraphLength`).

* `treeLength_le_treeGraphLength`: a drawn tree is a connected network, so
  `treeLength ≤ treeGraphLength`;
* `treeGraphLength_le_treeLength`: conversely, for finitely many sets `𝒬`, every connected network
  contains a drawn tree of no greater length meeting the same sets: subdivide the segments at
  their endpoints, at one point of each pairwise intersection and at one point of each `Q`; the
  graph of consecutive points along the segments is connected and no longer than the network
  (its edges along one segment have disjoint parameter intervals), and a spanning tree of it
  meets every `Q`;
* `treeGraphLength_eq_treeLength`: **the two infima are equal**. In particular Bałaban's `d_j` is
  `treeLength` on the cubes of the domain.

## References

* T. Bałaban, Commun. Math. Phys. 109 (1987), p. 257.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SimpleGraph

/-- **The drawing of a graph with straight edges**: its vertices and the segments of its edges. -/
def drawing {V : Finset E} (G : SimpleGraph V) : Set E :=
  (V : Set E) ∪ ⋃ (u : V) (v : V) (_ : G.Adj u v), segment ℝ (u : E) v

open Classical in
/-- **The length of a graph drawn with straight edges**: the sum of the lengths of its edges. -/
def drawnLength {V : Finset E} (G : SimpleGraph V) : ℝ≥0∞ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun (u v : V) ↦ EDist.edist (u : E) v,
      fun _ _ ↦ PseudoEMetricSpace.edist_comm _ _⟩ e

theorem subset_drawing {V : Finset E} (G : SimpleGraph V) : (V : Set E) ⊆ G.drawing :=
  subset_union_left

theorem segment_subset_drawing {V : Finset E} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    segment ℝ (u : E) v ⊆ G.drawing :=
  fun _ hx ↦ .inr (mem_iUnion₂.2 ⟨u, v, mem_iUnion.2 ⟨h, hx⟩⟩)

theorem drawing_mono {V : Finset E} {G H : SimpleGraph V} (h : H ≤ G) :
    H.drawing ⊆ G.drawing := by
  rintro x (hx | hx)
  · exact .inl hx
  · obtain ⟨u, v, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨huv, hx⟩ := mem_iUnion.1 hx
    exact segment_subset_drawing G (h huv) hx

omit [NormedSpace ℝ E] in
theorem drawnLength_mono {V : Finset E} {G H : SimpleGraph V} (h : H ≤ G) :
    H.drawnLength ≤ G.drawnLength := by
  classical
  unfold drawnLength
  exact Finset.sum_le_sum_of_subset (edgeFinset_mono h)

/-- **The drawing of a connected graph is connected**: the stars of the vertices are connected and
adjacent stars meet. -/
theorem isConnected_drawing {V : Finset E} {G : SimpleGraph V} (hG : G.Connected) :
    IsConnected G.drawing := by
  classical
  have : Nonempty V := hG.nonempty
  set piece : V → V → Set E := fun v w ↦ if G.Adj v w then segment ℝ (v : E) w else {(v : E)}
  have hpiece : ∀ v w, IsPreconnected (piece v w) ∧ (v : E) ∈ piece v w := fun v w ↦ by
    simp only [piece]
    split_ifs
    · exact ⟨(convex_segment _ _).isPreconnected, left_mem_segment ℝ _ _⟩
    · exact ⟨isPreconnected_singleton, mem_singleton _⟩
  set star : V → Set E := fun v ↦ ⋃ w, piece v w
  have hstar : ∀ v, IsPreconnected (star v) := fun v ↦
    isPreconnected_iUnion ⟨v, mem_iInter.2 fun w ↦ (hpiece v w).2⟩ fun w ↦ (hpiece v w).1
  have hdraw : G.drawing = ⋃ v, star v := by
    ext x
    simp only [drawing, star, piece, mem_union, Finset.mem_coe, mem_iUnion]
    constructor
    · rintro (hx | ⟨u, v, huv, hx⟩)
      · exact ⟨⟨x, hx⟩, ⟨x, hx⟩, by simp⟩
      · exact ⟨u, v, by rw [ite_eq_left huv]; exact hx⟩
    · rintro ⟨v, w, hx⟩
      split_ifs at hx with h
      · exact .inr ⟨v, w, h, hx⟩
      · rw [mem_singleton_iff] at hx
        exact .inl (hx ▸ v.2)
  have hreach : ∀ u v, Relation.ReflTransGen (fun i j ↦ (star i ∩ star j).Nonempty) u v :=
    fun u v ↦ Relation.ReflTransGen.mono (fun i j hij ↦
      ⟨i, mem_iUnion.2 ⟨i, (hpiece i i).2⟩, mem_iUnion.2 ⟨i, by
        simp only [piece, ite_eq_left hij.symm]
        exact right_mem_segment ℝ (j : E) (i : E)⟩⟩) u v
      ((reachable_iff_reflTransGen u v).1 (hG u v))
  rw [hdraw]
  exact ⟨nonempty_iUnion.2 ⟨Classical.arbitrary V, _, mem_iUnion.2 ⟨Classical.arbitrary V,
    (hpiece _ _).2⟩⟩, IsPreconnected.iUnion_of_reflTransGen hstar hreach⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem adj_out_of_mem_edgeFinset {V : Finset E} {G : SimpleGraph V} [Fintype G.edgeSet]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : G.Adj e.out.1 e.out.2 := by
  have h : s(e.out.1, e.out.2) = e := Quot.out_eq e
  rw [← G.mem_edgeSet, h, ← mem_edgeFinset]
  exact he

/-- **The drawing of a graph as a network**: the segments of its edges and its vertices. -/
theorem exists_network_of_drawing {V : Finset E} (G : SimpleGraph V) :
    ∃ T : Finset (E × E), (⋃ e ∈ T, segment ℝ e.1 e.2) = G.drawing ∧
      ∑ e ∈ T, EDist.edist e.1 e.2 ≤ G.drawnLength := by
  classical
  set edges : Finset (E × E) := G.edgeFinset.image fun e ↦ ((e.out.1 : E), (e.out.2 : E))
  set diag : Finset (E × E) := V.image fun v ↦ (v, v)
  refine ⟨edges ∪ diag, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, Finset.mem_union, edges, diag, Finset.mem_image, drawing, mem_union,
      Finset.mem_coe, exists_prop]
    constructor
    · intro h
      obtain ⟨y, hy, hx⟩ := h
      rcases hy with hy | hy
      · obtain ⟨e, he, hye⟩ := hy
        rw [← hye] at hx
        exact .inr ⟨e.out.1, e.out.2, adj_out_of_mem_edgeFinset he, hx⟩
      · obtain ⟨v, hv, hyv⟩ := hy
        rw [← hyv, segment_same, mem_singleton_iff] at hx
        exact .inl (hx ▸ hv)
    · rintro (hx | ⟨u, v, huv, hx⟩)
      · exact ⟨(x, x), .inr ⟨x, hx, rfl⟩, by simp⟩
      · have he : s(u, v) ∈ G.edgeFinset := by rwa [mem_edgeFinset]
        have hout : s((s(u, v)).out.1, (s(u, v)).out.2) = s(u, v) := Quot.out_eq _
        rcases Sym2.eq_iff.1 hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨_, .inl ⟨_, he, rfl⟩, by simp only; rw [h1, h2]; exact hx⟩
        · exact ⟨_, .inl ⟨_, he, rfl⟩, by simp only; rw [h1, h2, segment_symm]; exact hx⟩
  · refine (le_self_add.trans_eq (Finset.sum_union_inter (s₁ := edges) (s₂ := diag)
      (f := fun e : E × E ↦ EDist.edist e.1 e.2))).trans ?_
    have hdiag : ∑ e ∈ diag, EDist.edist e.1 e.2 = 0 := Finset.sum_eq_zero fun e he ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 he
      exact PseudoEMetricSpace.edist_self _
    rw [hdiag, add_zero]
    refine (Finset.sum_image_le_of_nonneg (fun _ _ ↦ bot_le)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    conv_rhs => rw [← Quot.out_eq e]
    rfl

end SimpleGraph

/-! ### The subdivision graph of a network -/

/-- An inner point of an inner segment is an inner point of the segment. -/
theorem openSegment_subset_openSegment_of_mem {x y w : E} (hw : w ∈ openSegment ℝ x y) :
    openSegment ℝ x w ⊆ openSegment ℝ x y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  rintro z ⟨c, d, hc, hd, hcd, rfl⟩
  refine ⟨c + d * a, d * b, by positivity, by positivity, ?_, ?_⟩
  · linear_combination d * hab + hcd
  · rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]

/-- **The subdivision graph** of a network `T` on a finite set `V` of points: two points are
adjacent if they are distinct, lie on one segment of `T` and no point of `V` lies strictly between
them. -/
def subdivisionGraph (T : Finset (E × E)) (V : Finset E) : SimpleGraph V where
  Adj u v := (u : E) ≠ v ∧ (∃ e ∈ T, (u : E) ∈ segment ℝ e.1 e.2 ∧ (v : E) ∈ segment ℝ e.1 e.2) ∧
    ∀ w ∈ V, w ∉ openSegment ℝ (u : E) v
  symm := ⟨fun _ _ ⟨h, ⟨e, he, hu, hv⟩, hw⟩ ↦
    ⟨h.symm, ⟨e, he, hv, hu⟩, fun w hwV ↦ by rw [openSegment_symm]; exact hw w hwV⟩⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

variable {T : Finset (E × E)} {V : Finset E}

/-- The drawing of the subdivision graph lies in the network. -/
theorem drawing_subdivisionGraph_subset (hV : ∀ x ∈ V, x ∈ ⋃ e ∈ T, segment ℝ e.1 e.2) :
    (subdivisionGraph T V).drawing ⊆ ⋃ e ∈ T, segment ℝ e.1 e.2 := by
  rintro x (hx | hx)
  · exact hV x hx
  · obtain ⟨u, v, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨⟨-, ⟨e, he, hu, hv⟩, -⟩, hx⟩ := mem_iUnion.1 hx
    exact mem_iUnion₂.2 ⟨e, he, (convex_segment _ _).segment_subset hu hv hx⟩

open Classical in
/-- **Along a segment, the points of `V` are joined in the subdivision graph**: by induction on
the number of points of `V` strictly between two of them. -/
theorem subdivisionGraph_reachable_of_mem_segment {e : E × E} (he : e ∈ T) :
    ∀ (n : ℕ) (x y : V), (x : E) ∈ segment ℝ e.1 e.2 → (y : E) ∈ segment ℝ e.1 e.2 →
      (V.filter fun w ↦ w ∈ openSegment ℝ (x : E) y).card ≤ n →
        (subdivisionGraph T V).Reachable x y := by
  classical
  intro n
  induction n with
  | zero =>
    intro x y hx hy hn
    by_cases hxy : x = y
    · exact hxy ▸ .refl _
    refine SimpleGraph.Adj.reachable
      ⟨fun h ↦ hxy (Subtype.ext h), ⟨e, he, hx, hy⟩, fun w hw hwo ↦ ?_⟩
    have : w ∈ V.filter fun w ↦ w ∈ openSegment ℝ (x : E) y := Finset.mem_filter.2 ⟨hw, hwo⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this
    exact absurd this (Finset.notMem_empty _)
  | succ n ih =>
    intro x y hx hy hn
    by_cases hxy : x = y
    · exact hxy ▸ .refl _
    by_cases hfree : ∀ w ∈ V, w ∉ openSegment ℝ (x : E) y
    · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hxy (Subtype.ext h), ⟨e, he, hx, hy⟩, hfree⟩
    push Not at hfree
    obtain ⟨w, hwV, hwo⟩ := hfree
    have hxy' : (x : E) ≠ y := fun h ↦ hxy (Subtype.ext h)
    have hwseg : w ∈ segment ℝ e.1 e.2 :=
      (convex_segment _ _).segment_subset hx hy (openSegment_subset_segment _ _ _ hwo)
    have hwx : w ≠ (x : E) := fun h ↦ hxy' (left_mem_openSegment_iff.1 (h ▸ hwo))
    have hwy : w ≠ (y : E) := fun h ↦ hxy' (right_mem_openSegment_iff.1 (h ▸ hwo))
    -- fewer points strictly between `x` and `w`, and between `w` and `y`
    have hlt₁ : (V.filter fun z ↦ z ∈ openSegment ℝ (x : E) w).card <
        (V.filter fun z ↦ z ∈ openSegment ℝ (x : E) y).card := by
      refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨hzV, hz⟩ := Finset.mem_filter.1 hz
        exact Finset.mem_filter.2 ⟨hzV, openSegment_subset_openSegment_of_mem hwo hz⟩
      · have := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hwV, hwo⟩))).2
        exact hwx.symm (right_mem_openSegment_iff.1 this)
    have hlt₂ : (V.filter fun z ↦ z ∈ openSegment ℝ w (y : E)).card <
        (V.filter fun z ↦ z ∈ openSegment ℝ (x : E) y).card := by
      refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨hzV, hz⟩ := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨hzV, ?_⟩
        rw [openSegment_symm] at hz ⊢
        exact openSegment_subset_openSegment_of_mem (by rwa [openSegment_symm]) hz
      · have := (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hwV, hwo⟩))).2
        exact hwy (left_mem_openSegment_iff.1 this)
    have hw' : ((⟨w, hwV⟩ : V) : E) = w := rfl
    exact (ih x ⟨w, hwV⟩ hx hwseg (by rw [hw']; omega)).trans
      (ih ⟨w, hwV⟩ y hwseg hy (by rw [hw']; omega))

/-- A segment is closed. -/
theorem isClosed_segment' (x y : E) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

/-- **The segments of a connected network form a connected family**: any two are joined by a chain
of segments in which consecutive ones meet. -/
theorem reflTransGen_of_isConnected (hU : IsConnected (⋃ e ∈ T, segment ℝ e.1 e.2)) (e f : T) :
    Relation.ReflTransGen (fun e f : T ↦
      (segment ℝ e.1.1 e.1.2 ∩ segment ℝ f.1.1 f.1.2).Nonempty) e f := by
  classical
  set R := fun e f : T ↦ (segment ℝ e.1.1 e.1.2 ∩ segment ℝ f.1.1 f.1.2).Nonempty
  by_contra hf
  set C : Set T := {g | Relation.ReflTransGen R e g}
  set t : Set E := ⋃ g ∈ C, segment ℝ g.1.1 g.1.2
  set t' : Set E := ⋃ g ∈ Cᶜ, segment ℝ g.1.1 g.1.2
  have ht : IsClosed t := (Set.toFinite C).isClosed_biUnion fun g _ ↦ isClosed_segment' _ _
  have ht' : IsClosed t' := (Set.toFinite Cᶜ).isClosed_biUnion fun g _ ↦ isClosed_segment' _ _
  have hcover : (⋃ e ∈ T, segment ℝ e.1 e.2) ⊆ t ∪ t' := by
    intro x hx
    obtain ⟨g, hg, hx⟩ := mem_iUnion₂.1 hx
    by_cases hgC : (⟨g, hg⟩ : T) ∈ C
    · exact .inl (mem_iUnion₂.2 ⟨⟨g, hg⟩, hgC, hx⟩)
    · exact .inr (mem_iUnion₂.2 ⟨⟨g, hg⟩, hgC, hx⟩)
  obtain ⟨x, -, hxt, hxt'⟩ := (isPreconnected_closed_iff.1 hU.isPreconnected) t t' ht ht'
    hcover ⟨e.1.1, mem_iUnion₂.2 ⟨e.1, e.2, left_mem_segment ℝ _ _⟩,
      mem_iUnion₂.2 ⟨e, Relation.ReflTransGen.refl, left_mem_segment ℝ _ _⟩⟩
    ⟨f.1.1, mem_iUnion₂.2 ⟨f.1, f.2, left_mem_segment ℝ _ _⟩,
      mem_iUnion₂.2 ⟨f, hf, left_mem_segment ℝ _ _⟩⟩
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 hxt
  obtain ⟨g', hg', hxg'⟩ := mem_iUnion₂.1 hxt'
  exact hg' (Relation.ReflTransGen.tail hg ⟨x, hxg, hxg'⟩)

/-- **The subdivision graph of a connected network is connected** when `V` contains a point of
each segment, a common point of any two meeting segments, and only points of the network. -/
theorem subdivisionGraph_connected (hU : IsConnected (⋃ e ∈ T, segment ℝ e.1 e.2))
    (hVe : ∀ e ∈ T, e.1 ∈ V)
    (hVi : ∀ e ∈ T, ∀ f ∈ T, (segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2).Nonempty →
      ∃ z ∈ V, z ∈ segment ℝ e.1 e.2 ∧ z ∈ segment ℝ f.1 f.2)
    (hVU : ∀ x ∈ V, x ∈ ⋃ e ∈ T, segment ℝ e.1 e.2) : (subdivisionGraph T V).Connected := by
  classical
  have hreach : ∀ e ∈ T, ∀ x y : V, (x : E) ∈ segment ℝ e.1 e.2 → (y : E) ∈ segment ℝ e.1 e.2 →
      (subdivisionGraph T V).Reachable x y := fun e he x y hx hy ↦
    subdivisionGraph_reachable_of_mem_segment he _ x y hx hy le_rfl
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  obtain ⟨e₀, he₀, -⟩ := mem_iUnion₂.1 hx₀
  have : Nonempty V := ⟨⟨e₀.1, hVe e₀ he₀⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 (hVU x x.2)
  obtain ⟨f, hf, hy⟩ := mem_iUnion₂.1 (hVU y y.2)
  have hchain := reflTransGen_of_isConnected hU ⟨e, he⟩ ⟨f, hf⟩
  suffices H : ∀ g : T, Relation.ReflTransGen (fun e f : T ↦
      (segment ℝ e.1.1 e.1.2 ∩ segment ℝ f.1.1 f.1.2).Nonempty) ⟨e, he⟩ g →
      ∀ z : V, (z : E) ∈ segment ℝ g.1.1 g.1.2 → (subdivisionGraph T V).Reachable x z from
    H ⟨f, hf⟩ hchain y hy
  intro g hg
  induction hg with
  | refl => exact fun z hz ↦ hreach e he x z hx hz
  | tail _ hgh ih =>
    intro z hz
    obtain ⟨w, hwV, hw₁, hw₂⟩ := hVi _ (Subtype.prop _) _ (Subtype.prop _) hgh
    exact (ih ⟨w, hwV⟩ hw₁).trans (hreach _ (Subtype.prop _) ⟨w, hwV⟩ z hw₂ hz)

/-- Two open intervals of the line, neither containing an endpoint of the other, are disjoint or
have the same endpoints. -/
theorem disjoint_Ioo_or_eq {s₁ t₁ s₂ t₂ : ℝ} (h₁ : s₁ ≠ t₁) (h₂ : s₂ ≠ t₂)
    (hs₂ : s₂ ∉ Ioo (min s₁ t₁) (max s₁ t₁)) (ht₂ : t₂ ∉ Ioo (min s₁ t₁) (max s₁ t₁))
    (hs₁ : s₁ ∉ Ioo (min s₂ t₂) (max s₂ t₂)) (ht₁ : t₁ ∉ Ioo (min s₂ t₂) (max s₂ t₂)) :
    Disjoint (Ioo (min s₁ t₁) (max s₁ t₁)) (Ioo (min s₂ t₂) (max s₂ t₂)) ∨
      (s₁ = s₂ ∧ t₁ = t₂) ∨ (s₁ = t₂ ∧ t₁ = s₂) := by
  by_cases hd : Disjoint (Ioo (min s₁ t₁) (max s₁ t₁)) (Ioo (min s₂ t₂) (max s₂ t₂))
  · exact .inl hd
  right
  obtain ⟨x, ⟨hx₁, hx₂⟩, hx₃, hx₄⟩ := Set.not_disjoint_iff.1 hd
  simp only [mem_Ioo, not_and_or, not_lt] at hs₂ ht₂ hs₁ ht₁
  rcases lt_or_gt_of_ne h₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne h₂ with h₂ | h₂
  · rw [min_eq_left h₁.le, max_eq_right h₁.le] at *
    rw [min_eq_left h₂.le, max_eq_right h₂.le] at *
    left; constructor
    · rcases hs₂ with h | h <;> rcases hs₁ with h' | h' <;> linarith
    · rcases ht₂ with h | h <;> rcases ht₁ with h' | h' <;> linarith
  · rw [min_eq_left h₁.le, max_eq_right h₁.le] at *
    rw [min_eq_right h₂.le, max_eq_left h₂.le] at *
    right; constructor
    · rcases ht₂ with h | h <;> rcases hs₁ with h' | h' <;> linarith
    · rcases hs₂ with h | h <;> rcases ht₁ with h' | h' <;> linarith
  · rw [min_eq_right h₁.le, max_eq_left h₁.le] at *
    rw [min_eq_left h₂.le, max_eq_right h₂.le] at *
    right; constructor
    · rcases ht₂ with h | h <;> rcases hs₁ with h' | h' <;> linarith
    · rcases hs₂ with h | h <;> rcases ht₁ with h' | h' <;> linarith
  · rw [min_eq_right h₁.le, max_eq_left h₁.le] at *
    rw [min_eq_right h₂.le, max_eq_left h₂.le] at *
    left; constructor
    · rcases hs₂ with h | h <;> rcases hs₁ with h' | h' <;> linarith
    · rcases ht₂ with h | h <;> rcases ht₁ with h' | h' <;> linarith

/-- The length of an edge of a drawn graph. -/
def edgeLength {V : Finset E} : Sym2 V → ℝ≥0∞ :=
  Sym2.lift ⟨fun (u v : V) ↦ EDist.edist (u : E) v, fun _ _ ↦ PseudoEMetricSpace.edist_comm _ _⟩

omit [NormedSpace ℝ E] in
theorem drawnLength_eq_sum_edgeLength {V : Finset E} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.drawnLength = ∑ e ∈ G.edgeFinset, edgeLength e := by
  classical
  unfold SimpleGraph.drawnLength edgeLength
  congr 1
  exact Finset.ext fun e ↦ by simp

open Classical in
/-- **The edges of the subdivision graph along one segment are no longer than the segment**: their
parameter intervals are disjoint subintervals of `[0, 1]`. -/
theorem sum_edgeLength_le_of_subset_segment {p q : E} {F : Finset (Sym2 V)}
    (hF : ∀ ε ∈ F, ε ∈ (subdivisionGraph T V).edgeFinset ∧ ∀ x ∈ ε, (x : E) ∈ segment ℝ p q) :
    ∑ ε ∈ F, edgeLength ε ≤ EDist.edist p q := by
  have hadj : ∀ ε ∈ F, ∀ u v : V, ε = s(u, v) → (subdivisionGraph T V).Adj u v := by
    intro ε hε u v rfl
    exact (SimpleGraph.mem_edgeSet _).1 (SimpleGraph.mem_edgeFinset.1 (hF _ hε).1)
  by_cases hpq : p = q
  · subst hpq
    refine (Finset.sum_eq_zero fun ε hε ↦ ?_).le.trans bot_le
    induction ε using Sym2.ind with
    | _ u v =>
      exfalso
      have hu := (hF _ hε).2 u (Sym2.mem_mk_left _ _)
      have hv := (hF _ hε).2 v (Sym2.mem_mk_right _ _)
      rw [segment_same, mem_singleton_iff] at hu hv
      exact (hadj _ hε u v rfl).1 (hu.trans hv.symm)
  set f : ℝ → E := ⇑(AffineMap.lineMap p q : ℝ →ᵃ[ℝ] E) with hfdef
  have hf : Function.Injective f := AffineMap.lineMap_injective ℝ hpq
  set param : E → ℝ := Function.invFun f
  have hparam : ∀ x ∈ segment ℝ p q, f (param x) = x ∧ param x ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have : param (f t) = t := Function.leftInverse_invFun hf t
    rw [this]
    exact ⟨rfl, ht⟩
  set J : Sym2 V → Set ℝ := Sym2.lift ⟨fun (u v : V) ↦ Ioo (min (param u) (param v))
    (max (param u) (param v)), fun _ _ ↦ by dsimp only; rw [min_comm, max_comm]⟩ with hJ
  have hseg : ∀ ε ∈ F, ∀ u v : V, ε = s(u, v) → (u : E) ∈ segment ℝ p q ∧
      (v : E) ∈ segment ℝ p q := fun ε hε u v he ↦
    ⟨(hF ε hε).2 u (he ▸ Sym2.mem_mk_left _ _), (hF ε hε).2 v (he ▸ Sym2.mem_mk_right _ _)⟩
  -- the length of an edge is the length of its parameter interval times the length of `[p, q]`
  have hlen : ∀ ε ∈ F, edgeLength ε = volume (J ε) * EDist.edist p q := by
    intro ε hε
    induction ε using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv⟩ := hseg _ hε u v rfl
      have e1 : EDist.edist (u : E) v =
          ENNReal.ofReal |param u - param v| * EDist.edist p q := by
        conv_lhs => rw [← (hparam _ hu).1, ← (hparam _ hv).1]
        rw [edist_dist, edist_dist, hfdef, dist_lineMap_lineMap, ENNReal.ofReal_mul dist_nonneg,
          Real.dist_eq]
      simp only [edgeLength, hJ, Sym2.lift_mk, Real.volume_Ioo]
      rw [e1]
      congr 2
      rcases le_total (param u) (param v) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  have hJsub : ∀ ε ∈ F, J ε ⊆ Icc 0 1 := by
    intro ε hε
    induction ε using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv⟩ := hseg _ hε u v rfl
      have h₁ := (hparam _ hu).2
      have h₂ := (hparam _ hv).2
      simp only [hJ, Sym2.lift_mk]
      intro x ⟨hx₁, hx₂⟩
      constructor
      · exact (le_min h₁.1 h₂.1).trans hx₁.le
      · exact hx₂.le.trans (max_le h₁.2 h₂.2)
  -- no point of `V` is strictly inside the parameter interval of an edge
  have hout : ∀ ε ∈ F, ∀ u v : V, ε = s(u, v) → ∀ w : V, (w : E) ∈ segment ℝ p q →
      param w ∉ Ioo (min (param u) (param v)) (max (param u) (param v)) := by
    intro ε hε u v he w hw hmem
    obtain ⟨hu, hv⟩ := hseg ε hε u v he
    have huv := hadj ε hε u v he
    have hne : param u ≠ param v := fun h ↦ huv.1 (by
      rw [← (hparam _ hu).1, ← (hparam _ hv).1, h])
    refine huv.2.2 w w.2 ?_
    rw [← (hparam _ hu).1, ← (hparam _ hv).1, ← (hparam _ hw).1, hfdef]
    have := image_openSegment ℝ (AffineMap.lineMap p q : ℝ →ᵃ[ℝ] E) (param u) (param v)
    rw [← this, openSegment_eq_Ioo' hne]
    exact ⟨param w, hmem, rfl⟩
  have hdisj : (F : Set (Sym2 V)).PairwiseDisjoint J := by
    intro ε₁ hε₁ ε₂ hε₂ hne
    induction ε₁ using Sym2.ind with
    | _ u₁ v₁ =>
    induction ε₂ using Sym2.ind with
    | _ u₂ v₂ =>
      obtain ⟨hu₁, hv₁⟩ := hseg _ hε₁ u₁ v₁ rfl
      obtain ⟨hu₂, hv₂⟩ := hseg _ hε₂ u₂ v₂ rfl
      have hne₁ : param u₁ ≠ param v₁ := fun h ↦ (hadj _ hε₁ u₁ v₁ rfl).1 (by
        rw [← (hparam _ hu₁).1, ← (hparam _ hv₁).1, h])
      have hne₂ : param u₂ ≠ param v₂ := fun h ↦ (hadj _ hε₂ u₂ v₂ rfl).1 (by
        rw [← (hparam _ hu₂).1, ← (hparam _ hv₂).1, h])
      rcases disjoint_Ioo_or_eq hne₁ hne₂ (hout _ hε₁ u₁ v₁ rfl u₂ hu₂)
        (hout _ hε₁ u₁ v₁ rfl v₂ hv₂) (hout _ hε₂ u₂ v₂ rfl u₁ hu₁)
        (hout _ hε₂ u₂ v₂ rfl v₁ hv₁) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simpa [Function.onFun, hJ] using h
      · exfalso
        apply hne
        have e₁ : u₁ = u₂ := Subtype.ext (by rw [← (hparam _ hu₁).1, ← (hparam _ hu₂).1, h₁])
        have e₂ : v₁ = v₂ := Subtype.ext (by rw [← (hparam _ hv₁).1, ← (hparam _ hv₂).1, h₂])
        rw [e₁, e₂]
      · exfalso
        apply hne
        have e₁ : u₁ = v₂ := Subtype.ext (by rw [← (hparam _ hu₁).1, ← (hparam _ hv₂).1, h₁])
        have e₂ : v₁ = u₂ := Subtype.ext (by rw [← (hparam _ hv₁).1, ← (hparam _ hu₂).1, h₂])
        rw [e₁, e₂, Sym2.eq_swap]
  calc ∑ ε ∈ F, edgeLength ε = ∑ ε ∈ F, volume (J ε) * EDist.edist p q :=
        Finset.sum_congr rfl hlen
    _ = volume (⋃ ε ∈ F, J ε) * EDist.edist p q := by
        rw [← Finset.sum_mul, measure_biUnion_finset hdisj fun ε _ ↦ ?_]
        simp only [hJ]
        induction ε using Sym2.ind with
        | _ u v => exact measurableSet_Ioo
    _ ≤ volume (Icc (0 : ℝ) 1) * EDist.edist p q := by
        gcongr
        exact iUnion₂_subset hJsub
    _ = EDist.edist p q := by simp

open Classical in
/-- **The subdivision graph is no longer than the network.** -/
theorem drawnLength_subdivisionGraph_le :
    (subdivisionGraph T V).drawnLength ≤ ∑ e ∈ T, EDist.edist e.1 e.2 := by
  classical
  rw [drawnLength_eq_sum_edgeLength]
  have hsupp : ∀ ε ∈ (subdivisionGraph T V).edgeFinset, ∃ e ∈ T,
      ∀ x ∈ ε, (x : E) ∈ segment ℝ e.1 e.2 := by
    intro ε hε
    induction ε using Sym2.ind with
    | _ u v =>
      obtain ⟨-, ⟨e, he, hu, hv⟩, -⟩ :=
        (SimpleGraph.mem_edgeSet _).1 (SimpleGraph.mem_edgeFinset.1 hε)
      refine ⟨e, he, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hu
      · exact hv
  choose! φ hφT hφ using hsupp
  rw [← Finset.sum_fiberwise_of_maps_to hφT]
  refine Finset.sum_le_sum fun e _ ↦ sum_edgeLength_le_of_subset_segment (T := T) fun ε hε ↦ ?_
  obtain ⟨hε', rfl⟩ := Finset.mem_filter.1 hε
  exact ⟨hε', hφ ε hε'⟩

open Classical in
/-- **Bałaban's tree length** relative to `S` and `𝒬`: the infimum of the lengths of the trees
drawn in `S` with straight edges that meet every `Q ∈ 𝒬` (`⊤` if there is none). -/
def treeGraphLength (S : Set E) (𝒬 : Set (Set E)) : ℝ≥0∞ :=
  ⨅ (V : Finset E) (G : SimpleGraph V)
    (_ : G.IsTree ∧ G.drawing ⊆ S ∧ ∀ Q ∈ 𝒬, (Q ∩ G.drawing).Nonempty), G.drawnLength

/-- **A drawn tree is a connected network**: `treeLength ≤ treeGraphLength`. -/
theorem treeLength_le_treeGraphLength (S : Set E) (𝒬 : Set (Set E)) :
    treeLength S 𝒬 ≤ treeGraphLength S 𝒬 := by
  refine le_iInf₂ fun V G ↦ le_iInf fun ⟨hG, hGS, hG𝒬⟩ ↦ ?_
  obtain ⟨T, hT, hlen⟩ := G.exists_network_of_drawing
  refine (treeLength_le (T := T) ?_ ?_ ?_).trans hlen
  · rw [hT]; exact SimpleGraph.isConnected_drawing hG.connected
  · rw [hT]; exact hGS
  · intro Q hQ; rw [hT]; exact hG𝒬 Q hQ


/-- **Every connected network contains a drawn tree of no greater length meeting the same sets**
(finitely many): the spanning trees of the subdivision graph on the endpoints, a point of each
pairwise intersection and a point of each set. -/
theorem treeGraphLength_le_treeLength {S : Set E} {𝒬 : Set (Set E)} (h𝒬 : 𝒬.Finite) :
    treeGraphLength S 𝒬 ≤ treeLength S 𝒬 := by
  classical
  refine le_iInf₂ fun T hT ↦ ?_
  obtain ⟨hTc, hTS, hT𝒬⟩ := hT
  set U := ⋃ e ∈ T, segment ℝ e.1 e.2 with hU
  obtain ⟨u₀, hu₀⟩ := hTc.nonempty
  set Vint : Finset E := (T ×ˢ T).image fun ef ↦
    if h : (segment ℝ ef.1.1 ef.1.2 ∩ segment ℝ ef.2.1 ef.2.2).Nonempty then h.some else ef.1.1
  set VQ : Finset E := h𝒬.toFinset.image fun Q ↦ if h : (Q ∩ U).Nonempty then h.some else u₀
  set V : Finset E := T.image Prod.fst ∪ Vint ∪ VQ with hV
  have hVU : ∀ x ∈ V, x ∈ U := by
    intro x hx
    simp only [hV, Finset.mem_union, Finset.mem_image, Vint, VQ] at hx
    rcases hx with (⟨e, he, rfl⟩ | ⟨ef, hef, rfl⟩) | ⟨Q, hQ, rfl⟩
    · exact mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩
    · obtain ⟨he, -⟩ := Finset.mem_product.1 hef
      split_ifs with h
      · exact mem_iUnion₂.2 ⟨ef.1, he, h.some_mem.1⟩
      · exact mem_iUnion₂.2 ⟨ef.1, he, left_mem_segment ℝ _ _⟩
    · split_ifs with h
      · exact h.some_mem.2
      · exact hu₀
  have hVe : ∀ e ∈ T, e.1 ∈ V := fun e he ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  have hVi : ∀ e ∈ T, ∀ f ∈ T, (segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2).Nonempty →
      ∃ z ∈ V, z ∈ segment ℝ e.1 e.2 ∧ z ∈ segment ℝ f.1 f.2 := fun e he f hf h ↦
    ⟨h.some, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨(e, f), Finset.mem_product.2 ⟨he, hf⟩, by simp only [dite_eq_left h]⟩)), h.some_mem⟩
  have hVQ : ∀ Q ∈ 𝒬, ∃ z ∈ V, z ∈ Q := fun Q hQ ↦
    ⟨(hT𝒬 Q hQ).some, Finset.mem_union_right _ (Finset.mem_image.2
      ⟨Q, h𝒬.mem_toFinset.2 hQ, by simp only [dite_eq_left (hT𝒬 Q hQ)]⟩), (hT𝒬 Q hQ).some_mem.1⟩
  obtain ⟨H, hHG, hH⟩ := (subdivisionGraph_connected hTc hVe hVi hVU).exists_isTree_le
  refine iInf₂_le_of_le V H (iInf_le_of_le ⟨hH, ?_, fun Q hQ ↦ ?_⟩ ?_)
  · exact (SimpleGraph.drawing_mono hHG).trans ((drawing_subdivisionGraph_subset hVU).trans hTS)
  · obtain ⟨z, hzV, hzQ⟩ := hVQ Q hQ
    exact ⟨z, hzQ, SimpleGraph.subset_drawing H hzV⟩
  · exact (SimpleGraph.drawnLength_mono hHG).trans drawnLength_subdivisionGraph_le

/-- **Bałaban's tree length is the tree length** (finitely many sets to meet, e.g. the cubes of a
domain): the shortest connected networks may be taken to be trees. -/
theorem treeGraphLength_eq_treeLength {S : Set E} {𝒬 : Set (Set E)} (h𝒬 : 𝒬.Finite) :
    treeGraphLength S 𝒬 = treeLength S 𝒬 :=
  le_antisymm (treeGraphLength_le_treeLength h𝒬) (treeLength_le_treeGraphLength S 𝒬)
