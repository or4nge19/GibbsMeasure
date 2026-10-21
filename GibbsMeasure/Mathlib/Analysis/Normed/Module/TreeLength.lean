/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ConnectedFinset
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Tree length

For a set `S` and a family `𝒬` of sets in a real normed space `E`, the *tree length*
`treeLength S 𝒬 : ℝ≥0∞` is the infimum of the total length `∑ ‖p - q‖` of the finite families of
segments `[p, q]` (a *network* `T : Finset (E × E)`) whose union is connected, lies in `S`, and
meets every `Q ∈ 𝒬`; it is `⊤` if there is no such network. A point `x` is the network
`{(x, x)}` of length `0`.

This is Bałaban's linear size of a localization domain (CMP 109, p. 257): for a union `X` of
cubes of side `M`, "a length of a shortest graph" among the "tree graphs contained in `X` and
intersecting all the cubes in `X`", divided by `M`; the graphs live in continuous space. Bałaban
minimizes over tree graphs, `treeLength` over all connected finite unions of segments; the two
infima are equal for finitely many sets to meet (`treeGraphLength_eq_treeLength`, in
`TreeLength/TreeGraph.lean`: a shortest connected network may be taken to be a tree).

## Main statements

* `treeLength_le`, `le_treeLength_add`: the infimum, from above and from below;
* `treeLength_le_treeLength`: antitone in `S`; monotone in `𝒬` up to shrinking its sets;
* `treeLength_eq_zero_of_mem`: a common point of `S` and all `Q ∈ 𝒬` gives length `0`;
  `treeLength_empty_left`: no network lies in `∅`;
* `le_treeLength_add_of_isConnected`: a lower bound in terms of the one-dimensional Hausdorff
  measure of connected sets passes to `treeLength`, since a network of length `ℓ` has
  `μH[1] ≤ ℓ` (`hausdorffMeasure_biUnion_segment_le`);
* `treeLength_image_le`: a `K`-Lipschitz affine map multiplies tree lengths by at most `K`
  (translations, `K = 1`; scalings);
* composition (Bałaban, CMP 116 (2.27)): `treeLength_insert_le` (attach a set by one segment),
  `treeLength_union_image_le` (attach `n` sets, each by one segment of length `≤ a`: `+ n a`),
  `treeLength_union_le` (join two networks by one segment of length `≤ a`), and
  `treeLength_biUnion_add_le` (`treeLength (⋃ Sᵢ) (⋃ 𝒬ᵢ) + a ≤ ∑ (treeLength Sᵢ 𝒬ᵢ + a)` along a
  connected graph of possible junctions of length `≤ a`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

variable {E F : Type*}

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F]
  [NormedSpace ℝ F] {S S' : Set E} {𝒬 𝒬' : Set (Set E)} {a b : ℝ≥0∞}

/-- The **tree length** of `S` relative to `𝒬`: the infimum of `∑ ‖p - q‖` over the finite
families `T` of segments `[p, q]` whose union is connected, contained in `S`, and meets every
`Q ∈ 𝒬` (`⊤` if there is none). -/
noncomputable def treeLength (S : Set E) (𝒬 : Set (Set E)) : ℝ≥0∞ :=
  ⨅ (T : Finset (E × E)) (_ : IsConnected (⋃ e ∈ T, segment ℝ e.1 e.2) ∧
      (⋃ e ∈ T, segment ℝ e.1 e.2) ⊆ S ∧
      ∀ Q ∈ 𝒬, (Q ∩ ⋃ e ∈ T, segment ℝ e.1 e.2).Nonempty),
    ∑ e ∈ T, edist e.1 e.2

/-- A connected network in `S` meeting every `Q ∈ 𝒬` bounds the tree length by its length. -/
theorem treeLength_le {T : Finset (E × E)} (hT : IsConnected (⋃ e ∈ T, segment ℝ e.1 e.2))
    (hTS : (⋃ e ∈ T, segment ℝ e.1 e.2) ⊆ S)
    (hT𝒬 : ∀ Q ∈ 𝒬, (Q ∩ ⋃ e ∈ T, segment ℝ e.1 e.2).Nonempty) :
    treeLength S 𝒬 ≤ ∑ e ∈ T, edist e.1 e.2 :=
  iInf₂_le T ⟨hT, hTS, hT𝒬⟩

/-- A lower bound `b ≤ ℓ + a`, valid for the length `ℓ` of every connected network in `S` meeting
every `Q ∈ 𝒬`, holds for the tree length. -/
theorem le_treeLength_add
    (h : ∀ T : Finset (E × E), IsConnected (⋃ e ∈ T, segment ℝ e.1 e.2) →
      (⋃ e ∈ T, segment ℝ e.1 e.2) ⊆ S → (∀ Q ∈ 𝒬, (Q ∩ ⋃ e ∈ T, segment ℝ e.1 e.2).Nonempty) →
      b ≤ ∑ e ∈ T, edist e.1 e.2 + a) :
    b ≤ treeLength S 𝒬 + a := by
  simp only [treeLength, ENNReal.iInf_add]
  exact le_iInf₂ fun T hT => h T hT.1 hT.2.1 hT.2.2

/-- A lower bound valid for the length of every connected network in `S` meeting every `Q ∈ 𝒬`
holds for the tree length. -/
theorem le_treeLength
    (h : ∀ T : Finset (E × E), IsConnected (⋃ e ∈ T, segment ℝ e.1 e.2) →
      (⋃ e ∈ T, segment ℝ e.1 e.2) ⊆ S → (∀ Q ∈ 𝒬, (Q ∩ ⋃ e ∈ T, segment ℝ e.1 e.2).Nonempty) →
      b ≤ ∑ e ∈ T, edist e.1 e.2) :
    b ≤ treeLength S 𝒬 := by
  simpa using le_treeLength_add (a := 0) (by simpa using h)

/-- The tree length decreases when `S` grows, and when each set of `𝒬` is replaced by a set of
`𝒬'` that it contains: `treeLength S' 𝒬 ≤ treeLength S 𝒬'` if `S ⊆ S'` and every `Q ∈ 𝒬`
contains some `Q' ∈ 𝒬'`. -/
theorem treeLength_le_treeLength (hS : S ⊆ S') (h𝒬 : ∀ Q ∈ 𝒬, ∃ Q' ∈ 𝒬', Q' ⊆ Q) :
    treeLength S' 𝒬 ≤ treeLength S 𝒬' :=
  le_treeLength fun _ hT hTS hT𝒬 => treeLength_le hT (hTS.trans hS) fun Q hQ => by
    obtain ⟨Q', hQ', hsub⟩ := h𝒬 Q hQ
    exact (hT𝒬 Q' hQ').mono (inter_subset_inter_left _ hsub)

/-- A larger ambient set admits more networks. -/
theorem treeLength_anti (hS : S ⊆ S') : treeLength S' 𝒬 ≤ treeLength S 𝒬 :=
  treeLength_le_treeLength hS fun Q hQ => ⟨Q, hQ, subset_rfl⟩

/-- More sets to meet cost more length. -/
theorem treeLength_mono (h𝒬 : 𝒬 ⊆ 𝒬') : treeLength S 𝒬 ≤ treeLength S 𝒬' :=
  treeLength_le_treeLength subset_rfl fun Q hQ => ⟨Q, h𝒬 hQ, subset_rfl⟩

/-- A point of `S` lying in every `Q ∈ 𝒬` is a network of length `0`. -/
theorem treeLength_eq_zero_of_mem {x : E} (hx : x ∈ S) (h𝒬 : ∀ Q ∈ 𝒬, x ∈ Q) :
    treeLength S 𝒬 = 0 := by
  refine nonpos_iff_eq_zero.1 ((treeLength_le (T := {(x, x)}) ?_ ?_ ?_).trans_eq (by simp))
  all_goals simp only [Finset.set_biUnion_singleton, segment_same]
  · exact isConnected_singleton
  · exact singleton_subset_iff.2 hx
  · exact fun Q hQ => ⟨x, h𝒬 Q hQ, rfl⟩

/-- A single set met by `S` has tree length `0` relative to `S`. -/
theorem treeLength_singleton {Q : Set E} (hQ : (S ∩ Q).Nonempty) : treeLength S {Q} = 0 :=
  let ⟨_, hxS, hxQ⟩ := hQ
  treeLength_eq_zero_of_mem hxS fun _ h => (mem_singleton_iff.1 h) ▸ hxQ

/-- No network lies in the empty set. -/
@[simp]
theorem treeLength_empty_left : treeLength (∅ : Set E) 𝒬 = ⊤ :=
  top_le_iff.1 <| le_treeLength fun _ hT hTS _ => absurd (hT.nonempty.mono hTS) (by simp)

/-! ### Composition -/

/-- **Attaching a set by one segment.** If from every point `y` of `Q₀ ∩ S`, `Q₀ ∈ 𝒬`, a segment
`[y, z]` of length `≤ a` inside `S' ⊇ S` reaches `Q`, then
`treeLength S' (insert Q 𝒬) ≤ treeLength S 𝒬 + a`. -/
theorem treeLength_insert_le {Q₀ Q : Set E} (hS : S ⊆ S') (hQ₀ : Q₀ ∈ 𝒬)
    (h : ∀ y ∈ Q₀ ∩ S, ∃ z ∈ Q, segment ℝ y z ⊆ S' ∧ edist y z ≤ a) :
    treeLength S' (insert Q 𝒬) ≤ treeLength S 𝒬 + a := by
  classical
  refine le_treeLength_add fun T hT hTS hT𝒬 => ?_
  obtain ⟨y, hyQ₀, hyT⟩ := hT𝒬 Q₀ hQ₀
  obtain ⟨z, hzQ, hyzS, hyz⟩ := h y ⟨hyQ₀, hTS hyT⟩
  have hU : (⋃ e ∈ {(y, z)} ∪ T, segment ℝ e.1 e.2) =
      segment ℝ y z ∪ ⋃ e ∈ T, segment ℝ e.1 e.2 := by
    rw [Finset.set_biUnion_union, Finset.set_biUnion_singleton]
  refine (treeLength_le (T := {(y, z)} ∪ T) ?_ ?_ ?_).trans ?_
  · rw [hU]
    exact ((convex_segment y z).isConnected ⟨y, left_mem_segment ℝ y z⟩).union
      ⟨y, left_mem_segment ℝ y z, hyT⟩ hT
  · rw [hU]
    exact union_subset hyzS (hTS.trans hS)
  · rw [hU]
    rintro Q' (rfl | hQ')
    · exact ⟨z, hzQ, Or.inl (right_mem_segment ℝ y z)⟩
    · exact (hT𝒬 Q' hQ').mono (inter_subset_inter_right _ subset_union_right)
  · calc ∑ e ∈ {(y, z)} ∪ T, edist e.1 e.2
        ≤ ∑ e ∈ {(y, z)}, edist e.1 e.2 + ∑ e ∈ T, edist e.1 e.2 :=
          le_self_add.trans Finset.sum_union_inter.le
      _ ≤ ∑ e ∈ T, edist e.1 e.2 + a := by
          rw [Finset.sum_singleton, add_comm]
          gcongr

/-- **Attaching finitely many sets by segments.** If for each `i ∈ s` there is `Q₀ ∈ 𝒬` such that
from every point `y` of `Q₀ ∩ S` a segment `[y, z]` of length `≤ a` inside `S` reaches `Q i`, then
`treeLength S (𝒬 ∪ Q '' s) ≤ treeLength S 𝒬 + #s * a`. -/
theorem treeLength_union_image_le {ι : Type*} (s : Finset ι) (Q : ι → Set E)
    (h : ∀ i ∈ s, ∃ Q₀ ∈ 𝒬, ∀ y ∈ Q₀ ∩ S, ∃ z ∈ Q i, segment ℝ y z ⊆ S ∧ edist y z ≤ a) :
    treeLength S (𝒬 ∪ Q '' s) ≤ treeLength S 𝒬 + s.card * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨Q₀, hQ₀, hseg⟩ := h i (Finset.mem_insert_self i s)
    have ih' := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have e : 𝒬 ∪ Q '' ↑(insert i s) = insert (Q i) (𝒬 ∪ Q '' s) := by
      rw [Finset.coe_insert, image_insert_eq, union_insert]
    rw [e, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_one_mul,
      ← add_assoc]
    calc treeLength S (insert (Q i) (𝒬 ∪ Q '' s)) ≤ treeLength S (𝒬 ∪ Q '' s) + a :=
          treeLength_insert_le subset_rfl (mem_union_left _ hQ₀) hseg
      _ ≤ treeLength S 𝒬 + s.card * a + a := by gcongr

/-- **Joining two networks by one segment.** If every point of `Q₁ ∈ 𝒬₁` is joined to every point
of `Q₂ ∈ 𝒬₂` by a segment of length `≤ a` inside `S₁ ∪ S₂`, then
`treeLength (S₁ ∪ S₂) (𝒬₁ ∪ 𝒬₂) ≤ treeLength S₁ 𝒬₁ + treeLength S₂ 𝒬₂ + a`. -/
theorem treeLength_union_le {S₁ S₂ : Set E} {𝒬₁ 𝒬₂ : Set (Set E)} {Q₁ Q₂ : Set E}
    (hQ₁ : Q₁ ∈ 𝒬₁) (hQ₂ : Q₂ ∈ 𝒬₂)
    (h : ∀ y₁ ∈ Q₁, ∀ y₂ ∈ Q₂, segment ℝ y₁ y₂ ⊆ S₁ ∪ S₂ ∧ edist y₁ y₂ ≤ a) :
    treeLength (S₁ ∪ S₂) (𝒬₁ ∪ 𝒬₂) ≤ treeLength S₁ 𝒬₁ + treeLength S₂ 𝒬₂ + a := by
  classical
  rw [add_assoc]
  refine le_treeLength_add fun T₁ hT₁ hT₁S h𝒬₁ => ?_
  rw [add_left_comm]
  refine le_treeLength_add fun T₂ hT₂ hT₂S h𝒬₂ => ?_
  obtain ⟨y₁, hy₁Q, hy₁T⟩ := h𝒬₁ Q₁ hQ₁
  obtain ⟨y₂, hy₂Q, hy₂T⟩ := h𝒬₂ Q₂ hQ₂
  obtain ⟨hseg, hlen⟩ := h y₁ hy₁Q y₂ hy₂Q
  set Γ₁ := ⋃ e ∈ T₁, segment ℝ e.1 e.2
  set Γ₂ := ⋃ e ∈ T₂, segment ℝ e.1 e.2
  have hU : (⋃ e ∈ T₁ ∪ ({(y₁, y₂)} ∪ T₂), segment ℝ e.1 e.2) =
      Γ₁ ∪ (segment ℝ y₁ y₂ ∪ Γ₂) := by
    rw [Finset.set_biUnion_union, Finset.set_biUnion_union, Finset.set_biUnion_singleton]
  refine (treeLength_le (T := T₁ ∪ ({(y₁, y₂)} ∪ T₂)) ?_ ?_ ?_).trans ?_
  · rw [hU]
    refine hT₁.union ⟨y₁, hy₁T, Or.inl (left_mem_segment ℝ y₁ y₂)⟩ ?_
    exact ((convex_segment y₁ y₂).isConnected ⟨y₁, left_mem_segment ℝ y₁ y₂⟩).union
      ⟨y₂, right_mem_segment ℝ y₁ y₂, hy₂T⟩ hT₂
  · rw [hU]
    exact union_subset (hT₁S.trans subset_union_left)
      (union_subset hseg (hT₂S.trans subset_union_right))
  · rw [hU]
    rintro Q (hQ | hQ)
    · exact (h𝒬₁ Q hQ).mono (inter_subset_inter_right _ subset_union_left)
    · exact (h𝒬₂ Q hQ).mono (inter_subset_inter_right _
        (subset_union_right.trans subset_union_right))
  · calc ∑ e ∈ T₁ ∪ ({(y₁, y₂)} ∪ T₂), edist e.1 e.2
        ≤ ∑ e ∈ T₁, edist e.1 e.2 + ∑ e ∈ {(y₁, y₂)} ∪ T₂, edist e.1 e.2 :=
          le_self_add.trans Finset.sum_union_inter.le
      _ ≤ ∑ e ∈ T₁, edist e.1 e.2 +
            (∑ e ∈ {(y₁, y₂)}, edist e.1 e.2 + ∑ e ∈ T₂, edist e.1 e.2) := by
          gcongr
          exact le_self_add.trans Finset.sum_union_inter.le
      _ ≤ ∑ e ∈ T₂, edist e.1 e.2 + (∑ e ∈ T₁, edist e.1 e.2 + a) := by
          rw [Finset.sum_singleton]
          calc ∑ e ∈ T₁, edist e.1 e.2 + (edist y₁ y₂ + ∑ e ∈ T₂, edist e.1 e.2)
              ≤ ∑ e ∈ T₁, edist e.1 e.2 + (a + ∑ e ∈ T₂, edist e.1 e.2) := by gcongr
            _ = _ := by ring

/-- **Composition of tree lengths** (Bałaban, CMP 116 (2.27), with junction cost `a`). Let `G` be
a graph on the indices, connected on the finite set `s`, such that along every edge `i ~ j` some
`Q ∈ 𝒬 i` and `Q' ∈ 𝒬 j` are joined, from any of their points, by segments of length `≤ a` inside
`S i ∪ S j`. Then
`treeLength (⋃ i ∈ s, S i) (⋃ i ∈ s, 𝒬 i) + a ≤ ∑ i ∈ s, (treeLength (S i) (𝒬 i) + a)`. -/
theorem treeLength_biUnion_add_le {ι : Type*} (G : SimpleGraph ι) {s : Finset ι}
    (hs : (G.induce (s : Set ι)).Connected) (S : ι → Set E) (𝒬 : ι → Set (Set E))
    (h : ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → ∃ Q ∈ 𝒬 i, ∃ Q' ∈ 𝒬 j,
      ∀ y ∈ Q, ∀ y' ∈ Q', segment ℝ y y' ⊆ S i ∪ S j ∧ edist y y' ≤ a) :
    treeLength (⋃ i ∈ s, S i) (⋃ i ∈ s, 𝒬 i) + a ≤ ∑ i ∈ s, (treeLength (S i) (𝒬 i) + a) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  obtain ⟨⟨i₀, hi₀⟩⟩ := hs.nonempty
  rcases le_or_gt s.card 1 with hs₁ | hs₁
  · obtain rfl : s = {i₀} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi₀, fun j hj => Finset.card_le_one.1 hs₁ j hj i₀ hi₀⟩
    simp
  obtain ⟨k, hk, j, hj, hjk, hconn⟩ := hs.exists_adj_connected_induce_erase hs₁
  have hj' := Finset.mem_of_mem_erase hj
  obtain ⟨Q, hQ, Q', hQ', hQQ'⟩ := h j hj' k hk hjk
  have ih' := ih (s.erase k) (Finset.erase_ssubset hk) hconn fun i hi i' hi' hii' =>
    h i (Finset.mem_of_mem_erase hi) i' (Finset.mem_of_mem_erase hi') hii'
  have hsk : s = insert k (s.erase k) := (Finset.insert_erase hk).symm
  have hU : (⋃ i ∈ s, S i) = (⋃ i ∈ s.erase k, S i) ∪ S k := by
    conv_lhs => rw [hsk, Finset.set_biUnion_insert]
    exact union_comm _ _
  have hU𝒬 : (⋃ i ∈ s, 𝒬 i) = (⋃ i ∈ s.erase k, 𝒬 i) ∪ 𝒬 k := by
    conv_lhs => rw [hsk, Finset.set_biUnion_insert]
    exact union_comm _ _
  have hjoin : treeLength ((⋃ i ∈ s.erase k, S i) ∪ S k) ((⋃ i ∈ s.erase k, 𝒬 i) ∪ 𝒬 k) ≤
      treeLength (⋃ i ∈ s.erase k, S i) (⋃ i ∈ s.erase k, 𝒬 i) + treeLength (S k) (𝒬 k) + a :=
    treeLength_union_le (mem_iUnion₂.2 ⟨j, hj, hQ⟩) hQ' fun y hy y' hy' =>
      ⟨(hQQ' y hy y' hy').1.trans (union_subset_union_left _ (subset_biUnion_of_mem hj)),
        (hQQ' y hy y' hy').2⟩
  rw [hU, hU𝒬, ← Finset.sum_erase_add _ _ hk]
  calc treeLength ((⋃ i ∈ s.erase k, S i) ∪ S k) ((⋃ i ∈ s.erase k, 𝒬 i) ∪ 𝒬 k) + a
      ≤ treeLength (⋃ i ∈ s.erase k, S i) (⋃ i ∈ s.erase k, 𝒬 i) + treeLength (S k) (𝒬 k) +
          a + a := by gcongr
    _ = treeLength (⋃ i ∈ s.erase k, S i) (⋃ i ∈ s.erase k, 𝒬 i) + a +
          (treeLength (S k) (𝒬 k) + a) := by ring
    _ ≤ ∑ i ∈ s.erase k, (treeLength (S i) (𝒬 i) + a) + (treeLength (S k) (𝒬 k) + a) := by
        gcongr

/-- A `K`-Lipschitz affine map, `K ≠ 0`, multiplies tree lengths by at most `K`: it maps
segments onto segments and networks onto networks. -/
theorem treeLength_image_le (f : E →ᵃ[ℝ] F) {K : ℝ≥0} (hK : K ≠ 0) (hf : LipschitzWith K f) :
    treeLength (f '' S) ((f '' ·) '' 𝒬) ≤ K * treeLength S 𝒬 := by
  classical
  simp only [treeLength, ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hK) ENNReal.coe_ne_top]
  refine le_iInf₂ fun T hT => ?_
  have hU : (⋃ e ∈ T.image (Prod.map f f), segment ℝ e.1 e.2) =
      f '' ⋃ e ∈ T, segment ℝ e.1 e.2 := by
    rw [Finset.set_biUnion_finset_image, image_iUnion₂]
    refine iUnion₂_congr fun e _ => ?_
    exact (image_segment ℝ f e.1 e.2).symm
  have hc : IsConnected (⋃ e ∈ T.image (Prod.map f f), segment ℝ e.1 e.2) := by
    rw [hU]
    exact hT.1.image _ hf.continuous.continuousOn
  have hS : (⋃ e ∈ T.image (Prod.map f f), segment ℝ e.1 e.2) ⊆ f '' S := by
    rw [hU]
    exact image_mono hT.2.1
  have h𝒬 : ∀ Q ∈ (f '' ·) '' 𝒬,
      (Q ∩ ⋃ e ∈ T.image (Prod.map f f), segment ℝ e.1 e.2).Nonempty := by
    rw [hU]
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨x, hxQ, hxT⟩ := hT.2.2 Q hQ
    exact ⟨f x, mem_image_of_mem f hxQ, mem_image_of_mem f hxT⟩
  refine (iInf₂_le (T.image (Prod.map f f)) ⟨hc, hS, h𝒬⟩).trans ?_
  calc ∑ e ∈ T.image (Prod.map f f), edist e.1 e.2
        ≤ ∑ e ∈ T, edist (f e.1) (f e.2) :=
          Finset.sum_image_le_of_nonneg fun _ _ => zero_le
      _ ≤ ∑ e ∈ T, K * edist e.1 e.2 := Finset.sum_le_sum fun e _ => hf.edist_le_mul _ _
      _ = K * ∑ e ∈ T, edist e.1 e.2 := Finset.mul_sum _ _ _ |>.symm

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {S : Set E} {𝒬 : Set (Set E)} {a b : ℝ≥0∞}

/-- A network of total length `ℓ` has one-dimensional Hausdorff measure at most `ℓ`. -/
theorem hausdorffMeasure_biUnion_segment_le (T : Finset (E × E)) :
    μH[1] (⋃ e ∈ T, segment ℝ e.1 e.2) ≤ ∑ e ∈ T, edist e.1 e.2 :=
  (measure_biUnion_finset_le T _).trans_eq (by simp)

/-- A lower bound `b ≤ μH[1] Γ + a`, valid for every connected `Γ ⊆ S` meeting every `Q ∈ 𝒬`,
holds for the tree length. -/
theorem le_treeLength_add_of_isConnected
    (h : ∀ Γ : Set E, IsConnected Γ → Γ ⊆ S → (∀ Q ∈ 𝒬, (Q ∩ Γ).Nonempty) → b ≤ μH[1] Γ + a) :
    b ≤ treeLength S 𝒬 + a :=
  le_treeLength_add fun T hT hTS hT𝒬 => (h _ hT hTS hT𝒬).trans <| by
    gcongr
    exact hausdorffMeasure_biUnion_segment_le T

end Normed
