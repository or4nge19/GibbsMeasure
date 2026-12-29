/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.Separation
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.AnimalCover
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeTouchGraph
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InfiniteCluster

/-!
# The relative tree length of a set of torus cubes

In T. Bałaban, CMP 122 (1989) 355, (1.67), the size of a localization domain `Y` relative to a
region `Z` is `d_{k,Z}(Y)`: `M⁻¹` times the length of a shortest tree graph contained in `Y`
meeting all the `M`-cubes of `Y \ Z`. In units of `M`, for sets `X` (the domain) and `R` (the
regions) of cubes of the torus `(ℤ/N)^ι`,

  `torusTreeLengthRel N X R := ⨅ {treeLength (⋃ X̂) {cubes of X̂ outside R} | X̂ mod N = X}`.

The tree pays for its length inside `R` too; it only has to meet the cubes outside `R`.

* `torusTreeLengthRel_le`, `torusTreeLengthRel_anti`, `torusTreeLengthRel_of_disjoint`: at most
  the tree length, antitone in `R`, and equal to it when `X` misses `R`;
* `card_sdiff_le_three_pow_mul_torusTreeLengthRel_add_one`: the volume bound
  `#(X \ R) ≤ 3ᵈ (d_rel(X) + 1)`;
* `torusTreeLengthRel_union_le`, `torusTreeLengthRel_biUnion_add_le`: the composition
  `d_rel(⋃ D) + a ≤ ∑_{Y ∈ D} (d_rel(Y) + a)`, `a ≥ √(d + 3)` (CMP 116 (2.27)), for families
  connected through cubes **outside** `R`. Through a cube of `R` it fails: two arms on opposite
  sides of a region have `d_rel = 0` each, their union `≥ diam`;
* `connected_induce_cubeTouchGraph_of_isPreconnected`: the cubes met by a preconnected set, when
  they cover it, are connected in the touch graph `SimpleGraph.cubeTouchGraph`;
* `exists_connected_cover_of_torusTreeLengthRel_lt`: if `d_rel(X) < ℓ`, the cubes of `X \ R` lie
  in a touch-connected set of at most `3ᵈ (ℓ + 1)` torus cubes, those met by a short tree;
* `sum_exp_neg_mul_torusTreeLengthRel_le`: **the count through a cube outside the regions**: for
  sets `X` determined by their parts outside `R`, all containing a cube `x ∉ R`,
  `∑ e^{-κ d_rel(X)} ≤ K_d` for `κ ≥ κ_d`, where
  `κ_d = 2·3ᵈ (2 log (2·3ᵈ) + 1 + log 2)` and
  `K_d = 2^{2·3ᵈ} e^{2·3ᵈ (2 log (2·3ᵈ) + 1)} / ((2·3ᵈ)² (e - 1))`;
* `sum_exp_neg_mul_torusTreeLengthRel_le_card_mul`: **the count through a region**: if every set
  of the family meets a set `𝒜` of cubes outside `R`, the sum is at most `#𝒜 K_d`. For `𝒜` the
  cubes along the boundary of a region `Y_i`, this is the `O(1) M^{-d+1} |∂Y_i|` of CMP 122
  (1.94).

The part of a domain outside the regions need not be connected: arms on opposite sides of a
region are joined by the tree through the region. That part is covered by the cubes the tree
meets, a touch-connected set of `O(d_rel)` cubes, and the count is
`SimpleGraph.sum_exp_neg_mul_le_of_forall_subset_connected` for the touch graph
(degree `≤ 2·3ᵈ`).
-/

@[expose] public section

open MeasureTheory Set SimpleGraph Metric
open scoped ENNReal

namespace EuclideanSpace

variable {ι : Type*} {N : ℕ}

/-! ### The cubes met by a connected set -/

/-- A closed unit cube is closed. -/
theorem isClosed_unitCube (n : ι → ℤ) : IsClosed (unitCube n) := by
  have e : unitCube n =
      ⋂ i, ({x : EuclideanSpace ℝ ι | (n i : ℝ) ≤ x i} ∩ {x | x i ≤ n i + 1}) := by
    ext x
    simp [mem_unitCube]
  rw [e]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- **Meeting cubes touch**: if the closed cubes of `n` and `m` meet, then `|mᵢ - nᵢ| ≤ 1`. -/
theorem abs_sub_le_one_of_unitCube_inter_nonempty {n m : ι → ℤ}
    (h : (unitCube n ∩ unitCube m).Nonempty) (i : ι) : |m i - n i| ≤ 1 := by
  obtain ⟨x, hxn, hxm⟩ := h
  obtain ⟨h1, h2⟩ := hxn i
  obtain ⟨h3, h4⟩ := hxm i
  have h5 : ((m i - n i : ℤ) : ℝ) ≤ 1 := by push_cast; linarith
  have h6 : (-1 : ℝ) ≤ ((m i - n i : ℤ) : ℝ) := by push_cast; linarith
  exact abs_le.2 ⟨by exact_mod_cast h6, by exact_mod_cast h5⟩

/-- **The cubes met by a preconnected set are touch-connected**: if every cube of `F` meets `Γ`
and the cubes of `F` cover `Γ`, then `F` is connected in the cube touch graph. Otherwise the
cubes reachable from one of them and the others would split `Γ` into two disjoint closed sets. -/
theorem connected_induce_cubeTouchGraph_of_isPreconnected {Γ : Set (EuclideanSpace ℝ ι)}
    (hΓ : IsPreconnected Γ) {F : Finset (ι → ℤ)} (hF : F.Nonempty)
    (hmeet : ∀ n ∈ F, (unitCube n ∩ Γ).Nonempty) (hcov : Γ ⊆ ⋃ n ∈ F, unitCube n) :
    ((cubeTouchGraph ι ℤ).induce (F : Set (ι → ℤ))).Connected := by
  classical
  obtain ⟨n₀, hn₀⟩ := hF
  set H := (cubeTouchGraph ι ℤ).induce (F : Set (ι → ℤ))
  set A := F.filter fun n => ∃ h : n ∈ F, H.Reachable ⟨n₀, hn₀⟩ ⟨n, h⟩ with hA
  have hall : ∀ n (hn : n ∈ F), H.Reachable ⟨n₀, hn₀⟩ ⟨n, hn⟩ := by
    by_contra hcon
    obtain ⟨b, hbF, hb⟩ : ∃ b, ∃ hb : b ∈ F, ¬ H.Reachable ⟨n₀, hn₀⟩ ⟨b, hb⟩ := by
      simpa only [not_forall] using hcon
    have hbA : b ∉ A := fun h => by
      obtain ⟨-, h', hr⟩ := Finset.mem_filter.1 h
      exact hb hr
    have hU : IsClosed (⋃ n ∈ A, unitCube n) :=
      isClosed_biUnion_finset fun n _ => isClosed_unitCube n
    have hW : IsClosed (⋃ n ∈ F \ A, unitCube n) :=
      isClosed_biUnion_finset fun n _ => isClosed_unitCube n
    have hsub : Γ ⊆ (⋃ n ∈ A, unitCube n) ∪ ⋃ n ∈ F \ A, unitCube n := fun p hp => by
      obtain ⟨n, hnF, hpn⟩ := mem_iUnion₂.1 (hcov hp)
      by_cases hnA : n ∈ A
      · exact Or.inl (mem_iUnion₂.2 ⟨n, hnA, hpn⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨n, Finset.mem_sdiff.2 ⟨hnF, hnA⟩, hpn⟩)
    have hUW : ∀ p, p ∈ ⋃ n ∈ A, unitCube n → p ∉ ⋃ n ∈ F \ A, unitCube n := by
      intro p hpU hpW
      obtain ⟨a, haA, hpa⟩ := mem_iUnion₂.1 hpU
      obtain ⟨c, hcFA, hpc⟩ := mem_iUnion₂.1 hpW
      obtain ⟨hcF, hcA⟩ := Finset.mem_sdiff.1 hcFA
      obtain ⟨-, ha, hreach⟩ := Finset.mem_filter.1 haA
      refine hcA (Finset.mem_filter.2 ⟨hcF, hcF, hreach.trans ?_⟩)
      by_cases hac : a = c
      · subst hac
        exact Reachable.refl _
      · exact Adj.reachable (induce_adj.2 (cubeTouchGraph_adj_of_abs_sub_le hac
          (abs_sub_le_one_of_unitCube_inter_nonempty ⟨p, hpa, hpc⟩)))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hΓ _ _ hU hW hsub
        (Set.subset_empty_iff.1 fun p hp => hUW p hp.2.1 hp.2.2) with h | h
    · obtain ⟨p, hpb, hpΓ⟩ := hmeet b hbF
      exact hUW p (h hpΓ) (mem_iUnion₂.2 ⟨b, Finset.mem_sdiff.2 ⟨hbF, hbA⟩, hpb⟩)
    · obtain ⟨p, hpn, hpΓ⟩ := hmeet n₀ hn₀
      exact hUW p (mem_iUnion₂.2 ⟨n₀, Finset.mem_filter.2 ⟨hn₀, hn₀, Reachable.refl _⟩, hpn⟩)
        (h hpΓ)
  exact (connected_iff _).2 ⟨fun u v => (hall u u.2).symm.trans (hall v v.2), ⟨⟨n₀, hn₀⟩⟩⟩

variable [Fintype ι]

/-- **The cubes met by a network**: a connected network `Γ = ⋃ e ∈ T, [e.1, e.2]` meets finitely
many cubes of `ℤ^ι`. They form a touch-connected set `F` with `#F ≤ 3ᵈ (∑ |e| + 1)`
(`card_le_three_pow_mul_hausdorffMeasure_add_one`). -/
theorem exists_connected_cubes_of_network
    {T : Finset (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hT : IsConnected (⋃ e ∈ T, segment ℝ e.1 e.2)) :
    ∃ F : Finset (ι → ℤ), ((cubeTouchGraph ι ℤ).induce (F : Set (ι → ℤ))).Connected ∧
      (∀ n, (unitCube n ∩ ⋃ e ∈ T, segment ℝ e.1 e.2).Nonempty → n ∈ F) ∧
      (F.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (∑ e ∈ T, edist e.1 e.2 + 1) := by
  classical
  set Γ := ⋃ e ∈ T, segment ℝ e.1 e.2 with hΓ
  have hcomp : IsCompact Γ := T.isCompact_biUnion fun e _ => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨r, hr⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ ι)).1 hcomp.isBounded
  have hΓr : Γ ⊆ closedBall 0 (max r 0) :=
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hfinite : {n : ι → ℤ | (unitCube n ∩ Γ).Nonempty}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈(2 * max r 0 + 2) ^ Fintype.card ι⌉₊ + 1)
    have h := card_le_of_unitCube_inter_closedBall (x := 0) (le_max_right r 0) (A := t)
      fun n hn => by
        obtain ⟨p, hpn, hpΓ⟩ := ht hn
        exact ⟨p, hpn, hΓr hpΓ⟩
    rw [htc] at h
    push_cast at h
    linarith [Nat.le_ceil ((2 * max r 0 + 2) ^ Fintype.card ι)]
  have hmemF : ∀ n, n ∈ hfinite.toFinset ↔ (unitCube n ∩ Γ).Nonempty := fun n =>
    Set.Finite.mem_toFinset hfinite
  have hfloor : ∀ p : EuclideanSpace ℝ ι, p ∈ unitCube (fun i => ⌊p i⌋) := fun p i =>
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine ⟨hfinite.toFinset, ?_, fun n hn => (hmemF n).2 hn, ?_⟩
  · obtain ⟨p, hp⟩ := hT.nonempty
    exact connected_induce_cubeTouchGraph_of_isPreconnected hT.isPreconnected
      ⟨_, (hmemF _).2 ⟨p, hfloor p, hp⟩⟩ (fun n hn => (hmemF n).1 hn) fun q hq =>
        mem_iUnion₂.2 ⟨_, (hmemF _).2 ⟨q, hfloor q, hq⟩, hfloor q⟩
  · exact (card_le_three_pow_mul_hausdorffMeasure_add_one hT.isPreconnected _
      fun n hn => (hmemF n).1 hn).trans (by gcongr; exact hausdorffMeasure_biUnion_segment_le T)

/-! ### The relative size -/

/-- **The relative tree length** of a set `X` of cubes of the torus `(ℤ/N)^ι` with respect to a
set `R` of cubes (CMP 122 (1989) 355, (1.67), `d_{k,Z}` in cube units): the least length of a
tree in the cubes of a lift of `X` meeting the cubes of `X` outside `R`. -/
noncomputable def torusTreeLengthRel (N : ℕ) (X R : Finset (ι → ZMod N)) : ℝ≥0∞ :=
  ⨅ (Z : Finset (ι → ℤ)) (_ : Z.image (fun n i => (n i : ZMod N)) = X),
    treeLength (⋃ n ∈ Z, unitCube n)
      (unitCube '' (Z.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R : Finset (ι → ℤ)))

/-- **The relative tree length is at most the tree length.** -/
theorem torusTreeLengthRel_le (X R : Finset (ι → ZMod N)) :
    torusTreeLengthRel N X R ≤ torusTreeLength N X :=
  iInf₂_mono fun _ _ ↦ treeLength_mono (Set.image_mono (by
    rw [Finset.coe_filter]
    exact fun n hn ↦ hn.1))

/-- **The relative tree length is antitone in the regions.** -/
theorem torusTreeLengthRel_anti (X : Finset (ι → ZMod N)) {R R' : Finset (ι → ZMod N)}
    (hR : R ⊆ R') : torusTreeLengthRel N X R' ≤ torusTreeLengthRel N X R :=
  iInf₂_mono fun _ _ ↦ treeLength_mono (Set.image_mono (by
    rw [Finset.coe_filter, Finset.coe_filter]
    exact fun n hn ↦ ⟨hn.1, fun h ↦ hn.2 (hR h)⟩))

/-- **Away from the regions the relative tree length is the tree length.** -/
theorem torusTreeLengthRel_of_disjoint {X R : Finset (ι → ZMod N)} (h : Disjoint X R) :
    torusTreeLengthRel N X R = torusTreeLength N X := by
  refine le_antisymm (torusTreeLengthRel_le X R) (iInf₂_mono fun Z hZ ↦ ?_)
  have hf : Z.filter (fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R) = Z :=
    Finset.filter_true_of_mem fun n hn ↦ Finset.disjoint_left.1 h
      (hZ ▸ Finset.mem_image_of_mem _ hn)
  rw [hf]

/-- The relative tree length with no region is the tree length. -/
theorem torusTreeLengthRel_empty (X : Finset (ι → ZMod N)) :
    torusTreeLengthRel N X ∅ = torusTreeLength N X :=
  torusTreeLengthRel_of_disjoint (Finset.disjoint_empty_right X)

/-- **The relative volume bound**: `#(X \ R) ≤ 3ᵈ (d_rel(X) + 1)`. Over a lift, the cubes of
`X \ R` are the reductions of the cubes outside `R`, which the tree meets. -/
theorem card_sdiff_le_three_pow_mul_torusTreeLengthRel_add_one (X R : Finset (ι → ZMod N)) :
    ((X \ R).card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (torusTreeLengthRel N X R + 1) := by
  have h3 : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3' : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  simp only [torusTreeLengthRel, ENNReal.iInf_add, ENNReal.mul_iInf_of_ne h3 h3']
  refine le_iInf₂ fun Z hZ => ?_
  have hsub : X \ R ⊆ (Z.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R).image
      (fun n i => (n i : ZMod N)) := by
    intro y hy
    obtain ⟨hyX, hyR⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (hZ ▸ hyX)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hn, hyR⟩)
  calc ((X \ R).card : ℝ≥0∞)
      ≤ (Z.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R).card := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ _ := card_le_three_pow_mul_treeLength_add_one _ _

/-! ### Composition of relative sizes -/

/-- A lift of `X` bounds its relative tree length. -/
theorem torusTreeLengthRel_le_treeLength {X R : Finset (ι → ZMod N)} {Z : Finset (ι → ℤ)}
    (hZ : Z.image (fun n i => (n i : ZMod N)) = X) :
    torusTreeLengthRel N X R ≤ treeLength (⋃ n ∈ Z, unitCube n)
      (unitCube '' (Z.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R : Finset (ι → ℤ))) :=
  iInf₂_le Z hZ

/-- A lower bound `b ≤ d + c`, valid for the relative tree length `d` of every lift of `X`, holds
for the relative tree length of `X`. -/
theorem le_torusTreeLengthRel_add {X R : Finset (ι → ZMod N)} {b c : ℝ≥0∞}
    (h : ∀ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X →
      b ≤ treeLength (⋃ n ∈ Z, unitCube n)
        (unitCube '' (Z.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R : Finset (ι → ℤ))) + c) :
    b ≤ torusTreeLengthRel N X R + c := by
  simp only [torusTreeLengthRel, ENNReal.iInf_add]
  exact le_iInf₂ h

section Composition

variable [DecidableEq ι]

/-- **Joining two sets through cubes outside the regions** (CMP 116 (2.27) for the relative size):
if `y ∈ A \ R` and `z ∈ B \ R` are equal or share a wall, then
`d_rel(A ∪ B) ≤ d_rel(A) + d_rel(B) + a` for every `a ≥ √(d + 3)`. The trees of lifts of `A` and
`B` meet the lifted cubes of `y` and `z`, which a period translate brings within one wall. If `y`
or `z` were in `R` the trees need not reach them, and the bound fails (two arms on opposite
sides of a region). -/
theorem torusTreeLengthRel_union_le {A B R : Finset (ι → ZMod N)} {y z : ι → ZMod N}
    (hy : y ∈ A \ R) (hz : z ∈ B \ R) (hyz : y = z ∨ (cubeWallGraph ι (ZMod N)).Adj y z)
    {a : ℝ≥0∞} (ha : ENNReal.ofReal √(Fintype.card ι + 3) ≤ a) :
    torusTreeLengthRel N (A ∪ B) R ≤
      torusTreeLengthRel N A R + torusTreeLengthRel N B R + a := by
  rw [add_right_comm, add_comm]
  refine le_torusTreeLengthRel_add fun ZB hZB => ?_
  rw [add_comm, add_assoc]
  refine le_torusTreeLengthRel_add fun ZA hZA => ?_
  obtain ⟨y', hy'A, hy'⟩ := Finset.mem_image.1 (hZA ▸ (Finset.mem_sdiff.1 hy).1)
  obtain ⟨z', hz'B, hz'⟩ := Finset.mem_image.1 (hZB ▸ (Finset.mem_sdiff.1 hz).1)
  obtain ⟨t, ht, hsum⟩ := exists_period_sum_abs_sub_le_one hyz hy' hz'
  have hπt : ∀ n : ι → ℤ, (fun i => ((n + t) i : ZMod N)) = fun i => (n i : ZMod N) :=
    fun n => funext fun i => by
      have := congrFun ht i
      simp only [Pi.zero_apply] at this
      simp [this]
  have hproj : (ZA ∪ ZB.image (· + t)).image (fun n i => (n i : ZMod N)) = A ∪ B := by
    rw [Finset.image_union, image_image_add_of_intCast_eq_zero ZB ht, hZA, hZB]
  have hfilt : (ZB.image (· + t)).filter (fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R) =
      (ZB.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R).image (· + t) := by
    rw [Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun n _ => by rw [hπt n]
  have hjoin := treeLength_union_le (S₁ := ⋃ n ∈ ZA, unitCube n)
    (S₂ := ⋃ n ∈ ZB.image (· + t), unitCube n)
    (𝒬₁ := unitCube '' ↑(ZA.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R))
    (𝒬₂ := unitCube '' ↑((ZB.image (· + t)).filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R))
    (a := a)
    (mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨hy'A, by rw [hy']; exact (Finset.mem_sdiff.1 hy).2⟩)))
    (mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem (· + t) hz'B, by
        rw [hπt, hz']; exact (Finset.mem_sdiff.1 hz).2⟩)))
    fun p hp q hq => by
      obtain ⟨h₁, h₂⟩ := segment_subset_unitCube_union_and_edist_le hsum hp hq
      exact ⟨h₁.trans (union_subset_union (Finset.subset_set_biUnion_of_mem hy'A)
        (Finset.subset_set_biUnion_of_mem (Finset.mem_image_of_mem (· + t) hz'B))), h₂.trans ha⟩
  have htrans : treeLength (⋃ n ∈ ZB.image (· + t), unitCube n)
      (unitCube '' ↑((ZB.image (· + t)).filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R)) ≤
      treeLength (⋃ n ∈ ZB, unitCube n)
        (unitCube '' ↑(ZB.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R)) := by
    rw [hfilt]
    set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (t i : ℝ))
    have hS : (⋃ n ∈ ZB.image (· + t), unitCube n) = (v + ·) '' ⋃ n ∈ ZB, unitCube n := by
      rw [image_iUnion₂, Finset.set_biUnion_finset_image]
      exact iUnion₂_congr fun n _ => (image_add_unitCube n t).symm
    have h𝒬 : unitCube '' ↑((ZB.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R).image (· + t)) =
        ((v + ·) '' ·) '' (unitCube '' ↑(ZB.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R)) := by
      rw [Finset.coe_image, image_image, image_image]
      exact image_congr fun n _ => (image_add_unitCube n t).symm
    rw [hS, h𝒬]
    have h := treeLength_image_le (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ ι) v).toAffineMap
      one_ne_zero (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ ι) v).lipschitz
      (S := ⋃ n ∈ ZB, unitCube n)
      (𝒬 := unitCube '' ↑(ZB.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R))
    simpa [vadd_eq_add] using h
  calc torusTreeLengthRel N (A ∪ B) R
      ≤ treeLength (⋃ n ∈ ZA ∪ ZB.image (· + t), unitCube n)
          (unitCube '' ↑((ZA ∪ ZB.image (· + t)).filter
            fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R)) :=
        torusTreeLengthRel_le_treeLength hproj
    _ ≤ treeLength (⋃ n ∈ ZA, unitCube n)
          (unitCube '' ↑(ZA.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R)) +
        treeLength (⋃ n ∈ ZB.image (· + t), unitCube n)
          (unitCube '' ↑((ZB.image (· + t)).filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R)) +
        a := by
        rw [Finset.set_biUnion_union, Finset.filter_union, Finset.coe_union, image_union]
        exact hjoin
    _ ≤ treeLength (⋃ n ∈ ZA, unitCube n)
          (unitCube '' ↑(ZA.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R)) +
        treeLength (⋃ n ∈ ZB, unitCube n)
          (unitCube '' ↑(ZB.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R)) + a := by
        gcongr
    _ = _ := by ring

/-- **Composition of relative sizes** (CMP 116 (2.27) for `d_{k,Z}`, CMP 122 (1.97)–(1.99)):
let the sets `Y ∈ D` of torus cubes be connected through their cubes outside the
regions, i.e. the graph joining `Y ≠ Y'` when some `y ∈ Y \ R` and `y' ∈ Y' \ R` are equal or
share a wall is connected on `D`. Then `d_rel(⋃ D) + a ≤ ∑_{Y ∈ D} (d_rel(Y) + a)` for every
`a ≥ √(d + 3)`: the sets are joined one at a time (`torusTreeLengthRel_union_le`). -/
theorem torusTreeLengthRel_biUnion_add_le {R : Finset (ι → ZMod N)}
    {D : Finset (Finset (ι → ZMod N))}
    (hD : ((SimpleGraph.fromRel fun Y Y' : Finset (ι → ZMod N) => ∃ y ∈ Y \ R, ∃ y' ∈ Y' \ R,
      y = y' ∨ (cubeWallGraph ι (ZMod N)).Adj y y').induce
        (D : Set (Finset (ι → ZMod N)))).Connected)
    {a : ℝ≥0∞} (ha : ENNReal.ofReal √(Fintype.card ι + 3) ≤ a) :
    torusTreeLengthRel N (D.biUnion id) R + a ≤ ∑ Y ∈ D, (torusTreeLengthRel N Y R + a) := by
  classical
  set H := SimpleGraph.fromRel fun Y Y' : Finset (ι → ZMod N) => ∃ y ∈ Y \ R, ∃ y' ∈ Y' \ R,
    y = y' ∨ (cubeWallGraph ι (ZMod N)).Adj y y'
  suffices key : ∀ s : Finset (Finset (ι → ZMod N)), (H.induce (s : Set _)).Connected →
      torusTreeLengthRel N (s.biUnion id) R + a ≤ ∑ Y ∈ s, (torusTreeLengthRel N Y R + a) from
    key D hD
  intro s hs
  induction s using Finset.strongInduction with
  | H s ih =>
  obtain ⟨⟨Y₀, hY₀⟩⟩ := hs.nonempty
  rcases le_or_gt s.card 1 with hs₁ | hs₁
  · obtain rfl : s = {Y₀} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hY₀, fun Z hZ => Finset.card_le_one.1 hs₁ Z hZ Y₀ hY₀⟩
    simp
  obtain ⟨k, hk, j, hj, hjk, hconn⟩ := hs.exists_adj_connected_induce_erase hs₁
  have ih' := ih (s.erase k) (Finset.erase_ssubset hk) hconn
  obtain ⟨y, hy, z, hz, hyz⟩ : ∃ y ∈ (s.erase k).biUnion id \ R, ∃ z ∈ k \ R,
      y = z ∨ (cubeWallGraph ι (ZMod N)).Adj y z := by
    have hjsub : j \ R ⊆ (s.erase k).biUnion id \ R :=
      Finset.sdiff_subset_sdiff (Finset.subset_biUnion_of_mem id hj) le_rfl
    obtain ⟨-, ⟨y, hy, z, hz, hyz⟩ | ⟨z, hz, y, hy, hzy⟩⟩ := (fromRel_adj _ _ _).1 hjk
    · exact ⟨y, hjsub hy, z, hz, hyz⟩
    · refine ⟨y, hjsub hy, z, hz, ?_⟩
      rcases hzy with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm
  have hsk : s.biUnion id = (s.erase k).biUnion id ∪ k := by
    conv_lhs => rw [← Finset.insert_erase hk, Finset.biUnion_insert]
    exact Finset.union_comm _ _
  rw [hsk, ← Finset.sum_erase_add _ _ hk]
  calc torusTreeLengthRel N ((s.erase k).biUnion id ∪ k) R + a
      ≤ torusTreeLengthRel N ((s.erase k).biUnion id) R + torusTreeLengthRel N k R + a + a := by
        gcongr
        exact torusTreeLengthRel_union_le hy hz hyz ha
    _ = (torusTreeLengthRel N ((s.erase k).biUnion id) R + a) +
          (torusTreeLengthRel N k R + a) := by ring
    _ ≤ _ := by gcongr

end Composition

/-- **A touch-connected cover of the cubes outside the regions**: if `d_rel(X) < ℓ` and
`x ∈ X \ R`, there is a touch-connected set `C ∋ x` of torus cubes with `X \ R ⊆ C` and
`#C ≤ 3ᵈ (ℓ + 1)`: the reductions of the cubes met by a tree of length `< ℓ` in a lift. -/
theorem exists_connected_cover_of_torusTreeLengthRel_lt {X R : Finset (ι → ZMod N)}
    {ℓ : ℝ≥0∞} (h : torusTreeLengthRel N X R < ℓ) {x : ι → ZMod N} (hx : x ∈ X \ R) :
    ∃ C : Finset (ι → ZMod N), x ∈ C ∧
      ((cubeTouchGraph ι (ZMod N)).induce (C : Set (ι → ZMod N))).Connected ∧ X \ R ⊆ C ∧
      (C.card : ℝ≥0∞) ≤ 3 ^ Fintype.card ι * (ℓ + 1) := by
  obtain ⟨Z, hZ, hZℓ⟩ : ∃ Z : Finset (ι → ℤ), Z.image (fun n i => (n i : ZMod N)) = X ∧
      treeLength (⋃ n ∈ Z, unitCube n)
        (unitCube '' (Z.filter fun n ↦ (fun i ↦ (n i : ZMod N)) ∉ R : Finset (ι → ℤ))) < ℓ := by
    simpa only [torusTreeLengthRel, iInf_lt_iff, exists_prop] using h
  obtain ⟨T, ⟨hTc, -, hTQ⟩, hTℓ⟩ := by
    simpa only [treeLength, iInf_lt_iff, exists_prop] using hZℓ
  obtain ⟨F, hFc, hFmem, hFcard⟩ := exists_connected_cubes_of_network hTc
  have hsub : X \ R ⊆ F.image fun n i => (n i : ZMod N) := by
    intro y hy
    obtain ⟨hyX, hyR⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨n, hnZ, rfl⟩ := Finset.mem_image.1 (hZ ▸ hyX)
    refine Finset.mem_image_of_mem _ (hFmem n ?_)
    exact hTQ (unitCube n)
      (mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hnZ, hyR⟩)))
  refine ⟨_, hsub hx, ?_, hsub, ?_⟩
  · rw [Finset.coe_image]
    exact hFc.induce_image_of_forall_adj fun _ _ _ _ h => intCast_eq_or_cubeTouchGraph_adj h
  · calc ((F.image fun n i => (n i : ZMod N)).card : ℝ≥0∞) ≤ F.card := by
          exact_mod_cast Finset.card_image_le
      _ ≤ 3 ^ Fintype.card ι * (∑ e ∈ T, edist e.1 e.2 + 1) := hFcard
      _ ≤ 3 ^ Fintype.card ι * (ℓ + 1) := by gcongr

/-- **The count through a cube outside the regions** (the domain count of CMP 122 (1.97)–(1.98)
for the relative size): let the sets `X ∈ 𝒮` of torus cubes have finite relative size, contain a
cube `x ∉ R`, and be determined by their parts `X \ R` outside the regions. For
`κ ≥ κ_d = 2·3ᵈ (2 log (2·3ᵈ) + 1 + log 2)`,
`∑_{X ∈ 𝒮} e^{-κ d_rel(X)} ≤ 2^{2·3ᵈ} e^{2·3ᵈ (2 log (2·3ᵈ) + 1)} / ((2·3ᵈ)² (e - 1))`. -/
theorem sum_exp_neg_mul_torusTreeLengthRel_le {R : Finset (ι → ZMod N)}
    {𝒮 : Finset (Finset (ι → ZMod N))} (hinj : Set.InjOn (· \ R) 𝒮) {x : ι → ZMod N}
    (hx : ∀ X ∈ 𝒮, x ∈ X \ R) (hfin : ∀ X ∈ 𝒮, torusTreeLengthRel N X R ≠ ⊤) {κ : ℝ}
    (hκ : 2 * 3 ^ Fintype.card ι * (2 * Real.log (2 * 3 ^ Fintype.card ι) + 1 + Real.log 2) ≤
      κ) :
    ∑ X ∈ 𝒮, Real.exp (-κ * (torusTreeLengthRel N X R).toReal) ≤
      Real.exp (2 * 3 ^ Fintype.card ι * Real.log 2) *
        (Real.exp (2 * 3 ^ Fintype.card ι * (2 * Real.log (2 * 3 ^ Fintype.card ι) + 1)) /
          ((2 * 3 ^ Fintype.card ι) ^ 2 * (Real.exp 1 - 1))) := by
  classical
  have h := sum_exp_neg_mul_le_of_forall_subset_connected (G := cubeTouchGraph ι (ZMod N))
    (Δ := 2 * 3 ^ Fintype.card ι) (Nat.one_le_iff_ne_zero.2 (by positivity))
    (fun v => degree_cubeTouchGraph_le v) x 𝒮
    (· \ R) hinj (fun X => (torusTreeLengthRel N X R).toReal) (c := 2 * 3 ^ Fintype.card ι)
    (by positivity) (fun X _ => ENNReal.toReal_nonneg) (fun X hX => ?_) (κ := κ)
    (by push_cast; exact hκ)
  · push_cast at h
    exact h
  obtain ⟨C, hxC, hC, hsub, hcard⟩ := exists_connected_cover_of_torusTreeLengthRel_lt
    (ENNReal.lt_add_right (hfin X hX) one_ne_zero) (hx X hX)
  refine ⟨C, hxC, hC, hsub, ?_⟩
  have hne : 3 ^ Fintype.card ι * (torusTreeLengthRel N X R + 1 + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hfin X hX, ENNReal.one_ne_top⟩,
        ENNReal.one_ne_top⟩)
  have h' := ENNReal.toReal_mono hne hcard
  rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_add
    (ENNReal.add_ne_top.2 ⟨hfin X hX, ENNReal.one_ne_top⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add (hfin X hX) ENNReal.one_ne_top] at h'
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h'
  have h0 : 0 ≤ (torusTreeLengthRel N X R).toReal := ENNReal.toReal_nonneg
  have h3 : (1 : ℝ) ≤ 3 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  nlinarith

/-- **The count through a region** (CMP 122 (1.94), `O(1) M^{-d+1} |∂Y_i|`): if every set of
`𝒮` meets a set `𝒜` of cubes outside `R`, the sets having finite relative size and being
determined by their parts outside `R`, then for `κ ≥ κ_d`
`∑_{X ∈ 𝒮} e^{-κ d_rel(X)} ≤ #𝒜 K_d`, a union bound over `𝒜` of
`sum_exp_neg_mul_torusTreeLengthRel_le`. -/
theorem sum_exp_neg_mul_torusTreeLengthRel_le_card_mul {R 𝒜 : Finset (ι → ZMod N)}
    (h𝒜 : Disjoint 𝒜 R) {𝒮 : Finset (Finset (ι → ZMod N))} (hinj : Set.InjOn (· \ R) 𝒮)
    (hmeet : ∀ X ∈ 𝒮, ∃ a ∈ 𝒜, a ∈ X) (hfin : ∀ X ∈ 𝒮, torusTreeLengthRel N X R ≠ ⊤)
    {κ : ℝ}
    (hκ : 2 * 3 ^ Fintype.card ι * (2 * Real.log (2 * 3 ^ Fintype.card ι) + 1 + Real.log 2) ≤
      κ) :
    ∑ X ∈ 𝒮, Real.exp (-κ * (torusTreeLengthRel N X R).toReal) ≤
      𝒜.card * (Real.exp (2 * 3 ^ Fintype.card ι * Real.log 2) *
        (Real.exp (2 * 3 ^ Fintype.card ι * (2 * Real.log (2 * 3 ^ Fintype.card ι) + 1)) /
          ((2 * 3 ^ Fintype.card ι) ^ 2 * (Real.exp 1 - 1)))) := by
  have h := Finset.sum_exp_neg_mul_le_card_mul (𝒴 := 𝒮) (𝒜 := 𝒜)
    (σ := fun X => (torusTreeLengthRel N X R).toReal) (κ₁ := κ) (κ₂ := 0) (L₀ := 0) le_rfl
    (fun X _ => ENNReal.toReal_nonneg) hmeet fun a ha =>
      sum_exp_neg_mul_torusTreeLengthRel_le (hinj.mono fun X hX => (Finset.mem_filter.1 hX).1)
        (fun X hX => Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hX).2,
          Finset.disjoint_left.1 h𝒜 ha⟩) (fun X hX => hfin X (Finset.mem_filter.1 hX).1) hκ
  simpa only [add_zero, mul_zero, Real.exp_zero, mul_one, neg_zero] using h

end EuclideanSpace
