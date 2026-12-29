/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.BorelSpace.FiberInf
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.Polish.Graph

/-!
# The mean in a Lie subalgebra is a Borel function

T. Bałaban, CMP 109 (1987), (0.10): the mean `M({U_j})` (`NormedSpace.lieExpMean 𝔤`) of a finite
family in a proper complete normed algebra `A` (the complex matrices), `𝔤` a closed submodule.

* `NormedSpace.isSigmaCompact_setOf_isLieExpBarycenter`: the pairs `(U, V)` with `V` a barycenter
  in `𝔤` within `r` form a σ-compact set, the image under `(X, V) ↦ (exp (X j) V, V)` of the
  exponents of norm `≤ r - 1/(k+1)`, `k : ℕ`; so do the pairs with a second barycenter
  (`NormedSpace.isSigmaCompact_setOf_isLieExpBarycenter_ne`).
* `NormedSpace.measurableSet_setOf_isLieExpBarycenter_unique`: the pairs with `V` the only
  barycenter within `r` form a Borel set (the difference of the two).
* `NormedSpace.lieExpMeanDomain_eq_iUnion`: the domain of the mean is the union over rational
  radii of the projections of those sets; `NormedSpace.measurableSet_lieExpMeanDomain`.
* `NormedSpace.measurable_lieExpMean`: **the mean is Borel**. Its graph is the union of those
  sets and of the complement of the domain times `{1}`, the first projection is injective on the
  union (`NormedSpace.IsLieExpBarycenter.eq_of_unique`), and a function with Borel graph between
  standard Borel spaces is Borel (`measurable_of_measurableSet_graph`, Lusin–Souslin).

No smallness and no continuity of the mean are used.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace NormedSpace

variable {𝕂 A ι R : Type*} [RCLike 𝕂] [Fintype ι] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CompleteSpace A] [Semiring R] [Module R A] {𝔤 : Submodule R A}

omit [RCLike 𝕂] [NormedAlgebra 𝕂 A] [CompleteSpace A] in
/-- **The exponents of norm at most `s` with zero sum form a closed set** for `𝔤` closed. -/
theorem isClosed_setOf_mem_norm_le_sum_eq_zero (h𝔤 : IsClosed (𝔤 : Set A)) (s : ℝ) :
    IsClosed {X : ι → A | (∀ j, X j ∈ 𝔤) ∧ (∀ j, ‖X j‖ ≤ s) ∧ ∑ j, X j = 0} := by
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun j ↦ h𝔤.preimage (continuous_apply j)).inter
    ((isClosed_iInter fun j ↦ isClosed_le (continuous_apply j).norm continuous_const).inter ?_)
  exact isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const

omit [Fintype ι] [RCLike 𝕂] [NormedAlgebra 𝕂 A] [CompleteSpace A] in
/-- A finite family of reals below `r` is below `r - 1/(k+1)` for all large `k`. -/
theorem eventually_forall_norm_le_sub_one_div [Finite ι] {X : ι → A} {r : ℝ} (hX : ∀ j, ‖X j‖ < r) :
    ∀ᶠ k : ℕ in atTop, ∀ j, ‖X j‖ ≤ r - 1 / ((k : ℝ) + 1) :=
  eventually_all.2 fun j ↦
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub_pos.2 (hX j)))).mono
      fun _ hk ↦ by linarith

variable [ProperSpace A]

variable (𝕂) in
include 𝕂 in
/-- **The barycenters in `𝔤` within `r` form a σ-compact set of pairs** `(U, V)`. -/
theorem isSigmaCompact_setOf_isLieExpBarycenter (h𝔤 : IsClosed (𝔤 : Set A)) (r : ℝ) :
    IsSigmaCompact {p : (ι → A) × A | IsLieExpBarycenter 𝔤 r p.1 p.2} := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  set C := fun k : ℕ ↦ Prod.fst ⁻¹' {X : ι → A | (∀ j, X j ∈ 𝔤) ∧
    (∀ j, ‖X j‖ ≤ r - 1 / ((k : ℝ) + 1)) ∧ ∑ j, X j = 0}
  set Θ : (ι → A) × A → (ι → A) × A := fun p ↦ (fun j ↦ exp (p.1 j) * p.2, p.2)
  have hΘ : Continuous Θ := by fun_prop
  have h : {p : (ι → A) × A | IsLieExpBarycenter 𝔤 r p.1 p.2} = ⋃ k, Θ '' C k := by
    ext ⟨U, V⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, Θ, C, mem_preimage,
      Prod.mk.injEq]
    constructor
    · rintro ⟨X, hX𝔤, hX, hU, hs⟩
      obtain ⟨k, hk⟩ := (eventually_forall_norm_le_sub_one_div hX).exists
      exact ⟨k, X, V, ⟨hX𝔤, hk, hs⟩, funext fun j ↦ (hU j).symm, rfl⟩
    · rintro ⟨k, X, V', ⟨hX𝔤, hk, hs⟩, hU, rfl⟩
      have hpos : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
      exact ⟨X, hX𝔤, fun j ↦ (hk j).trans_lt (by linarith), fun j ↦ (congrFun hU j).symm, hs⟩
  rw [h]
  exact isSigmaCompact_iUnion _ fun k ↦ (isSigmaCompact_univ.of_isClosed_subset
    ((isClosed_setOf_mem_norm_le_sum_eq_zero h𝔤 _).preimage continuous_fst)
      (subset_univ _)).image hΘ

variable (𝕂) in
include 𝕂 in
/-- **The pairs with a second barycenter in `𝔤` within `r` form a σ-compact set.** -/
theorem isSigmaCompact_setOf_isLieExpBarycenter_ne (h𝔤 : IsClosed (𝔤 : Set A)) (r : ℝ) :
    IsSigmaCompact {p : (ι → A) × A | IsLieExpBarycenter 𝔤 r p.1 p.2 ∧
      ∃ W, W ≠ p.2 ∧ IsLieExpBarycenter 𝔤 r p.1 W} := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  set C := fun k : ℕ ↦ {X : ι → A | (∀ j, X j ∈ 𝔤) ∧
    (∀ j, ‖X j‖ ≤ r - 1 / ((k : ℝ) + 1)) ∧ ∑ j, X j = 0}
  set T := fun k m : ℕ ↦ {t : ((ι → A) × A) × ((ι → A) × A) | t.1.1 ∈ C k ∧ t.2.1 ∈ C k ∧
    1 / ((m : ℝ) + 1) ≤ ‖t.2.2 - t.1.2‖ ∧ ∀ j, exp (t.1.1 j) * t.1.2 = exp (t.2.1 j) * t.2.2}
  set Θ : ((ι → A) × A) × ((ι → A) × A) → (ι → A) × A :=
    fun t ↦ (fun j ↦ exp (t.1.1 j) * t.1.2, t.1.2)
  have hΘ : Continuous Θ := by fun_prop
  have hT (k m : ℕ) : IsClosed (T k m) := by
    have hC := isClosed_setOf_mem_norm_le_sum_eq_zero (ι := ι) h𝔤 (r - 1 / ((k : ℝ) + 1))
    simp only [T, ofPred_and, ofPred_forall]
    refine (hC.preimage (by fun_prop)).inter ((hC.preimage (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop))))
  have h : {p : (ι → A) × A | IsLieExpBarycenter 𝔤 r p.1 p.2 ∧
      ∃ W, W ≠ p.2 ∧ IsLieExpBarycenter 𝔤 r p.1 W} = ⋃ k, ⋃ m, Θ '' T k m := by
    ext ⟨U, V⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, Θ, T, C, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨X, hX𝔤, hX, hU, hs⟩, W, hW, ⟨Y, hY𝔤, hY, hUW, hsY⟩⟩
      obtain ⟨k, hk, hk'⟩ := ((eventually_forall_norm_le_sub_one_div hX).and
        (eventually_forall_norm_le_sub_one_div hY)).exists
      obtain ⟨m, hm⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 hW)))).exists
      exact ⟨k, m, X, V, Y, W, ⟨⟨hX𝔤, hk, hs⟩, ⟨hY𝔤, hk', hsY⟩, hm.le,
        fun j ↦ (hU j).symm.trans (hUW j)⟩, funext fun j ↦ (hU j).symm, rfl⟩
    · rintro ⟨k, m, X, V', Y, W, ⟨⟨hX𝔤, hk, hs⟩, ⟨hY𝔤, hk', hsY⟩, hm, hXY⟩, hU, rfl⟩
      have hpos : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
      have hmpos : 0 < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      refine ⟨⟨X, hX𝔤, fun j ↦ (hk j).trans_lt (by linarith), fun j ↦ (congrFun hU j).symm,
        hs⟩, W, fun h ↦ ?_, ⟨Y, hY𝔤, fun j ↦ (hk' j).trans_lt (by linarith),
          fun j ↦ (congrFun hU j).symm.trans (hXY j), hsY⟩⟩
      rw [h, sub_self, norm_zero] at hm
      linarith
  rw [h]
  exact isSigmaCompact_iUnion _ fun k ↦ isSigmaCompact_iUnion _ fun m ↦
    (isSigmaCompact_univ.of_isClosed_subset (hT k m) (subset_univ _)).image hΘ

variable [MeasurableSpace A] [BorelSpace A]

variable (𝕂) in
include 𝕂 in
/-- **The pairs `(U, V)` with `V` the only barycenter in `𝔤` within `r` form a Borel set.** -/
theorem measurableSet_setOf_isLieExpBarycenter_unique (h𝔤 : IsClosed (𝔤 : Set A)) (r : ℝ) :
    MeasurableSet {p : (ι → A) × A | IsLieExpBarycenter 𝔤 r p.1 p.2 ∧
      ∀ W, IsLieExpBarycenter 𝔤 r p.1 W → W = p.2} := by
  have h : {p : (ι → A) × A | IsLieExpBarycenter 𝔤 r p.1 p.2 ∧
      ∀ W, IsLieExpBarycenter 𝔤 r p.1 W → W = p.2} =
      {p : (ι → A) × A | IsLieExpBarycenter 𝔤 r p.1 p.2} \
        {p : (ι → A) × A | IsLieExpBarycenter 𝔤 r p.1 p.2 ∧
          ∃ W, W ≠ p.2 ∧ IsLieExpBarycenter 𝔤 r p.1 W} := by
    ext p
    simp only [mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨hB, hu⟩
      exact ⟨hB, fun ⟨_, W, hW, hW'⟩ ↦ hW (hu W hW')⟩
    · rintro ⟨hB, hn⟩
      exact ⟨hB, fun W hW ↦ by_contra fun h ↦ hn ⟨hB, W, h, hW⟩⟩
  rw [h]
  exact (isSigmaCompact_setOf_isLieExpBarycenter 𝕂 h𝔤 r).measurableSet.diff
    (isSigmaCompact_setOf_isLieExpBarycenter_ne 𝕂 h𝔤 r).measurableSet

omit [RCLike 𝕂] [NormedAlgebra 𝕂 A] [CompleteSpace A] [ProperSpace A] [MeasurableSpace A]
  [BorelSpace A] in
/-- **The domain of the mean is the union over rational radii** of the projections of the pairs
with a unique barycenter within the radius: a barycenter within `r` is one within a rational
`q < r` above the norms of its exponents, and the only one there. -/
theorem lieExpMeanDomain_eq_iUnion :
    lieExpMeanDomain 𝔤 = ⋃ q : ℚ, Prod.fst '' {p : (ι → A) × A |
      IsLieExpBarycenter 𝔤 q p.1 p.2 ∧ ∀ W, IsLieExpBarycenter 𝔤 q p.1 W → W = p.2} := by
  ext U
  simp only [mem_iUnion, mem_image, mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨r, V, ⟨X, hX𝔤, hX, hU, hs⟩, hu⟩
    obtain ⟨k, hk⟩ := (eventually_forall_norm_le_sub_one_div hX).exists
    have hpos : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self r hpos)
    exact ⟨q, V, ⟨X, hX𝔤, fun j ↦ (hk j).trans_lt hq₁, hU, hs⟩,
      fun W hW ↦ hu W (hW.mono hq₂.le)⟩
  · rintro ⟨q, V, h, hu⟩
    exact ⟨q, V, h, hu⟩

variable (𝕂) in
include 𝕂 in
/-- **The domain of the mean is a Borel set.** -/
theorem measurableSet_lieExpMeanDomain (h𝔤 : IsClosed (𝔤 : Set A)) :
    MeasurableSet (lieExpMeanDomain 𝔤 : Set (ι → A)) := by
  rw [lieExpMeanDomain_eq_iUnion]
  refine MeasurableSet.iUnion fun q ↦ ?_
  exact ((measurableSet_setOf_isLieExpBarycenter_unique 𝕂 h𝔤 q).exists_measurable_eq_of_injOn_fst
    fun p hp p' hp' h ↦ Prod.ext h (hp'.2 p.2 (h ▸ hp.1))).1

variable (𝕂) in
include 𝕂 in
/-- **The mean in `𝔤` is a Borel function** (CMP 109 (0.10)) of the family, on and off its
domain: its graph is the union over rational radii of the pairs with a unique barycenter within
the radius, and of the complement of the domain times `{1}`. -/
theorem measurable_lieExpMean (h𝔤 : IsClosed (𝔤 : Set A)) :
    Measurable (lieExpMean 𝔤 : (ι → A) → A) := by
  set G := fun q : ℚ ↦ {p : (ι → A) × A |
    IsLieExpBarycenter 𝔤 q p.1 p.2 ∧ ∀ W, IsLieExpBarycenter 𝔤 q p.1 W → W = p.2}
  have hgraph : {p : (ι → A) × A | p.2 = lieExpMean 𝔤 p.1} =
      (⋃ q, G q) ∪ (Prod.fst ⁻¹' (lieExpMeanDomain 𝔤)ᶜ ∩ Prod.snd ⁻¹' {1}) := by
    ext ⟨U, V⟩
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_singleton_iff, G]
    by_cases hD : U ∈ lieExpMeanDomain 𝔤
    · have hD' := hD
      rw [lieExpMeanDomain_eq_iUnion] at hD'
      simp only [mem_iUnion, mem_image, mem_ofPred_eq, Prod.exists, exists_and_right,
        exists_eq_right] at hD'
      obtain ⟨q, W, hW, hWu⟩ := hD'
      have hm : lieExpMean 𝔤 U = W := lieExpMean_eq_of_unique hW hWu
      simp only [hD, not_true_eq_false, false_and, or_false, hm]
      constructor
      · rintro rfl
        exact ⟨q, hW, hWu⟩
      · rintro ⟨q', h, hu⟩
        exact h.eq_of_unique hu hW hWu
    · have hm : lieExpMean 𝔤 U = 1 := by
        unfold lieExpMean
        simp only [hD, ↓reduceDIte]
      simp only [hD, not_false_eq_true, true_and, hm]
      constructor
      · exact Or.inr
      · rintro (⟨q, h, hu⟩ | h)
        · exact (hD ⟨q, V, h, hu⟩).elim
        · exact h
  refine measurable_of_measurableSet_graph ?_
  rw [hgraph]
  exact (MeasurableSet.iUnion fun q : ℚ ↦
    measurableSet_setOf_isLieExpBarycenter_unique 𝕂 h𝔤 q).union
      ((measurable_fst (measurableSet_lieExpMeanDomain 𝕂 h𝔤).compl).inter
        (measurable_snd (measurableSet_singleton 1)))

end NormedSpace
