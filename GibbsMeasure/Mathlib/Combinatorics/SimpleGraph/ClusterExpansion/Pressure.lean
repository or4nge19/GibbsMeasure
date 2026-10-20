/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Subadditive.Cubes
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Finite
public import GibbsMeasure.Mathlib.GroupTheory.Foelner
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Site shares, boundary terms and the pressure of a family of local terms

A cluster expansion writes the logarithm of the partition function of a finite volume `V` as a sum
`∑_{Y ⊆ V} Φ(Y)` of **local terms** `Φ : Finset S → E` (`E` a real Banach space, e.g. `ℂ`), as in
`SimpleGraph.sum_localClusterSum_eq_sum_infiniteLocalClusterSum`. This file extracts from such a
sum its bulk and its boundary part. It is the configuration-free form of Georgii's
estimate (15.25) and of the existence of the pressure (15.30), for a family of local terms that
is absolutely summable at every site, `∑_{Y ∋ x} ‖Φ(Y)‖ < ∞`.

* `Finset.sum_powerset_eq_sum_tsum_sub_sum_tsum`: **the site decomposition**: if `Φ(∅) = 0`,
  `∑_{Y ⊆ V} Φ(Y) = ∑_{x ∈ V} s(x) - ∑_{x ∈ V} ∑_{Y ∋ x, Y ⊄ V} |Y|⁻¹ Φ(Y)`, where
  `s(x) = ∑_{Y ∋ x} |Y|⁻¹ Φ(Y)` is the share of the site `x`;
  `Finset.norm_sum_powerset_sub_sum_tsum_le` bounds the boundary part by
  `∑_{x ∈ V} ∑_{Y ∋ x, Y ⊄ V} |Y|⁻¹ ‖Φ(Y)‖`.
* `SimpleGraph.norm_sum_powerset_sub_sum_tsum_le_outerBoundary`: **the boundary bound**: if
  `Φ(Y) ≠ 0` only for sets `Y` inducing a connected subgraph of a locally finite graph `G`, then
  `‖∑_{Y ⊆ V} Φ(Y) - ∑_{x ∈ V} s(x)‖ ≤ ∑_{z ∈ ∂V} ∑_{Y ∋ z} ‖Φ(Y)‖`, `∂V` the outer vertex
  boundary (`SimpleGraph.outerBoundary`): a connected set meeting `V` and its complement meets
  `∂V`. With a uniform rooted bound `∑_{Y ∋ z} ‖Φ(Y)‖ ≤ C` this is `≤ C · #∂V`.
* `Finset.tendsto_inv_card_smul_sum_powerset`: **the pressure**: for local terms on an additive
  group `S`, invariant under translations, `|F_i|⁻¹ ∑_{Y ⊆ F_i} Φ(Y) → ∑_{Y ∋ 0} |Y|⁻¹ Φ(Y)` along
  every net of finite sets `F_i` that is **van Hove** in the window form: for every finite window
  `D`, the sites `x ∈ F_i` with `x + D ⊄ F_i` are `o(|F_i|)`.
* `Finset.tendsto_card_filter_not_vadd_subset_div_card`: Følner nets of an abelian group
  (`|(g + F_i) ∆ F_i| / |F_i| → 0` for every `g`, the elementary form of Mathlib's
  `IsAddFoelner` for the counting measure, `isAddFoelner_count_iff`) are van Hove in this sense.
  Hence `Finset.tendsto_inv_card_smul_sum_powerset_of_isAddFoelner`.
* `Finset.tendsto_card_filter_not_vadd_subset_Icc_div_card`: boxes `∏ₖ [mₖ, nₖ]` of `ℤ^ι` all of
  whose sides tend to infinity are van Hove; hence `Finset.tendsto_inv_card_smul_sum_powerset_Icc`.
-/

@[expose] public section

noncomputable section

open Filter Finset Topology
open scoped Pointwise symmDiff

namespace Finset

variable {S E : Type*} [DecidableEq S] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Sums over the finite sets containing a site -/

theorem tsum_subtype_mem_eq_tsum_ite {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (x : S)
    (f : Finset S → M) :
    ∑' Y : {Y : Finset S // x ∈ Y}, f Y = ∑' Y : Finset S, if x ∈ Y then f Y else 0 :=
  (_root_.tsum_subtype {Y : Finset S | x ∈ Y} f).trans (tsum_congr fun Y => by
    simp [Set.indicator_apply])

theorem summable_subtype_mem_iff {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (x : S)
    (f : Finset S → M) :
    (Summable fun Y : {Y : Finset S // x ∈ Y} => f Y) ↔
      Summable fun Y : Finset S => if x ∈ Y then f Y else 0 := by
  refine (summable_subtype_iff_indicator (s := {Y : Finset S | x ∈ Y}) (f := f)).trans ?_
  exact summable_congr fun Y => by simp [Set.indicator_apply]

omit [DecidableEq S] in
theorem norm_inv_card_smul_le {x : S} {Y : Finset S} (hx : x ∈ Y) (v : E) :
    ‖(#Y : ℝ)⁻¹ • v‖ ≤ ‖v‖ := by
  rw [norm_smul, norm_inv, Real.norm_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast card_pos.2 ⟨x, hx⟩))

omit [DecidableEq S] in
theorem inv_card_mul_le {x : S} {Y : Finset S} (hx : x ∈ Y) {r : ℝ} (hr : 0 ≤ r) :
    (#Y : ℝ)⁻¹ * r ≤ r :=
  mul_le_of_le_one_left hr (inv_le_one_of_one_le₀ (by exact_mod_cast card_pos.2 ⟨x, hx⟩))

/-! ### The site decomposition -/

variable [CompleteSpace E]

/-- **The site decomposition of the local terms of a volume** (the configuration-free form of
Georgii (15.25)): if `Φ(∅) = 0` and `∑_{Y ∋ x} ‖Φ(Y)‖ < ∞` for every `x`, then
`∑_{Y ⊆ V} Φ(Y) = ∑_{x ∈ V} ∑_{Y ∋ x} |Y|⁻¹ Φ(Y) - ∑_{x ∈ V} ∑_{Y ∋ x, Y ⊄ V} |Y|⁻¹ Φ(Y)`. -/
theorem sum_powerset_eq_sum_tsum_sub_sum_tsum (Φ : Finset S → E) (hΦ0 : Φ ∅ = 0)
    (hΦ : ∀ x, Summable fun Y : {Y : Finset S // x ∈ Y} => ‖Φ Y‖) (V : Finset S) :
    ∑ Y ∈ V.powerset, Φ Y =
      ∑ x ∈ V, ∑' Y : {Y : Finset S // x ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y -
        ∑ x ∈ V, ∑' Y : {Y : Finset S // x ∈ Y}, if Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ • Φ Y := by
  have hsplit : ∀ x, ∑' Y : {Y : Finset S // x ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y =
      ∑ Y ∈ V.powerset with x ∈ Y, (#Y : ℝ)⁻¹ • Φ Y +
        ∑' Y : {Y : Finset S // x ∈ Y}, if Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ • Φ Y := by
    intro x
    have h1 : Summable fun Y : {Y : Finset S // x ∈ Y} =>
        if Y.1 ⊆ V then (#Y.1 : ℝ)⁻¹ • Φ Y else 0 :=
      Summable.of_norm_bounded (hΦ x) fun Y => by
        split_ifs
        · exact norm_inv_card_smul_le Y.2 _
        · rw [norm_zero]; exact norm_nonneg _
    have h2 : Summable fun Y : {Y : Finset S // x ∈ Y} =>
        if Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ • Φ Y :=
      Summable.of_norm_bounded (hΦ x) fun Y => by
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact norm_inv_card_smul_le Y.2 _
    have h3 : ∑' Y : {Y : Finset S // x ∈ Y}, (if Y.1 ⊆ V then (#Y.1 : ℝ)⁻¹ • Φ Y else 0) =
        ∑ Y ∈ V.powerset with x ∈ Y, (#Y : ℝ)⁻¹ • Φ Y := by
      rw [tsum_subtype_mem_eq_tsum_ite x fun Y => if Y ⊆ V then (#Y : ℝ)⁻¹ • Φ Y else 0,
        tsum_eq_sum (s := V.powerset.filter (x ∈ ·)) fun Y hY => ?_]
      · refine sum_congr rfl fun Y hY => ?_
        obtain ⟨hYV, hxY⟩ := mem_filter.1 hY
        rw [ite_eq_left hxY, ite_eq_left (mem_powerset.1 hYV)]
      · by_cases hxY : x ∈ Y
        · rw [ite_eq_left hxY, ite_eq_right fun hYV =>
            hY (mem_filter.2 ⟨mem_powerset.2 hYV, hxY⟩)]
        · rw [ite_eq_right hxY]
    rw [← h3, ← h1.tsum_add h2]
    exact tsum_congr fun Y => by split_ifs <;> simp
  have hbulk : ∑ x ∈ V, ∑ Y ∈ V.powerset with x ∈ Y, (#Y : ℝ)⁻¹ • Φ Y =
      ∑ Y ∈ V.powerset, Φ Y := by
    rw [sum_comm' (t' := V.powerset) (s' := fun Y => Y) fun x Y => by
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨h.2 h.1, h.2, h.1⟩⟩]
    refine sum_congr rfl fun Y _ => ?_
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · rw [sum_empty, hΦ0]
    · rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hY.card_pos.ne'), one_smul]
  rw [sum_congr rfl fun x _ => hsplit x, sum_add_distrib, hbulk, add_sub_cancel_right]

/-- **The boundary part of the local terms of a volume**: under the hypotheses of
`sum_powerset_eq_sum_tsum_sub_sum_tsum`,
`‖∑_{Y ⊆ V} Φ(Y) - ∑_{x ∈ V} s(x)‖ ≤ ∑_{x ∈ V} ∑_{Y ∋ x, Y ⊄ V} |Y|⁻¹ ‖Φ(Y)‖`. -/
theorem norm_sum_powerset_sub_sum_tsum_le (Φ : Finset S → E) (hΦ0 : Φ ∅ = 0)
    (hΦ : ∀ x, Summable fun Y : {Y : Finset S // x ∈ Y} => ‖Φ Y‖) (V : Finset S) :
    ‖∑ Y ∈ V.powerset, Φ Y - ∑ x ∈ V, ∑' Y : {Y : Finset S // x ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y‖ ≤
      ∑ x ∈ V, ∑' Y : {Y : Finset S // x ∈ Y}, if Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ * ‖Φ Y‖ := by
  rw [sum_powerset_eq_sum_tsum_sub_sum_tsum Φ hΦ0 hΦ V, sub_sub_cancel_left, norm_neg]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  have hn : ∀ Y : {Y : Finset S // x ∈ Y},
      ‖if Y.1 ⊆ V then (0 : E) else (#Y.1 : ℝ)⁻¹ • Φ Y‖ =
        if Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ * ‖Φ Y‖ := fun Y => by
    split_ifs
    · exact norm_zero
    · rw [norm_smul, norm_inv, Real.norm_natCast]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr hn))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun Y => ?_) (hΦ x)
  rw [hn]
  split_ifs
  · exact norm_nonneg _
  · exact inv_card_mul_le Y.2 (norm_nonneg _)

/-! ### Translation-invariant local terms and the pressure -/

section Pressure

variable [AddGroup S]

/-- Translation by `x`, from the finite sets containing `0` to those containing `x`. -/
def vaddMemEquiv (x : S) : {Y : Finset S // (0 : S) ∈ Y} ≃ {Y : Finset S // x ∈ Y} :=
  Equiv.subtypeEquiv (AddAction.toPerm x) fun Y => by
    rw [AddAction.toPerm_apply, ← vadd_mem_vadd_finset_iff x, vadd_eq_add, add_zero]

@[simp]
theorem coe_vaddMemEquiv (x : S) (Y : {Y : Finset S // (0 : S) ∈ Y}) :
    ((vaddMemEquiv x Y : {Y : Finset S // x ∈ Y}) : Finset S) = x +ᵥ Y.1 :=
  rfl

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Translation-invariant local terms summable at the origin are summable at every site. -/
theorem summable_norm_of_vadd_invariant {Φ : Finset S → E} (hinv : ∀ (t : S) Y, Φ (t +ᵥ Y) = Φ Y)
    (hΦ : Summable fun Y : {Y : Finset S // (0 : S) ∈ Y} => ‖Φ Y‖) (x : S) :
    Summable fun Y : {Y : Finset S // x ∈ Y} => ‖Φ Y‖ :=
  (vaddMemEquiv x).summable_iff.1 (by simpa [Function.comp_def, hinv] using hΦ)

omit [CompleteSpace E] in
/-- The share of a site is the same at every site for translation-invariant local terms. -/
theorem tsum_inv_card_smul_of_vadd_invariant {Φ : Finset S → E}
    (hinv : ∀ (t : S) Y, Φ (t +ᵥ Y) = Φ Y) (x : S) :
    ∑' Y : {Y : Finset S // x ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y =
      ∑' Y : {Y : Finset S // (0 : S) ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y := by
  rw [← (vaddMemEquiv x).tsum_eq]
  simp [hinv, card_vadd_finset]

/-- **The pressure of translation-invariant local terms** (the configuration-free form of Georgii
(15.30)): if `Φ(∅) = 0`, `Φ(t + Y) = Φ(Y)` and `∑_{Y ∋ 0} ‖Φ(Y)‖ < ∞`, then along every net of
eventually nonempty finite sets `F_i` which is van Hove (for every finite window `D`, the sites
`x ∈ F_i` with `x + D ⊄ F_i` are `o(|F_i|)`),
`|F_i|⁻¹ ∑_{Y ⊆ F_i} Φ(Y) → ∑_{Y ∋ 0} |Y|⁻¹ Φ(Y)`. -/
theorem tendsto_inv_card_smul_sum_powerset {ι : Type*} {l : Filter ι} {F : ι → Finset S}
    (Φ : Finset S → E) (hΦ0 : Φ ∅ = 0) (hinv : ∀ (t : S) Y, Φ (t +ᵥ Y) = Φ Y)
    (hΦ : Summable fun Y : {Y : Finset S // (0 : S) ∈ Y} => ‖Φ Y‖)
    (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ D : Finset S, Tendsto (fun i => (#{x ∈ F i | ¬ x +ᵥ D ⊆ F i} : ℝ) / #(F i)) l (𝓝 0)) :
    Tendsto (fun i => (#(F i) : ℝ)⁻¹ • ∑ Y ∈ (F i).powerset, Φ Y) l
      (𝓝 (∑' Y : {Y : Finset S // (0 : S) ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y)) := by
  set p := ∑' Y : {Y : Finset S // (0 : S) ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y
  set M := ∑' Y : {Y : Finset S // (0 : S) ∈ Y}, ‖Φ Y‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hΦx := summable_norm_of_vadd_invariant hinv hΦ
  -- the tail beyond a window
  set τ : Finset S → ℝ := fun D =>
    ∑' Y : {Y : Finset S // (0 : S) ∈ Y}, if Y.1 ⊆ D then 0 else ‖Φ Y‖ with hτdef
  have hτs : ∀ D : Finset S, Summable fun Y : {Y : Finset S // (0 : S) ∈ Y} =>
      if Y.1 ⊆ D then 0 else ‖Φ Y‖ := fun D =>
    Summable.of_nonneg_of_le (fun Y => by split_ifs <;> simp) (fun Y => by
      split_ifs <;> simp) hΦ
  have hτ0 : ∀ D, 0 ≤ τ D := fun D => tsum_nonneg fun Y => by split_ifs <;> simp
  -- tails of a volume at a site
  have htail : ∀ (V D : Finset S) (x : S), (∑' Y : {Y : Finset S // x ∈ Y},
      if Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ * ‖Φ Y‖) ≤ if x +ᵥ D ⊆ V then τ D else M := by
    intro V D x
    rw [← (vaddMemEquiv x).tsum_eq]
    simp only [coe_vaddMemEquiv, hinv, card_vadd_finset]
    have hs : Summable fun Y : {Y : Finset S // (0 : S) ∈ Y} =>
        if x +ᵥ Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ * ‖Φ Y‖ :=
      Summable.of_nonneg_of_le (fun Y => by split_ifs <;> positivity)
        (fun Y => by split_ifs; exacts [norm_nonneg _, inv_card_mul_le Y.2 (norm_nonneg _)]) hΦ
    split_ifs with hxD
    · refine hs.tsum_le_tsum (fun Y => ?_) (hτs D)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact norm_nonneg _
      · exact absurd ((vadd_finset_subset_vadd_finset h2).trans hxD) h1
      · exact inv_card_mul_le Y.2 (norm_nonneg _)
    · refine hs.tsum_le_tsum (fun Y => ?_) hΦ
      split_ifs
      · exact norm_nonneg _
      · exact inv_card_mul_le Y.2 (norm_nonneg _)
  -- small windows
  have hsmallτ : ∀ ε > 0, ∃ D, τ D < ε := by
    intro ε hε
    obtain ⟨s, hs⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero
      fun Y : {Y : Finset S // (0 : S) ∈ Y} => ‖Φ Y‖)).2 ε hε).exists
    refine ⟨s.biUnion Subtype.val, lt_of_le_of_lt ?_ hs⟩
    refine ((hτs _).tsum_le_tsum (fun Y => ?_) (hΦ.indicator {Y | Y ∉ s})).trans_eq
      (_root_.tsum_subtype {Y | Y ∉ s} fun Y : {Y : Finset S // (0 : S) ∈ Y} => ‖Φ Y‖).symm
    split_ifs with h
    · exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
    · rw [Set.indicator_of_mem (s := {Y | Y ∉ s})
        (fun hY => h (subset_biUnion_of_mem Subtype.val hY))]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D, hD⟩ := hsmallτ (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ i in l, M * ((#{x ∈ F i | ¬ x +ᵥ D ⊆ F i} : ℝ) / #(F i)) < ε / 2 := by
    have := (hF D).const_mul M
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hne, hsmall] with i hi hsi
  set V := F i
  have hV : (0 : ℝ) < #V := by exact_mod_cast hi.card_pos
  have hbound := norm_sum_powerset_sub_sum_tsum_le Φ hΦ0 hΦx V
  simp_rw [tsum_inv_card_smul_of_vadd_invariant hinv, sum_const] at hbound
  have hsplit : ∑ x ∈ V, (∑' Y : {Y : Finset S // x ∈ Y},
      if Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ * ‖Φ Y‖) ≤
        #V * τ D + #{x ∈ V | ¬ x +ᵥ D ⊆ V} * M := by
    refine (sum_le_sum fun x _ => htail V D x).trans ?_
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (hτ0 D)) le_rfl
    exact_mod_cast card_filter_le _ _
  rw [dist_eq_norm]
  have e : (#V : ℝ)⁻¹ • ∑ Y ∈ V.powerset, Φ Y - p =
      (#V : ℝ)⁻¹ • (∑ Y ∈ V.powerset, Φ Y - #V • p) := by
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hV.ne']
  rw [e, norm_smul, norm_inv, Real.norm_natCast]
  calc (#V : ℝ)⁻¹ * ‖∑ Y ∈ V.powerset, Φ Y - #V • p‖
      ≤ (#V : ℝ)⁻¹ * (#V * τ D + #{x ∈ V | ¬ x +ᵥ D ⊆ V} * M) :=
        mul_le_mul_of_nonneg_left (hbound.trans hsplit) (by positivity)
    _ = τ D + M * ((#{x ∈ V | ¬ x +ᵥ D ⊆ V} : ℝ) / #V) := by
        field_simp
    _ < ε / 2 + ε / 2 := add_lt_add hD hsi
    _ = ε := add_halves ε

end Pressure

/-! ### Van Hove nets: Følner nets and boxes -/

/-- **Følner nets are van Hove.** For an abelian group, if `|(g + F_i) ∆ F_i| / |F_i| → 0` for every
`g`, then for every finite window `D` the sites `x ∈ F_i` with `x + D ⊄ F_i` are `o(|F_i|)`. -/
theorem tendsto_card_filter_not_vadd_subset_div_card [AddCommGroup S] {ι : Type*} {l : Filter ι}
    {F : ι → Finset S}
    (hF : ∀ g : S, Tendsto (fun i => (((g +ᵥ F i) ∆ F i).card : ℝ) / (F i).card) l (𝓝 0))
    (D : Finset S) :
    Tendsto (fun i => (#{x ∈ F i | ¬ x +ᵥ D ⊆ F i} : ℝ) / #(F i)) l (𝓝 0) := by
  have hsum : Tendsto (fun i => ∑ t ∈ D, (((-t +ᵥ F i) ∆ F i).card : ℝ) / (F i).card) l
      (𝓝 0) := by
    simpa using tendsto_finsetSum D fun t _ => hF (-t)
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) hsum
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : {x ∈ F i | ¬ x +ᵥ D ⊆ F i} ⊆ D.biUnion fun t => (-t +ᵥ F i) ∆ F i := by
    intro x hx
    obtain ⟨hxF, hxD⟩ := mem_filter.1 hx
    obtain ⟨y, hyD, hyF⟩ := not_subset.1 hxD
    obtain ⟨t, htD, rfl⟩ := mem_vadd_finset.1 hyD
    refine mem_biUnion.2 ⟨t, htD, mem_symmDiff.2 (Or.inr ⟨hxF, fun hx' => hyF ?_⟩)⟩
    obtain ⟨f, hf, hfx⟩ := mem_vadd_finset.1 hx'
    rw [vadd_eq_add] at hfx ⊢
    rw [← hfx, add_comm, add_neg_cancel_left]
    exact hf
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

/-- **The pressure along Følner nets** (Mathlib's `IsAddFoelner` for the counting measure): the
statement of `tendsto_inv_card_smul_sum_powerset` for a Følner net of finite sets of an abelian
group. -/
theorem tendsto_inv_card_smul_sum_powerset_of_isAddFoelner [AddCommGroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {ι : Type*} {l : Filter ι} {F : ι → Finset S}
    (Φ : Finset S → E) (hΦ0 : Φ ∅ = 0) (hinv : ∀ (t : S) Y, Φ (t +ᵥ Y) = Φ Y)
    (hΦ : Summable fun Y : {Y : Finset S // (0 : S) ∈ Y} => ‖Φ Y‖)
    (hF : IsAddFoelner S (MeasureTheory.Measure.count : MeasureTheory.Measure S) l
      fun i => (F i : Set S)) :
    Tendsto (fun i => (#(F i) : ℝ)⁻¹ • ∑ Y ∈ (F i).powerset, Φ Y) l
      (𝓝 (∑' Y : {Y : Finset S // (0 : S) ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y)) :=
  tendsto_inv_card_smul_sum_powerset Φ hΦ0 hinv hΦ (isAddFoelner_count_iff.1 hF).1
    (tendsto_card_filter_not_vadd_subset_div_card (isAddFoelner_count_iff.1 hF).2)

section Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every finite set of `ℤ^ι` lies in a cube `[-R, R]^ι`. -/
theorem exists_subset_Icc_neg_natCast (D : Finset (ι → ℤ)) :
    ∃ R : ℕ, D ⊆ Icc (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) := by
  refine ⟨D.sup fun x => ∑ k, (x k).natAbs, fun x hx => ?_⟩
  have hle : ∀ k, (x k).natAbs ≤ D.sup fun x => ∑ k, (x k).natAbs := fun k =>
    (single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans
      (le_sup (f := fun x => ∑ k, (x k).natAbs) hx)
  rw [mem_Icc]
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> · have := hle k; beta_reduce; omega

/-- **Boxes are van Hove**: if all sides of the boxes `Icc (m j) (n j)` tend to infinity, then for
every finite window `D` the sites `x` of the box with `x + D` not inside the box are `o(|box|)`. -/
theorem tendsto_card_filter_not_vadd_subset_Icc_div_card {κ : Type*} {l : Filter κ}
    {m n : κ → ι → ℤ} (h : ∀ k, Tendsto (fun j => n j k - m j k) l atTop)
    (D : Finset (ι → ℤ)) :
    Tendsto (fun j => (#{x ∈ Icc (m j) (n j) | ¬ x +ᵥ D ⊆ Icc (m j) (n j)} : ℝ) /
      #(Icc (m j) (n j))) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_subset_Icc_neg_natCast D
  have h1 : Tendsto (fun j => 1 - (#(Icc (fun k => m j k + R) (fun k => n j k - R)) : ℝ) /
      #(Icc (m j) (n j))) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Finset.tendsto_card_Icc_div_card_Icc h R)
  refine squeeze_zero' (Eventually.of_forall fun j => by positivity) ?_ h1
  filter_upwards [eventually_le_of_tendsto_sub h] with j hj
  set I := Icc (fun k => m j k + R) (fun k => n j k - R)
  have hI : I ⊆ Icc (m j) (n j) := Icc_subset_Icc (fun k => by simp) (fun k => by simp)
  have hbad : {x ∈ Icc (m j) (n j) | ¬ x +ᵥ D ⊆ Icc (m j) (n j)} ⊆ Icc (m j) (n j) \ I := by
    intro x hx
    obtain ⟨hxΛ, hxD⟩ := mem_filter.1 hx
    refine mem_sdiff.2 ⟨hxΛ, fun hxI => hxD fun y hy => ?_⟩
    obtain ⟨t, htD, rfl⟩ := mem_vadd_finset.1 hy
    have ht := mem_Icc.1 (hR htD)
    have hx' := mem_Icc.1 hxI
    rw [mem_Icc]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have h1 := ht.1 k
      have h2 := hx'.1 k
      simp only [vadd_eq_add, Pi.add_apply] at h1 h2 ⊢
      omega
    · have h1 := ht.2 k
      have h2 := hx'.2 k
      simp only [vadd_eq_add, Pi.add_apply] at h1 h2 ⊢
      omega
  have hcard : (0 : ℝ) < #(Icc (m j) (n j)) := by exact_mod_cast (nonempty_Icc.2 hj).card_pos
  calc (#{x ∈ Icc (m j) (n j) | ¬ x +ᵥ D ⊆ Icc (m j) (n j)} : ℝ) / #(Icc (m j) (n j))
      ≤ #(Icc (m j) (n j) \ I) / #(Icc (m j) (n j)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hbad) hcard.le
    _ = 1 - (#I : ℝ) / #(Icc (m j) (n j)) := by
        rw [card_sdiff_of_subset hI, Nat.cast_sub (card_le_card hI), sub_div,
          div_self hcard.ne']

/-- **The pressure along boxes**: the statement of `tendsto_inv_card_smul_sum_powerset` for boxes
`Icc (m j) (n j)` of `ℤ^ι` all of whose sides tend to infinity. -/
theorem tendsto_inv_card_smul_sum_powerset_Icc {κ : Type*} {l : Filter κ} {m n : κ → ι → ℤ}
    (h : ∀ k, Tendsto (fun j => n j k - m j k) l atTop) (Φ : Finset (ι → ℤ) → E) (hΦ0 : Φ ∅ = 0)
    (hinv : ∀ (t : ι → ℤ) Y, Φ (t +ᵥ Y) = Φ Y)
    (hΦ : Summable fun Y : {Y : Finset (ι → ℤ) // (0 : ι → ℤ) ∈ Y} => ‖Φ Y‖) :
    Tendsto (fun j => (#(Icc (m j) (n j)) : ℝ)⁻¹ • ∑ Y ∈ (Icc (m j) (n j)).powerset, Φ Y) l
      (𝓝 (∑' Y : {Y : Finset (ι → ℤ) // (0 : ι → ℤ) ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y)) :=
  tendsto_inv_card_smul_sum_powerset Φ hΦ0 hinv hΦ
    ((eventually_le_of_tendsto_sub h).mono fun _ hj => nonempty_Icc.2 hj)
    (tendsto_card_filter_not_vadd_subset_Icc_div_card h)

end Box

end Finset

/-! ### The boundary bound for local terms on connected sets -/

namespace SimpleGraph

variable {S E : Type*} [DecidableEq S] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {G : SimpleGraph S} [G.LocallyFinite]

/-- A set inducing a connected subgraph that meets `V` and its complement meets the outer boundary
of `V`. -/
theorem exists_mem_outerBoundary_of_connected {Y V : Finset S}
    (hY : (G.induce (Y : Set S)).Connected) {x y : S} (hx : x ∈ Y) (hxV : x ∈ V) (hy : y ∈ Y)
    (hyV : y ∉ V) : ∃ z ∈ Y, z ∈ G.outerBoundary V := by
  obtain ⟨p⟩ := hY.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart {v | v.1 ∈ V} hxV hyV
  refine ⟨d.toProd.2.1, d.toProd.2.2, (G.mem_outerBoundary).2 ⟨hd₂, d.toProd.1.1, hd₁, ?_⟩⟩
  exact (induce_adj.1 d.adj).symm

/-- **The boundary bound** for local terms living on connected sets: if `Φ(Y) ≠ 0` only when `Y`
induces a connected subgraph of `G`, `Φ(∅) = 0` and `∑_{Y ∋ x} ‖Φ(Y)‖ < ∞` for every `x`, then
`‖∑_{Y ⊆ V} Φ(Y) - ∑_{x ∈ V} ∑_{Y ∋ x} |Y|⁻¹ Φ(Y)‖ ≤ ∑_{z ∈ ∂V} ∑_{Y ∋ z} ‖Φ(Y)‖`, `∂V` the outer
vertex boundary. -/
theorem norm_sum_powerset_sub_sum_tsum_le_outerBoundary (Φ : Finset S → E) (hΦ0 : Φ ∅ = 0)
    (hΦ : ∀ x, Summable fun Y : {Y : Finset S // x ∈ Y} => ‖Φ Y‖)
    (hconn : ∀ Y, Φ Y ≠ 0 → (G.induce (Y : Set S)).Connected) (V : Finset S) :
    ‖∑ Y ∈ V.powerset, Φ Y - ∑ x ∈ V, ∑' Y : {Y : Finset S // x ∈ Y}, (#Y.1 : ℝ)⁻¹ • Φ Y‖ ≤
      ∑ z ∈ G.outerBoundary V, ∑' Y : {Y : Finset S // z ∈ Y}, ‖Φ Y‖ := by
  refine (Finset.norm_sum_powerset_sub_sum_tsum_le Φ hΦ0 hΦ V).trans ?_
  set T : S → Finset S → ℝ := fun x Y =>
    if x ∈ Y then (if Y ⊆ V then 0 else (#Y : ℝ)⁻¹ * ‖Φ Y‖) else 0 with hT
  set U : S → Finset S → ℝ := fun z Y => if z ∈ Y then ‖Φ Y‖ else 0 with hU
  have hUs : ∀ z, Summable (U z) := fun z => (Finset.summable_subtype_mem_iff z _).1 (hΦ z)
  have hTs : ∀ x, Summable (T x) := fun x =>
    Summable.of_nonneg_of_le (fun Y => by simp only [hT]; split_ifs <;> positivity)
      (fun Y => by
        simp only [hT, hU]
        split_ifs with h1 h2
        · exact norm_nonneg _
        · exact Finset.inv_card_mul_le h1 (norm_nonneg _)
        · exact le_rfl) (hUs x)
  have hL : ∀ x, (∑' Y : {Y : Finset S // x ∈ Y},
      if Y.1 ⊆ V then 0 else (#Y.1 : ℝ)⁻¹ * ‖Φ Y‖) = ∑' Y, T x Y := fun x =>
    Finset.tsum_subtype_mem_eq_tsum_ite x fun Y => if Y ⊆ V then 0 else (#Y : ℝ)⁻¹ * ‖Φ Y‖
  have hR : ∀ z, (∑' Y : {Y : Finset S // z ∈ Y}, ‖Φ Y‖) = ∑' Y, U z Y := fun z =>
    Finset.tsum_subtype_mem_eq_tsum_ite z fun Y => ‖Φ Y‖
  simp_rw [hL, hR]
  rw [← Summable.tsum_finsetSum fun x _ => hTs x, ← Summable.tsum_finsetSum fun z _ => hUs z]
  refine Summable.tsum_le_tsum (fun Y => ?_) (summable_sum fun x _ => hTs x)
    (summable_sum fun z _ => hUs z)
  -- a single local term
  have hU0 : 0 ≤ ∑ z ∈ G.outerBoundary V, U z Y :=
    sum_nonneg fun z _ => by simp only [hU]; split_ifs <;> positivity
  by_cases hYV : Y ⊆ V
  · simp only [hT, hYV, ite_true, ite_self, sum_const_zero]
    exact hU0
  by_cases hΦY : Φ Y = 0
  · simp only [hT, hΦY, norm_zero, mul_zero, ite_self, sum_const_zero]
    exact hU0
  by_cases hYV' : ∃ x ∈ Y, x ∈ V
  · obtain ⟨x, hxY, hxV⟩ := hYV'
    obtain ⟨y, hyY, hyV⟩ := not_subset.1 hYV
    obtain ⟨z, hzY, hz⟩ := exists_mem_outerBoundary_of_connected (hconn Y hΦY) hxY hxV hyY hyV
    calc ∑ x ∈ V, T x Y = ∑ x ∈ V with x ∈ Y, (#Y : ℝ)⁻¹ * ‖Φ Y‖ := by
          rw [sum_filter]
          exact sum_congr rfl fun x _ => by simp only [hT, hYV, ite_false]
      _ = #(V.filter (· ∈ Y)) * ((#Y : ℝ)⁻¹ * ‖Φ Y‖) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ #Y * ((#Y : ℝ)⁻¹ * ‖Φ Y‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_le_card fun x hx => (mem_filter.1 hx).2
      _ = ‖Φ Y‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (card_pos.2 ⟨x, hxY⟩).ne'),
            one_mul]
      _ = U z Y := by simp only [hU, hzY, ite_true]
      _ ≤ ∑ z ∈ G.outerBoundary V, U z Y :=
          single_le_sum (f := fun z => U z Y)
            (fun z _ => by simp only [hU]; split_ifs <;> positivity) hz
  · push Not at hYV'
    rw [sum_eq_zero fun x hx => by
      simp only [hT, ite_eq_right_iff]
      exact fun hxY => absurd hx (hYV' x hxY)]
    exact hU0

end SimpleGraph
