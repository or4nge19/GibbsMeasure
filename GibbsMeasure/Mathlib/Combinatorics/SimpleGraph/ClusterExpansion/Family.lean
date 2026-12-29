/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Local

/-!
# The cluster expansion of a finite family of polymers

The Kotecký–Preiss criterion `SimpleGraph.KoteckyPreissCriterion` is a condition on a locally
finite graph of incompatibilities. The polymer spaces of renormalization group analyses are not
locally finite: on `ℤᵈ` infinitely many localization domains share a cube with a given one. Every
statement about a finite family `Λ` of polymers only involves the graph restricted to `Λ`,
`G.comap ((↑) : Λ → α)`, which is finite. This file transports the cluster expansion along this
restriction, so that the hypotheses of the size corollaries are asked of the polymers of `Λ` only,
with no local finiteness of `G`.

* `SimpleGraph.clusterTerm_comap_val`, `SimpleGraph.localClusterSum_comap_val`: the cluster terms
  and the local terms of `Λ` are those of the restricted graph on the whole of `↥Λ`;
* `SimpleGraph.localClusterSum_comp`: grouping the clusters by `f ∘ supp`, for an injective `f`
  commuting with unions, gives the same local terms;
* `SimpleGraph.localClusterSum_eq_zero_of_not_subset`: they vanish off `⋃_{x ∈ Λ} supp x`, and
  `SimpleGraph.localClusterSum_empty_eq_zero` at `∅` for nonempty supports;
* `SimpleGraph.norm_sum_localClusterSum_le_card_mul`: the per-block bound
  `∑_{Y ∋ b} ‖P(Y)‖ e^{g Y} ≤ A` (`g ≥ 0`) gives `‖∑_Y P(Y)‖ ≤ #(⋃_{x ∈ Λ} supp x) A`;
* `SimpleGraph.KoteckyPreissCriterion.comap_val_of_entropy`: the entropy estimate
  `∑_{x ∈ Λ, b ∈ supp x} sizeMajorant x e^{A #supp x} ≤ A` gives the criterion on the restricted
  graph, and `SimpleGraph.KoteckyPreissCriterion.comap_val_of_size`: so do (G1) and (G2) on `Λ`;
* the `_of_entropy` forms of the statements below assume the entropy estimate only, so that the
  small-budget estimate `SimpleGraph.sum_sizeMajorant_mul_exp_le_of_mul_le` (loss `θ ≥ A c₁` in
  place of `c₁`) applies;
* `SimpleGraph.indepPartitionFunction_eq_exp_of_size`,
  `SimpleGraph.tsum_clusterTerm_eq_sum_localClusterSum_of_size`,
  `SimpleGraph.sum_norm_localClusterSum_mul_exp_le_of_size_of_forall_mem`: under (G1)–(G3) on `Λ`
  and `‖w x‖ ≤ ε e^{-κ d (supp x)}`, `Z_Λ = exp L`, `L = ∑_Y P(Y)` and
  `∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c}`, `A = ε K₀ e^{c₁ + κ' c}` (CMP 116 (2.11)–(2.13),
  (2.39)–(2.40)); `SimpleGraph.norm_localClusterSum_le_of_size`: `‖P(Y)‖ ≤ ε K₀ e^{c₁} e^{-κ' d Y}`
  (CMP 116 (2.41)).
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {α B : Type*} (G : SimpleGraph α) {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-! ### Restriction to the family -/

theorem clusterTerm_comap_val (w : α → 𝔸) (Λ : Finset α) (n : ℕ) :
    (G.comap ((↑) : Λ → α)).clusterTerm (fun x => w x) univ n = G.clusterTerm w Λ n := by
  rw [clusterTerm, clusterTerm, sum_piFinset_eq_sum_subtype Λ, Fintype.piFinset_univ]
  congr 1
  refine sum_congr rfl fun X _ => ?_
  rw [clusterCoeff_comap G _ Subtype.val_injective]
  rfl

variable [DecidableEq B] (supp : α → Finset B)

theorem localClusterTerm_comap_val (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    (G.comap ((↑) : Λ → α)).localClusterTerm (fun x => supp x) (fun x => w x) univ Y n =
      G.localClusterTerm supp w Λ Y n := by
  rw [localClusterTerm, localClusterTerm, sum_filter, sum_filter, sum_piFinset_eq_sum_subtype Λ,
    Fintype.piFinset_univ]
  congr 1
  refine sum_congr rfl fun X _ => ?_
  rw [clusterCoeff_comap G _ Subtype.val_injective]
  rfl

omit [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] in
/-- The absolute local terms of a finite family `Λ` are those of the graph restricted to `Λ`. -/
theorem localClusterTermAbs_comap_val (κ : α → ℝ) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    (G.comap ((↑) : Λ → α)).localClusterTermAbs (fun x => supp x) (fun x => κ x) univ Y n =
      G.localClusterTermAbs supp κ Λ Y n := by
  rw [localClusterTermAbs, localClusterTermAbs, sum_filter, sum_filter,
    sum_piFinset_eq_sum_subtype Λ, Fintype.piFinset_univ]
  congr 1
  refine sum_congr rfl fun X _ => ?_
  rw [clusterCoeff_comap G _ Subtype.val_injective]
  rfl

/-- The local terms of a finite family `Λ` are those of the graph restricted to `Λ`. -/
theorem localClusterSum_comap_val (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) :
    (G.comap ((↑) : Λ → α)).localClusterSum (fun x => supp x) (fun x => w x) univ Y =
      G.localClusterSum supp w Λ Y := by
  simp only [localClusterSum, localClusterTerm_comap_val]

theorem biUnion_univ_comap_val (Λ : Finset α) :
    (univ : Finset Λ).biUnion (fun x => supp x) = Λ.biUnion supp := by
  ext b
  simp

/-- The local terms vanish off the union of the supports of `Λ`, order by order. -/
theorem localClusterTerm_eq_zero_of_not_subset (w : α → 𝔸) {Λ : Finset α} {Y : Finset B}
    (hY : ¬ Y ⊆ Λ.biUnion supp) (n : ℕ) : G.localClusterTerm supp w Λ Y n = 0 := by
  rw [localClusterTerm, sum_eq_zero, smul_zero]
  intro X hX
  rw [mem_filter, Fintype.mem_piFinset] at hX
  refine absurd ?_ hY
  rw [← hX.2]
  exact biUnion_subset.2 fun i _ => subset_biUnion_of_mem supp (hX.1 i)

/-- The local terms vanish off the union of the supports of `Λ`. -/
theorem localClusterSum_eq_zero_of_not_subset (w : α → 𝔸) {Λ : Finset α} {Y : Finset B}
    (hY : ¬ Y ⊆ Λ.biUnion supp) : G.localClusterSum supp w Λ Y = 0 := by
  unfold localClusterSum
  simp_rw [localClusterTerm_eq_zero_of_not_subset G supp w hY, tsum_zero]

/-- Changing the grouping key, order by order. -/
theorem localClusterTerm_comp {B' : Type*} [DecidableEq B'] {f : Finset B → Finset B'}
    (hf : Function.Injective f) (hf_union : ∀ s t, f (s ∪ t) = f s ∪ f t) (hf_empty : f ∅ = ∅)
    (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G.localClusterTerm (fun x => f (supp x)) w Λ (f Y) n = G.localClusterTerm supp w Λ Y n := by
  have key : ∀ {n : ℕ} (X : Fin n → α),
      univ.biUnion (fun i => f (supp (X i))) = f (univ.biUnion fun i => supp (X i)) := by
    intro n X
    rw [← sup_eq_biUnion, ← sup_eq_biUnion]
    exact (apply_sup_eq_sup_comp f hf_union hf_empty).symm
  unfold localClusterTerm
  congr 1
  refine sum_congr (filter_congr fun X _ => ?_) fun _ _ => rfl
  rw [key, hf.eq_iff]

omit [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] in
/-- Changing the grouping key of the absolute local terms. -/
theorem localClusterTermAbs_comp {B' : Type*} [DecidableEq B'] {f : Finset B → Finset B'}
    (hf : Function.Injective f) (hf_union : ∀ s t, f (s ∪ t) = f s ∪ f t) (hf_empty : f ∅ = ∅)
    (κ : α → ℝ) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G.localClusterTermAbs (fun x => f (supp x)) κ Λ (f Y) n =
      G.localClusterTermAbs supp κ Λ Y n := by
  have key : ∀ {n : ℕ} (X : Fin n → α),
      univ.biUnion (fun i => f (supp (X i))) = f (univ.biUnion fun i => supp (X i)) := by
    intro n X
    rw [← sup_eq_biUnion, ← sup_eq_biUnion]
    exact (apply_sup_eq_sup_comp f hf_union hf_empty).symm
  unfold localClusterTermAbs
  congr 1
  refine sum_congr (filter_congr fun X _ => ?_) fun _ _ => rfl
  rw [key, hf.eq_iff]

omit [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] in
/-- The absolute local terms vanish off the union of the supports of `Λ`. -/
theorem localClusterTermAbs_eq_zero_of_not_subset (κ : α → ℝ) {Λ : Finset α} {Y : Finset B}
    (hY : ¬ Y ⊆ Λ.biUnion supp) (n : ℕ) : G.localClusterTermAbs supp κ Λ Y n = 0 := by
  rw [localClusterTermAbs, sum_eq_zero, mul_zero]
  intro X hX
  rw [mem_filter, Fintype.mem_piFinset] at hX
  refine absurd ?_ hY
  rw [← hX.2]
  exact biUnion_subset.2 fun i _ => subset_biUnion_of_mem supp (hX.1 i)

/-- **Changing the grouping key.** If `f` is injective and commutes with finite unions, grouping
the clusters by the union of the `f (supp x)` gives the same local terms as grouping them by the
union of the `supp x`. -/
theorem localClusterSum_comp {B' : Type*} [DecidableEq B'] {f : Finset B → Finset B'}
    (hf : Function.Injective f) (hf_union : ∀ s t, f (s ∪ t) = f s ∪ f t) (hf_empty : f ∅ = ∅)
    (w : α → 𝔸) (Λ : Finset α) (Y : Finset B) :
    G.localClusterSum (fun x => f (supp x)) w Λ (f Y) = G.localClusterSum supp w Λ Y :=
  tsum_congr fun n => localClusterTerm_comp G supp hf hf_union hf_empty w Λ Y n

/-- The local term of the empty block set vanishes when the polymers of `Λ` have nonempty
supports. -/
theorem localClusterSum_empty_eq_zero (w : α → 𝔸) {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty) : G.localClusterSum supp w Λ ∅ = 0 := by
  unfold localClusterSum
  convert tsum_zero with n
  rw [localClusterTerm]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun X hX => ?_)
  rcases n with _ | n
  · rw [clusterCoeff_of_isEmpty, Int.cast_zero, zero_mul]
  · rw [mem_filter, Fintype.mem_piFinset] at hX
    obtain ⟨b, hb⟩ := hne _ (hX.1 0)
    exact absurd (hX.2 ▸ mem_biUnion.2 ⟨0, mem_univ _, hb⟩) (notMem_empty b)

/-- **The cluster sum from the local bound.** If the polymers of `Λ` have nonempty supports,
`g ≥ 0`, and the local terms through every block `b` covered by `Λ` satisfy
`∑_{Y ∋ b} ‖P(Y)‖ e^{g Y} ≤ A`, then `‖∑_Y P(Y)‖ ≤ #(⋃_{x ∈ Λ} supp x) A`. -/
theorem norm_sum_localClusterSum_le_card_mul (w : α → 𝔸) {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty) (g : Finset B → ℝ) (hg : ∀ Y, 0 ≤ g Y) {A : ℝ}
    (hb : ∀ b ∈ Λ.biUnion supp, ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
      ‖G.localClusterSum supp w Λ Y‖ * Real.exp (g Y) ≤ A) :
    ‖∑ Y ∈ (Λ.biUnion supp).powerset, G.localClusterSum supp w Λ Y‖ ≤
      #(Λ.biUnion supp) * A := by
  set U := Λ.biUnion supp
  have hterm : ∀ Y ∈ U.powerset, ‖G.localClusterSum supp w Λ Y‖ ≤
      ∑ b ∈ U, if b ∈ Y then ‖G.localClusterSum supp w Λ Y‖ * Real.exp (g Y) else 0 := by
    intro Y hY
    have hnn : ∀ b, 0 ≤ if b ∈ Y then ‖G.localClusterSum supp w Λ Y‖ * Real.exp (g Y) else 0 :=
      fun b => by split_ifs <;> positivity
    rcases Y.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [localClusterSum_empty_eq_zero G supp w hne, norm_zero]
      exact sum_nonneg fun b _ => hnn b
    · refine le_trans ?_ (single_le_sum (fun b _ => hnn b) (mem_powerset.1 hY hb))
      simp only [hb, ↓reduceIte]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (hg Y))
  calc ‖∑ Y ∈ U.powerset, G.localClusterSum supp w Λ Y‖
      ≤ ∑ Y ∈ U.powerset, ‖G.localClusterSum supp w Λ Y‖ := norm_sum_le _ _
    _ ≤ ∑ Y ∈ U.powerset, ∑ b ∈ U,
          if b ∈ Y then ‖G.localClusterSum supp w Λ Y‖ * Real.exp (g Y) else 0 :=
        sum_le_sum hterm
    _ = ∑ b ∈ U, ∑ Y ∈ U.powerset with b ∈ Y,
          ‖G.localClusterSum supp w Λ Y‖ * Real.exp (g Y) := by
        rw [sum_comm]
        exact sum_congr rfl fun b _ => (sum_filter _ _).symm
    _ ≤ ∑ _b ∈ U, A := sum_le_sum hb
    _ = #U * A := by rw [sum_const, nsmul_eq_mul]

/-! ### Polymers with a size, on a finite family -/

section Size

variable [DecidableEq α] (d : Finset B → ℝ) {ε κ κ' κ₀ K₀ c c₁ : ℝ}

omit [DecidableEq α] in
/-- A sum over the members of a subfamily of `Λ` (as elements of `↥Λ`) of a nonnegative function is
at most the sum over `Λ`. -/
theorem sum_subtype_filter_le {Λ : Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (b : B)
    (s : Finset Λ) : ∑ x ∈ s with b ∈ supp x.1, f x.1 ≤ ∑ x ∈ Λ with b ∈ supp x, f x := by
  classical
  calc _ ≤ ∑ x : Λ, if b ∈ supp x.1 then f x.1 else 0 := by
        rw [sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by
          split_ifs
          · exact hf _
          · exact le_rfl
    _ = _ := by
        rw [sum_filter]
        exact sum_coe_sort Λ fun x => if b ∈ supp x then f x else 0

omit [DecidableEq α] in
/-- (G1) on `Λ` and `A = ε K₀ e^{c₁ + κ' c} ≤ 1` give the entropy estimate on `Λ` with the loss
`θ = c₁`. -/
theorem sum_sizeMajorant_mul_exp_le_of_forall_mem {Λ : Finset α} (hε : 0 ≤ ε) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) (b : B) :
    ∑ x ∈ Λ with b ∈ supp x, sizeMajorant supp d ε κ κ' c x *
      Real.exp ((ε * K₀ * Real.exp (c₁ + κ' * c)) * (supp x).card) ≤
        ε * K₀ * Real.exp (c₁ + κ' * c) :=
  sum_sizeMajorant_mul_exp_le_of_forall supp d hε hd
    (fun x hx _ => (mul_le_of_le_one_left (Nat.cast_nonneg _) hA).trans (hG1 x hx)) (hG2 b) hκ

/-- **The Kotecký–Preiss criterion on a finite family, from the weighted entropy estimate**: if the
polymers of `Λ` have nonempty supports, overlapping when incompatible, and
`∑_{x ∈ Λ, b ∈ supp x} sizeMajorant x e^{∑_{b′ ∈ supp x} ω b′} ≤ ω b` for every block `b`, the
graph restricted to `Λ` satisfies the criterion for the majorant `sizeMajorant` and the budget
`∑_{b ∈ supp x} ω b`. -/
theorem KoteckyPreissCriterion.comap_val_of_weightedEntropy [DecidableRel G.Adj] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) :
    (G.comap ((↑) : Λ → α)).KoteckyPreissCriterion (fun x => sizeMajorant supp d ε κ κ' c x)
      (fun x => ∑ b ∈ supp x, ω b) :=
  KoteckyPreissCriterion.of_weightedEntropy (fun x : Λ => supp x) (fun x => hne x x.2)
    (fun x y h => hG x x.2 y y.2 h) ω _ (fun x => sizeMajorant_nonneg supp d hε x)
    (fun b s => (sum_subtype_filter_le supp
      (fun x => mul_nonneg (sizeMajorant_nonneg supp d hε x) (Real.exp_pos _).le) b s).trans
        (hent b))

/-- **The Kotecký–Preiss criterion on a finite family, from the entropy estimate**: the weighted
criterion with the constant budget `A`, `∑_{x ∈ Λ, b ∈ supp x} sizeMajorant x e^{A #supp x} ≤ A`. -/
theorem KoteckyPreissCriterion.comap_val_of_entropy [DecidableRel G.Adj] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) :
    (G.comap ((↑) : Λ → α)).KoteckyPreissCriterion (fun x => sizeMajorant supp d ε κ κ' c x)
      (fun x => A * (supp x).card) := by
  have h := KoteckyPreissCriterion.comap_val_of_weightedEntropy G supp d hne hG hε (fun _ => A)
    (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b)
  simp only [KoteckyPreissCriterion.sum_const_budget] at h
  exact h

/-- **The Kotecký–Preiss criterion on a finite family**: if the polymers of `Λ` have nonempty
supports, overlapping when incompatible, and satisfy (G1) `#supp x ≤ c₁ (1 + d (supp x))` and
(G2) `∑_{x ∈ Λ, b ∈ supp x} e^{-κ₀ d (supp x)} ≤ K₀`, then for `κ ≥ κ' + κ₀ + c₁` and
`A = ε K₀ e^{c₁ + κ' c} ≤ 1` the graph restricted to `Λ` satisfies the criterion for the majorant
`sizeMajorant` and the budget `A #supp x`. -/
theorem KoteckyPreissCriterion.comap_val_of_size [DecidableRel G.Adj] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hd : ∀ Y, 0 ≤ d Y) (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) :
    (G.comap ((↑) : Λ → α)).KoteckyPreissCriterion (fun x => sizeMajorant supp d ε κ κ' c x)
      (fun x => ε * K₀ * Real.exp (c₁ + κ' * c) * (supp x).card) :=
  KoteckyPreissCriterion.comap_val_of_entropy G supp d hne hG hε
    (sum_sizeMajorant_mul_exp_le_of_forall_mem supp d hε hd hG1 hG2 hκ hA)

variable {G supp d}

omit [DecidableEq B] [DecidableEq α] [NormedAlgebra ℂ 𝔸] in
theorem norm_le_sizeMajorant {w : α → 𝔸} (hd : ∀ Y, 0 ≤ d Y) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hc : 0 ≤ c) {x : α} (hw : ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    ‖w x‖ ≤ sizeMajorant supp d ε κ κ' c x :=
  hw.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp (mul_nonneg hκ' (add_nonneg (hd _) hc))))

/-- **The cluster expansion of a finite family of polymers with a size, from the entropy
estimate**, with activities in a commutative complex Banach algebra: if the polymers of `Λ` have
nonempty supports, overlapping when incompatible, `∑_{x ∈ Λ, b ∈ supp x} sizeMajorant x
e^{A #supp x} ≤ A` for every block `b`, and `‖w x‖ ≤ ε e^{-κ d (supp x)}` on `Λ`, the partition
function is `Z_Λ = exp (∑ₙ clusterTerm n)`. -/
theorem indepPartitionFunction_eq_normedSpaceExp_of_weightedEntropy [NormOneClass 𝔸] [CompleteSpace
    𝔸]
    [DecidableRel G.Adj] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y) (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    G.indepPartitionFunction w Λ = NormedSpace.exp (∑' n, G.clusterTerm w Λ n) := by
  have hKP := KoteckyPreissCriterion.comap_val_of_weightedEntropy G supp d hne hG hε ω hent
  rw [← indepPartitionFunction_comap_val, hKP.indepPartitionFunction_eq_normedSpaceExp
    (fun x => norm_le_sizeMajorant hd hε hκ' hc (hw x x.2))]
  simp_rw [clusterTerm_comap_val]

/-- **The cluster expansion of a finite family of polymers with a size, from the entropy
estimate**, with activities in a commutative complex Banach algebra: if the polymers of `Λ` have
nonempty supports, overlapping when incompatible, `∑_{x ∈ Λ, b ∈ supp x} sizeMajorant x
e^{A #supp x} ≤ A` for every block `b`, and `‖w x‖ ≤ ε e^{-κ d (supp x)}` on `Λ`, the partition
function is `Z_Λ = exp (∑ₙ clusterTerm n)`. -/
theorem indepPartitionFunction_eq_normedSpaceExp_of_entropy [NormOneClass 𝔸] [CompleteSpace 𝔸]
    [DecidableRel G.Adj] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    G.indepPartitionFunction w Λ = NormedSpace.exp (∑' n, G.clusterTerm w Λ n) :=
  indepPartitionFunction_eq_normedSpaceExp_of_weightedEntropy hne hG hε hκ' hc hd (fun _ => A)
    (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b) hw

omit [DecidableEq α] in
/-- **Absolute convergence of the local terms**: under the hypotheses of
`indepPartitionFunction_eq_normedSpaceExp_of_entropy`, for every grouping key `key` (for instance
`supp`, or the identity when the polymers are block sets) and every `Y`, the series
`∑ₙ ‖localClusterTerm key w Λ Y n‖` converges. -/
theorem summable_localClusterTerm_of_weightedEntropy [NormOneClass 𝔸] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y) (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) {B' : Type*} [DecidableEq B']
    (key : α → Finset B') (Y : Finset B') :
    Summable fun n => ‖G.localClusterTerm key w Λ Y n‖ := by
  classical
  have hKP := KoteckyPreissCriterion.comap_val_of_weightedEntropy G supp d hne hG hε ω hent
  have h := hKP.summable_localClusterTerm (fun x : Λ => key x)
    (fun x => norm_le_sizeMajorant hd hε hκ' hc (hw x x.2)) univ Y
  simp_rw [localClusterTerm_comap_val] at h
  exact h

omit [DecidableEq α] in
/-- **Absolute convergence of the local terms**: under the hypotheses of
`indepPartitionFunction_eq_normedSpaceExp_of_entropy`, for every grouping key `key` (for instance
`supp`, or the identity when the polymers are block sets) and every `Y`, the series
`∑ₙ ‖localClusterTerm key w Λ Y n‖` converges. -/
theorem summable_localClusterTerm_of_entropy [NormOneClass 𝔸] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) {B' : Type*} [DecidableEq B']
    (key : α → Finset B') (Y : Finset B') :
    Summable fun n => ‖G.localClusterTerm key w Λ Y n‖ :=
  summable_localClusterTerm_of_weightedEntropy hne hG hε hκ' hc hd (fun _ => A)
    (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b) hw key Y

omit [DecidableEq α] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] in
/-- **Summability of the absolute local terms**: under the entropy estimate on `Λ`, for every
grouping key and every `Y`, the absolute local terms of the majorant `ε e^{-κ d (supp x)}` form a
summable series. -/
theorem summable_localClusterTermAbs_of_weightedEntropy {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y) (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) {B' : Type*}
    [DecidableEq B'] (key : α → Finset B') (Y : Finset B') :
    Summable fun n =>
      G.localClusterTermAbs key (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n := by
  classical
  have hKP := KoteckyPreissCriterion.comap_val_of_weightedEntropy G supp d hne hG hε ω hent
  have hm : ∀ x : α, ε * Real.exp (-κ * d (supp x)) ≤ sizeMajorant supp d ε κ κ' c x := fun x =>
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hκ' (add_nonneg (hd _) hc)))
  have h := Summable.of_nonneg_of_le (fun n => localClusterTermAbs_nonneg (G := G.comap
    ((↑) : Λ → α)) (fun x : Λ => key x) (κ := fun x : Λ => ε * Real.exp (-κ * d (supp x)))
      (fun x _ => by positivity) Y n)
    (fun n => (localClusterTermAbs_mono (G := G.comap ((↑) : Λ → α)) (fun x : Λ => key x)
      (fun x _ => by positivity) (fun x _ => hm x) Y n).trans
        (localClusterTermAbs_le_clusterWeight (G := G.comap ((↑) : Λ → α)) (fun x : Λ => key x)
          (fun x _ => sizeMajorant_nonneg supp d hε x) Y n))
    (hKP.summable_clusterWeight (fun x => sizeMajorant_nonneg supp d hε x) univ univ)
  simp_rw [localClusterTermAbs_comap_val G key (fun x => ε * Real.exp (-κ * d (supp x)))] at h
  exact h

omit [DecidableEq α] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] in
/-- **Summability of the absolute local terms**: under the entropy estimate on `Λ`, for every
grouping key and every `Y`, the absolute local terms of the majorant `ε e^{-κ d (supp x)}` form a
summable series. -/
theorem summable_localClusterTermAbs_of_entropy {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) {B' : Type*}
    [DecidableEq B'] (key : α → Finset B') (Y : Finset B') :
    Summable fun n =>
      G.localClusterTermAbs key (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n :=
  summable_localClusterTermAbs_of_weightedEntropy hne hG hε hκ' hc hd (fun _ => A)
    (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b) key Y

/-- **The cluster expansion of a finite family of polymers with a size** (CMP 116 (2.11)–(2.12)),
with activities in a commutative complex Banach algebra: under (G1), (G2) on `Λ`,
`‖w x‖ ≤ ε e^{-κ d (supp x)}` on `Λ`, `κ ≥ κ' + κ₀ + c₁` and `ε K₀ e^{c₁ + κ' c} ≤ 1`, the
partition function is `Z_Λ = exp (∑ₙ clusterTerm n)`. -/
theorem indepPartitionFunction_eq_normedSpaceExp_of_size [NormOneClass 𝔸] [CompleteSpace 𝔸]
    [DecidableRel G.Adj] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    G.indepPartitionFunction w Λ = NormedSpace.exp (∑' n, G.clusterTerm w Λ n) :=
  indepPartitionFunction_eq_normedSpaceExp_of_entropy hne hG hε hκ' hc hd
    (sum_sizeMajorant_mul_exp_le_of_forall_mem supp d hε hd hG1 hG2 hκ hA) hw

/-- **The cluster expansion of a finite family of polymers with a size** (CMP 116 (2.11)–(2.12)):
under (G1), (G2) on `Λ`, `‖w x‖ ≤ ε e^{-κ d (supp x)}` on `Λ`, `κ ≥ κ' + κ₀ + c₁` and
`ε K₀ e^{c₁ + κ' c} ≤ 1`, the partition function is `Z_Λ = exp (∑ₙ clusterTerm n)`. -/
theorem indepPartitionFunction_eq_exp_of_size [DecidableRel G.Adj] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) {w : α → ℂ}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    G.indepPartitionFunction w Λ = Complex.exp (∑' n, G.clusterTerm w Λ n) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact indepPartitionFunction_eq_normedSpaceExp_of_size hne hG hε hκ' hc hd hG1 hG2 hκ hA hw

omit [DecidableEq α] in
/-- **The local decomposition for a finite family of polymers with a size, from the entropy
estimate**: under the hypotheses of `indepPartitionFunction_eq_normedSpaceExp_of_entropy`, the
cluster series is the sum of the local terms `P(Y)` over the sets `Y` of blocks covered by `Λ`. -/
theorem tsum_clusterTerm_eq_sum_localClusterSum_of_weightedEntropy [NormOneClass 𝔸] [CompleteSpace
    𝔸]
    {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y) (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    ∑' n, G.clusterTerm w Λ n = ∑ Y ∈ (Λ.biUnion supp).powerset, G.localClusterSum supp w Λ Y := by
  classical
  have hKP := KoteckyPreissCriterion.comap_val_of_weightedEntropy G supp d hne hG hε ω hent
  have h := hKP.tsum_clusterTerm_eq_sum_localClusterSum (fun x : Λ => supp x)
    (fun x => norm_le_sizeMajorant hd hε hκ' hc (hw x x.2)) univ
  simp_rw [clusterTerm_comap_val, localClusterSum_comap_val, biUnion_univ_comap_val] at h
  exact h

omit [DecidableEq α] in
/-- **The local decomposition for a finite family of polymers with a size, from the entropy
estimate**: under the hypotheses of `indepPartitionFunction_eq_normedSpaceExp_of_entropy`, the
cluster series is the sum of the local terms `P(Y)` over the sets `Y` of blocks covered by `Λ`. -/
theorem tsum_clusterTerm_eq_sum_localClusterSum_of_entropy [NormOneClass 𝔸] [CompleteSpace 𝔸]
    {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    ∑' n, G.clusterTerm w Λ n = ∑ Y ∈ (Λ.biUnion supp).powerset, G.localClusterSum supp w Λ Y :=
  tsum_clusterTerm_eq_sum_localClusterSum_of_weightedEntropy hne hG hε hκ' hc hd (fun _ => A)
    (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b) hw

omit [DecidableEq α] in
/-- **The local decomposition for a finite family of polymers with a size** (CMP 116 (2.13)):
under the hypotheses of `indepPartitionFunction_eq_exp_of_size`, the cluster series is the sum of
the local terms `P(Y)` over the sets `Y` of blocks covered by `Λ`. -/
theorem tsum_clusterTerm_eq_sum_localClusterSum_of_size [NormOneClass 𝔸] [CompleteSpace 𝔸]
    {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    ∑' n, G.clusterTerm w Λ n = ∑ Y ∈ (Λ.biUnion supp).powerset, G.localClusterSum supp w Λ Y :=
  tsum_clusterTerm_eq_sum_localClusterSum_of_entropy hne hG hε hκ' hc hd
    (sum_sizeMajorant_mul_exp_le_of_forall_mem supp d hε hd hG1 hG2 hκ hA) hw

omit [DecidableEq α] in
/-- **The absolute local terms of a finite family of polymers with a size, from the entropy
estimate**: under the hypotheses of
`sum_tsum_norm_localClusterTerm_mul_exp_le_of_entropy_of_forall_mem` other than the activities,
the absolute local series of the majorant `ε e^{-κ d (supp x)}` satisfy
`∑_{Y ∋ b} (∑ₙ P_n^{abs}(Y)) e^{κ' d Y} ≤ A e^{-κ' c}`. -/
theorem sum_tsum_localClusterTermAbs_mul_exp_le_of_weightedEntropy_of_forall_mem {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, G.localClusterTermAbs supp (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n) *
          Real.exp (κ' * d Y) ≤ ω b * Real.exp (-(κ' * c)) := by
  classical
  have hent' : ∀ (b : B) (s : Finset Λ), ∑ x ∈ s with b ∈ supp x.1,
      sizeMajorant supp d ε κ κ' c x.1 * Real.exp (∑ b' ∈ supp x.1, ω b') ≤ ω b := fun b s =>
    (sum_subtype_filter_le supp
      (fun x => mul_nonneg (sizeMajorant_nonneg supp d hε x) (Real.exp_pos _).le) b s).trans
        (hent b)
  have h := sum_tsum_localClusterTermAbs_mul_exp_le_of_weightedEntropy
    (G := G.comap ((↑) : Λ → α))
    (fun x : Λ => supp x) d (fun x => hne x x.2) (fun x y h => hG x x.2 y y.2 h) hε hκ' hc hd
    (fun n X hX => by
      rw [clusterGraph_comap_comp G _ Subtype.val_injective] at hX
      exact hG3 n (fun i => X i) (fun i => (X i).2) hX)
    ω hent' univ b
  simp_rw [localClusterTermAbs_comap_val G supp (fun x => ε * Real.exp (-κ * d (supp x))),
    biUnion_univ_comap_val] at h
  exact h

omit [DecidableEq α] in
/-- **The absolute local terms of a finite family of polymers with a size, from the entropy
estimate**: under the hypotheses of
`sum_tsum_norm_localClusterTerm_mul_exp_le_of_entropy_of_forall_mem` other than the activities,
the absolute local series of the majorant `ε e^{-κ d (supp x)}` satisfy
`∑_{Y ∋ b} (∑ₙ P_n^{abs}(Y)) e^{κ' d Y} ≤ A e^{-κ' c}`. -/
theorem sum_tsum_localClusterTermAbs_mul_exp_le_of_entropy_of_forall_mem {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, G.localClusterTermAbs supp (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n) *
          Real.exp (κ' * d Y) ≤ A * Real.exp (-(κ' * c)) :=
  sum_tsum_localClusterTermAbs_mul_exp_le_of_weightedEntropy_of_forall_mem hne hG hε hκ' hc hd hG3
    (fun _ => A) (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b)
    b

omit [DecidableEq α] in
/-- **The localized cluster expansion for a finite family of polymers with a size, from the
entropy estimate, absolutely**: if the polymers of `Λ` have nonempty supports, overlapping when
incompatible, `∑_{x ∈ Λ, b ∈ supp x} sizeMajorant x e^{A #supp x} ≤ A` for every block `b`, (G3)
`d (⋃ᵢ supp (X i)) ≤ ∑ᵢ d (supp (X i)) + c n` for connected clusters of `n + 1` polymers of `Λ`, and
`‖w x‖ ≤ ε e^{-κ d (supp x)}` on `Λ`, then `∑_{Y ∋ b} (∑ₙ ‖P_n(Y)‖) e^{κ' d Y} ≤ ω b e^{-κ' c}`. -/
theorem sum_tsum_norm_localClusterTerm_mul_exp_le_of_weightedEntropy_of_forall_mem [NormOneClass 𝔸]
    {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, ‖G.localClusterTerm supp w Λ Y n‖) * Real.exp (κ' * d Y) ≤
          ω b * Real.exp (-(κ' * c)) := by
  classical
  have hent' : ∀ (b : B) (s : Finset Λ), ∑ x ∈ s with b ∈ supp x.1,
      sizeMajorant supp d ε κ κ' c x.1 * Real.exp (∑ b' ∈ supp x.1, ω b') ≤ ω b := fun b s =>
    (sum_subtype_filter_le supp
      (fun x => mul_nonneg (sizeMajorant_nonneg supp d hε x) (Real.exp_pos _).le) b s).trans
        (hent b)
  have h := sum_tsum_norm_localClusterTerm_mul_exp_le_of_weightedEntropy
    (G := G.comap ((↑) : Λ → α))
    (fun x : Λ => supp x) d (fun x => hne x x.2) (fun x y h => hG x x.2 y y.2 h) hε hκ' hc hd
    (fun n X hX => by
      rw [clusterGraph_comap_comp G _ Subtype.val_injective] at hX
      exact hG3 n (fun i => X i) (fun i => (X i).2) hX)
    ω hent' (w := fun x => w x) (fun x => hw x x.2) univ b
  simp_rw [localClusterTerm_comap_val, biUnion_univ_comap_val] at h
  exact h

omit [DecidableEq α] in
/-- **The localized cluster expansion for a finite family of polymers with a size, from the
entropy estimate, absolutely**: if the polymers of `Λ` have nonempty supports, overlapping when
incompatible, `∑_{x ∈ Λ, b ∈ supp x} sizeMajorant x e^{A #supp x} ≤ A` for every block `b`, (G3)
`d (⋃ᵢ supp (X i)) ≤ ∑ᵢ d (supp (X i)) + c n` for connected clusters of `n + 1` polymers of `Λ`, and
`‖w x‖ ≤ ε e^{-κ d (supp x)}` on `Λ`, then `∑_{Y ∋ b} (∑ₙ ‖P_n(Y)‖) e^{κ' d Y} ≤ A e^{-κ' c}`. -/
theorem sum_tsum_norm_localClusterTerm_mul_exp_le_of_entropy_of_forall_mem [NormOneClass 𝔸]
    {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, ‖G.localClusterTerm supp w Λ Y n‖) * Real.exp (κ' * d Y) ≤
          A * Real.exp (-(κ' * c)) :=
  sum_tsum_norm_localClusterTerm_mul_exp_le_of_weightedEntropy_of_forall_mem hne hG hε hκ' hc hd hG3
    (fun _ => A) (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b)
    hw
    b

omit [DecidableEq α] in
/-- **The localized cluster expansion for a finite family of polymers with a size, from the
entropy estimate**: under the hypotheses of
`sum_tsum_norm_localClusterTerm_mul_exp_le_of_entropy_of_forall_mem`,
`∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c}`. -/
theorem sum_norm_localClusterSum_mul_exp_le_of_weightedEntropy_of_forall_mem [NormOneClass 𝔸]
    {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        ‖G.localClusterSum supp w Λ Y‖ * Real.exp (κ' * d Y) ≤ ω b * Real.exp (-(κ' * c)) :=
  le_trans (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm
    (summable_localClusterTerm_of_weightedEntropy hne hG hε hκ' hc hd ω hent hw supp Y))
      (Real.exp_pos _).le)
    (sum_tsum_norm_localClusterTerm_mul_exp_le_of_weightedEntropy_of_forall_mem hne hG hε hκ' hc
      hd hG3 ω hent hw b)

omit [DecidableEq α] in
/-- **The localized cluster expansion for a finite family of polymers with a size, from the
entropy estimate**: under the hypotheses of
`sum_tsum_norm_localClusterTerm_mul_exp_le_of_entropy_of_forall_mem`,
`∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c}`. -/
theorem sum_norm_localClusterSum_mul_exp_le_of_entropy_of_forall_mem [NormOneClass 𝔸]
    {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        ‖G.localClusterSum supp w Λ Y‖ * Real.exp (κ' * d Y) ≤ A * Real.exp (-(κ' * c)) :=
  sum_norm_localClusterSum_mul_exp_le_of_weightedEntropy_of_forall_mem hne hG hε hκ' hc hd hG3
    (fun _ => A) (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b)
    hw b

omit [DecidableEq α] in
/-- **The localized cluster expansion for a finite family of polymers with a size** (CMP 116
(2.39)–(2.41), with the corrections of [CA] II (d2), (d3)): if the polymers of `Λ` have nonempty
supports, overlapping when incompatible, and satisfy

* (G1) `#supp x ≤ c₁ (1 + d (supp x))`,
* (G2) `∑_{x ∈ Λ, b ∈ supp x} e^{-κ₀ d (supp x)} ≤ K₀` for every block `b`,
* (G3) `d (⋃ᵢ supp (X i)) ≤ ∑ᵢ d (supp (X i)) + c n` for connected clusters of `n + 1` polymers
  of `Λ`,

and `‖w x‖ ≤ ε e^{-κ d (supp x)}` on `Λ`, `κ ≥ κ' + κ₀ + c₁`, `A = ε K₀ e^{c₁ + κ' c} ≤ 1`, then
`∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c}`. No local finiteness of `G` is needed. -/
theorem sum_norm_localClusterSum_mul_exp_le_of_size_of_forall_mem [NormOneClass 𝔸]
    {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        ‖G.localClusterSum supp w Λ Y‖ * Real.exp (κ' * d Y) ≤
      ε * K₀ * Real.exp (c₁ + κ' * c) * Real.exp (-(κ' * c)) :=
  sum_norm_localClusterSum_mul_exp_le_of_entropy_of_forall_mem hne hG hε hκ' hc hd hG3
    (sum_sizeMajorant_mul_exp_le_of_forall_mem supp d hε hd hG1 hG2 hκ hA) hw b

omit [DecidableEq α] in
/-- **The bound on each local term, from the weighted entropy estimate**: under the hypotheses of
`sum_norm_localClusterSum_mul_exp_le_of_weightedEntropy_of_forall_mem`, every `Y` containing a
block `b` has `‖P(Y)‖ ≤ ω b e^{-κ' c} e^{-κ' d Y}`. -/
theorem norm_localClusterSum_le_of_weightedEntropy [NormOneClass 𝔸] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) (ω : B → ℝ)
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) {Y : Finset B} {b : B} (hb : b ∈ Y) :
    ‖G.localClusterSum supp w Λ Y‖ ≤ ω b * Real.exp (-(κ' * c)) * Real.exp (-(κ' * d Y)) := by
  have hω0 : 0 ≤ ω b := (sum_nonneg fun x _ =>
    mul_nonneg (sizeMajorant_nonneg supp d hε x) (Real.exp_pos _).le).trans (hent b)
  by_cases hYΛ : Y ⊆ Λ.biUnion supp
  · have h := sum_norm_localClusterSum_mul_exp_le_of_weightedEntropy_of_forall_mem hne hG hε hκ'
      hc hd hG3 ω hent hw b
    have hterm := single_le_sum (f := fun Y => ‖G.localClusterSum supp w Λ Y‖ *
        Real.exp (κ' * d Y)) (s := (Λ.biUnion supp).powerset.filter (b ∈ ·))
      (fun _ _ => by positivity) (mem_filter.2 ⟨mem_powerset.2 hYΛ, hb⟩)
    rw [Real.exp_neg (κ' * d Y), ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hterm.trans h
  · rw [localClusterSum_eq_zero_of_not_subset _ _ _ hYΛ, norm_zero]
    positivity

omit [DecidableEq α] in
/-- **The bound on each local term, from the entropy estimate**: under the hypotheses of
`sum_norm_localClusterSum_mul_exp_le_of_entropy_of_forall_mem`, every nonempty `Y` has
`‖P(Y)‖ ≤ A e^{-κ' c} e^{-κ' d Y}`: the weighted bound with the constant budget `A`. -/
theorem norm_localClusterSum_le_of_entropy [NormOneClass 𝔸] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) {A : ℝ}
    (hent : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) {Y : Finset B} (hY : Y.Nonempty) :
    ‖G.localClusterSum supp w Λ Y‖ ≤ A * Real.exp (-(κ' * c)) * Real.exp (-(κ' * d Y)) :=
  norm_localClusterSum_le_of_weightedEntropy hne hG hε hκ' hc hd hG3 (fun _ => A)
    (fun b => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b) hw
      hY.choose_spec

omit [DecidableEq α] in
/-- **The bound on each local term** (CMP 116 (2.41)): under the hypotheses of
`sum_norm_localClusterSum_mul_exp_le_of_size_of_forall_mem`, every nonempty `Y` has
`‖P(Y)‖ ≤ ε K₀ e^{c₁} e^{-κ' d Y}`. -/
theorem norm_localClusterSum_le_of_size [NormOneClass 𝔸] {Λ : Finset α}
    (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, X i ∈ Λ) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) {w : α → 𝔸}
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) {Y : Finset B} (hY : Y.Nonempty) :
    ‖G.localClusterSum supp w Λ Y‖ ≤ ε * K₀ * Real.exp c₁ * Real.exp (-(κ' * d Y)) := by
  have h := norm_localClusterSum_le_of_entropy hne hG hε hκ' hc hd hG3
    (sum_sizeMajorant_mul_exp_le_of_forall_mem supp d hε hd hG1 hG2 hκ hA) hw hY
  rwa [mul_assoc _ (Real.exp _) (Real.exp (-(κ' * c))), ← Real.exp_add,
    add_neg_cancel_right] at h

end Size

end SimpleGraph
