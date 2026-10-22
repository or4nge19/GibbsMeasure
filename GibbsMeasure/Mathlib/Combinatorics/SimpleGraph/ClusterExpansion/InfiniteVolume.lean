/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Family
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Infinite-volume local terms of a polymer gas

Let `G : SimpleGraph α` be the incompatibility graph of a polymer gas whose polymers `x : α` have
supports `supp x : Finset B`, with complex activities `w : α → ℂ`. The polymer type `α` may be
infinite and `G` need not be locally finite (on `ℤᵈ` infinitely many localization domains share a
cube with a given one). The **infinite-volume local term** of a finite set `Y` of blocks is the sum
over *all* clusters of polymers of `α` whose supports cover exactly `Y`,

`𝐄(Y) = G.infiniteLocalClusterSum supp w Y = ∑ₙ (n!)⁻¹ ∑_{X, ⋃ᵢ supp (X i) = Y} φᵀ(X) ∏ᵢ w (X i)`

over tuples `X : Fin n → α` (Bałaban's `𝐄(Y)` on `ℤᵈ`, CMP 116 (2.13), with no volume). Only
the *active* polymers, those with `w x ≠ 0`, contribute, and every polymer of a cluster with
union `Y` is supported in `Y`.

* `SimpleGraph.infiniteLocalClusterSum_eq_localClusterSum`: **locality**: for every finite family
  `Λ` containing the active polymers supported in `Y`, the finite-volume local term
  `G.localClusterSum supp w Λ Y` is `G.infiniteLocalClusterSum supp w Y`. No convergence is
  needed; the identity holds order by order.
* `SimpleGraph.sum_localClusterSum_eq_sum_infiniteLocalClusterSum`: **the gas in a volume**: if
  `Λ` consists of polymers supported in `V` and contains the active polymers supported in `V`,
  then `∑_{Y ⊆ ⋃ Λ} G.localClusterSum supp w Λ Y = ∑_{Y ⊆ V} G.infiniteLocalClusterSum supp w Y`.
  For polymers with a size this is `Z_V = exp ∑_{Y ⊆ V} 𝐄(Y)`, the log-free form of
  `log Z_V = ∑_{Y ⊆ V} 𝐄(Y)`
  (`SimpleGraph.indepPartitionFunction_eq_exp_sum_infiniteLocalClusterSum_of_size`): the gas in
  a volume has no boundary term in its local terms.
* `SimpleGraph.infiniteLocalClusterSum_empty`: `𝐄(∅) = 0` when active polymers have nonempty
  supports.
* `SimpleGraph.summable_norm_infiniteLocalClusterSum_sigma`,
  `SimpleGraph.hasSum_infiniteLocalClusterSum_sigma`: **absolute summability**: if a finite family
  containing the active polymers supported in `Y` satisfies the Kotecký–Preiss criterion, the
  weights of all clusters with union `Y` (indexed by `Σ n, {X : Fin n → α // ⋃ᵢ supp (X i) = Y}`)
  are absolutely summable, with sum `𝐄(Y)`.
* `SimpleGraph.infiniteLocalClusterSum_ofReal`: real activities give real local terms.
* `SimpleGraph.infiniteLocalClusterSum_equiv`, `SimpleGraph.infiniteLocalClusterSum_vadd`:
  **covariance**: an isomorphism of polymer gases (a bijection of polymers preserving
  incompatibility and activities, carrying supports along an injection of blocks) preserves the
  local terms; activities invariant under a group acting by graph automorphisms give invariant
  local terms.
* `SimpleGraph.localClusterSum_image`: the same, for a map that is injective on a finite family
  and carries supports along a map of blocks injective on the blocks involved (the form needed to
  compare a torus with `ℤᵈ`).
* `SimpleGraph.sum_norm_infiniteLocalClusterSum_mul_le` and its corollaries: **transfer of
  rooted bounds**: if the finite-volume rooted bound `∑_{Y ∋ b} ‖P_Λ(Y)‖ g(Y) ≤ C` holds for
  every finite family `Λ` of active polymers, and only finitely many active polymers are supported
  in each `Y`, then `∑_{Y ∋ b} ‖𝐄(Y)‖ g(Y) ≤ C`, the sum being over all finite `Y ∋ b`
  (`summable_norm_infiniteLocalClusterSum_mul`, `tsum_norm_infiniteLocalClusterSum_mul_le`).
* For polymers with a size (G1)–(G3) (`ClusterExpansion/Family.lean`):
  `SimpleGraph.finite_setOf_supp_subset_of_size` (finitely many active polymers in each `Y`, from
  (G2)), `SimpleGraph.tsum_norm_infiniteLocalClusterSum_mul_exp_le_of_size`
  (`∑_{Y ∋ b} ‖𝐄(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c}`, CMP 116 (2.39)–(2.40) in infinite volume) and
  `SimpleGraph.norm_infiniteLocalClusterSum_le_of_size` (`‖𝐄(Y)‖ ≤ ε K₀ e^{c₁} e^{-κ' d Y}`,
  (2.41)).
* For a locally finite graph under the Kotecký–Preiss criterion, with incompatibility of
  overlapping supports: `SimpleGraph.finite_setOf_supp_subset` and
  `SimpleGraph.KoteckyPreissCriterion.tsum_norm_infiniteLocalClusterSum_mul_exp_le`
  (`∑_{Y ∋ b} ‖𝐄(Y)‖ e^{g Y} ≤ a x₀` for every `x₀` with `b ∈ supp x₀`).
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {α B : Type*} (G : SimpleGraph α) [DecidableEq B] (supp : α → Finset B)

/-- The clusters of order `n`, of all polymers of `α`, whose supports cover exactly `Y`. -/
def infiniteLocalClusterTerm (w : α → ℂ) (Y : Finset B) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑' X : {X : Fin n → α // univ.biUnion (fun i => supp (X i)) = Y},
    (G.clusterCoeff X.1 : ℂ) * ∏ i, w (X.1 i)

/-- The **infinite-volume local term** `𝐄(Y)` of the polymer gas: all clusters, of any order and
of all polymers of `α`, whose supports cover exactly `Y` (CMP 116 (2.13), with no volume). -/
def infiniteLocalClusterSum (w : α → ℂ) (Y : Finset B) : ℂ :=
  ∑' n, G.infiniteLocalClusterTerm supp w Y n

variable {G supp}

/-! ### Locality -/

/-- **Locality at a fixed order**: if `Λ` contains every active polymer supported in `Y`, the
clusters of order `n` of `Λ` with union `Y` are all the clusters of order `n` with union `Y`. -/
theorem infiniteLocalClusterTerm_eq_localClusterTerm {w : α → ℂ} {Λ : Finset α} {Y : Finset B}
    (hΛ : ∀ x, supp x ⊆ Y → w x ≠ 0 → x ∈ Λ) (n : ℕ) :
    G.infiniteLocalClusterTerm supp w Y n = G.localClusterTerm supp w Λ Y n := by
  unfold infiniteLocalClusterTerm
  rw [localClusterTerm_eq_mul]
  congr 1
  refine (_root_.tsum_subtype {X : Fin n → α | univ.biUnion (fun i => supp (X i)) = Y}
    (fun X => (G.clusterCoeff X : ℂ) * ∏ i, w (X i))).trans ?_
  rw [tsum_eq_sum (s := (Fintype.piFinset fun _ : Fin n => Λ).filter
    (fun X => univ.biUnion (fun i => supp (X i)) = Y))]
  · refine sum_congr rfl fun X hX => ?_
    exact Set.indicator_of_mem (s := {X : Fin n → α | univ.biUnion (fun i => supp (X i)) = Y})
      (mem_filter.1 hX).2 _
  · intro X hX
    by_cases hXY : univ.biUnion (fun i => supp (X i)) = Y
    · rw [Set.indicator_of_mem (s := {X : Fin n → α | univ.biUnion (fun i => supp (X i)) = Y})
        hXY]
      obtain ⟨i, hi⟩ := not_forall.1 fun h : ∀ i, X i ∈ Λ =>
        hX (mem_filter.2 ⟨Fintype.mem_piFinset.2 h, hXY⟩)
      have hsub : supp (X i) ⊆ Y := hXY ▸ subset_biUnion_of_mem (fun i => supp (X i)) (mem_univ i)
      have hwi : w (X i) = 0 := by
        by_contra hne
        exact hi (hΛ _ hsub hne)
      rw [prod_eq_zero (mem_univ i) hwi, mul_zero]
    · exact Set.indicator_of_notMem
        (s := {X : Fin n → α | univ.biUnion (fun i => supp (X i)) = Y}) hXY _

/-- **Locality**: if the finite family `Λ` contains every active polymer supported in `Y`, its
local term at `Y` is the infinite-volume one. -/
theorem infiniteLocalClusterSum_eq_localClusterSum {w : α → ℂ} {Λ : Finset α} {Y : Finset B}
    (hΛ : ∀ x, supp x ⊆ Y → w x ≠ 0 → x ∈ Λ) :
    G.infiniteLocalClusterSum supp w Y = G.localClusterSum supp w Λ Y :=
  tsum_congr (infiniteLocalClusterTerm_eq_localClusterTerm hΛ)

/-- The local terms of the empty family vanish. -/
theorem localClusterSum_empty (w : α → ℂ) (Y : Finset B) :
    G.localClusterSum supp w ∅ Y = 0 := by
  unfold localClusterSum
  convert tsum_zero with n
  simp only [localClusterTerm_eq_mul]
  rcases n with _ | n
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun X _ => ?_)
    rw [clusterCoeff_of_isEmpty, Int.cast_zero, zero_mul]
  · have : (Fintype.piFinset fun _ : Fin (n + 1) => (∅ : Finset α)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro X hX
      exact notMem_empty _ (Fintype.mem_piFinset.1 hX 0)
    rw [this, filter_empty, sum_empty, mul_zero]

/-- `𝐄(∅) = 0` when active polymers have nonempty supports. -/
theorem infiniteLocalClusterSum_empty {w : α → ℂ} (hne : ∀ x, w x ≠ 0 → (supp x).Nonempty) :
    G.infiniteLocalClusterSum supp w ∅ = 0 := by
  rw [infiniteLocalClusterSum_eq_localClusterSum (Λ := ∅) fun x hx hw => ?_,
    localClusterSum_empty]
  obtain ⟨b, hb⟩ := hne x hw
  exact absurd (hx hb) (notMem_empty b)

/-- **The gas in a volume.** If the polymers of `Λ` are supported in `V` and `Λ` contains every
active polymer supported in `V`, the local decomposition of the cluster series of `Λ` is the sum of
the infinite-volume local terms of the subsets of `V`: there is no boundary term. -/
theorem sum_localClusterSum_eq_sum_infiniteLocalClusterSum {w : α → ℂ} {Λ : Finset α}
    {V : Finset B} (hΛV : ∀ x ∈ Λ, supp x ⊆ V) (hVΛ : ∀ x, supp x ⊆ V → w x ≠ 0 → x ∈ Λ) :
    ∑ Y ∈ (Λ.biUnion supp).powerset, G.localClusterSum supp w Λ Y =
      ∑ Y ∈ V.powerset, G.infiniteLocalClusterSum supp w Y := by
  have hsub : (Λ.biUnion supp).powerset ⊆ V.powerset :=
    powerset_mono.2 (biUnion_subset.2 hΛV)
  rw [sum_subset hsub fun Y _ hY =>
    localClusterSum_eq_zero_of_not_subset G supp w fun h => hY (mem_powerset.2 h)]
  refine sum_congr rfl fun Y hY => (infiniteLocalClusterSum_eq_localClusterSum
    fun x hx hw => hVΛ x (hx.trans (mem_powerset.1 hY)) hw).symm



/-! ### Absolute summability over all clusters -/

section Summability

variable [DecidableEq α] [DecidableRel G.Adj] {w : α → ℂ} {Λ : Finset α} {Y : Finset B}

/-- **The infinite-volume local term is absolutely summable over clusters.** If the finite family
`Λ` contains every active polymer supported in `Y` and the graph restricted to `Λ` satisfies the
Kotecký–Preiss criterion for a majorant `κ ≥ ‖w‖`, the weights `(n!)⁻¹ φᵀ(X) ∏ᵢ w (X i)` of all
clusters `X : Fin n → α`, of all orders `n`, with union `Y`, are absolutely summable. -/
theorem summable_norm_infiniteLocalClusterSum_sigma (hΛ : ∀ x, supp x ⊆ Y → w x ≠ 0 → x ∈ Λ)
    {κ a : Λ → ℝ} (h : (G.comap ((↑) : Λ → α)).KoteckyPreissCriterion κ a)
    (hw : ∀ x : Λ, ‖w x‖ ≤ κ x) :
    Summable fun c : (Σ n, {X : Fin n → α // univ.biUnion (fun i => supp (X i)) = Y}) =>
      ‖(c.1.factorial : ℂ)⁻¹ * ((G.clusterCoeff c.2.1 : ℂ) * ∏ i, w (c.2.1 i))‖ := by
  have hκ : ∀ x, 0 ≤ κ x := fun x => (norm_nonneg _).trans (hw x)
  set P : ∀ n, (Fin n → α) → Prop := fun n X => univ.biUnion (fun i => supp (X i)) = Y
  set f : ∀ n, (Fin n → α) → ℝ := fun n X =>
    ‖(n.factorial : ℂ)⁻¹ * ((G.clusterCoeff X : ℂ) * ∏ i, w (X i))‖
  -- clusters with union `Y` leaving `Λ` have zero weight
  have hzero : ∀ n (X : Fin n → α), P n X → X ∉ Fintype.piFinset (fun _ : Fin n => Λ) →
      f n X = 0 := by
    intro n X hXY hX
    obtain ⟨i, hi⟩ := not_forall.1 fun h' : ∀ i, X i ∈ Λ => hX (Fintype.mem_piFinset.2 h')
    have hsub : supp (X i) ⊆ Y := hXY ▸ subset_biUnion_of_mem (fun i => supp (X i)) (mem_univ i)
    have hwi : w (X i) = 0 := by_contra fun hne => hi (hΛ _ hsub hne)
    have hp : ∏ i, w (X i) = 0 := prod_eq_zero (mem_univ i) hwi
    simp only [f, hp, mul_zero, norm_zero]
  have hind : ∀ n, Summable ({X | P n X}.indicator (f n)) := fun n =>
    summable_of_ne_finset_zero (s := Fintype.piFinset fun _ : Fin n => Λ) fun X hX => by
      by_cases hXY : P n X
      · rw [Set.indicator_of_mem (s := {X | P n X}) hXY]
        exact hzero n X hXY hX
      · exact Set.indicator_of_notMem (s := {X | P n X}) hXY _
  have hfib : ∀ n, Summable fun X : {X : Fin n → α // P n X} => f n X := fun n =>
    (summable_subtype_iff_indicator (s := {X | P n X})).2 (hind n)
  have htsum : ∀ n, ∑' X : {X : Fin n → α // P n X}, f n X ≤
      (G.comap ((↑) : Λ → α)).clusterWeight κ univ univ n := by
    intro n
    rcases n with _ | n
    · rw [clusterWeight_zero]
      have h0 : ∀ X : {X : Fin 0 → α // P 0 X}, f 0 X = 0 := fun X => by
        simp [f, clusterCoeff_of_isEmpty]
      rw [tsum_congr h0, tsum_zero]
    calc ∑' X : {X : Fin (n + 1) → α // P (n + 1) X}, f (n + 1) X
        = ∑' X, {X | P (n + 1) X}.indicator (f (n + 1)) X :=
          _root_.tsum_subtype {X | P (n + 1) X} (f (n + 1))
      _ = ∑ X ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Λ),
            {X | P (n + 1) X}.indicator (f (n + 1)) X := tsum_eq_sum fun X hX => by
          by_cases hXY : P (n + 1) X
          · rw [Set.indicator_of_mem (s := {X | P (n + 1) X}) hXY]
            exact hzero _ X hXY hX
          · exact Set.indicator_of_notMem (s := {X | P (n + 1) X}) hXY _
      _ ≤ ∑ X ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Λ),
            ((n + 1).factorial : ℝ)⁻¹ * (|(G.clusterCoeff X : ℝ)| * ∏ i, ‖w (X i)‖) := by
          refine sum_le_sum fun X _ => ?_
          by_cases hXY : P (n + 1) X
          · rw [Set.indicator_of_mem (s := {X | P (n + 1) X}) hXY]
            simp only [f, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_intCast,
              norm_prod]
            exact le_rfl
          · rw [Set.indicator_of_notMem (s := {X | P (n + 1) X}) hXY]
            positivity
      _ = ∑ X' : Fin (n + 1) → Λ, ((n + 1).factorial : ℝ)⁻¹ *
            (|((G.comap ((↑) : Λ → α)).clusterCoeff X' : ℝ)| * ∏ i, ‖w (X' i)‖) := by
          rw [sum_piFinset_eq_sum_subtype Λ]
          refine sum_congr rfl fun X' _ => ?_
          rw [clusterCoeff_comap G _ Subtype.val_injective]
          rfl
      _ ≤ ∑ X' : Fin (n + 1) → Λ, ((n + 1).factorial : ℝ)⁻¹ *
            (|((G.comap ((↑) : Λ → α)).clusterCoeff X' : ℝ)| * ∏ i, κ (X' i)) :=
          sum_le_sum fun X' _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hw (X' i)) (abs_nonneg _))
            (by positivity)
      _ = (G.comap ((↑) : Λ → α)).clusterWeight κ univ univ (n + 1) := by
          rw [clusterWeight, mul_sum, Fintype.piFinset_univ,
            filter_true_of_mem fun X' _ => ⟨0, mem_univ _⟩]
  rw [summable_sigma_of_nonneg fun _ => norm_nonneg _]
  exact ⟨hfib, Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) htsum
    (h.summable_clusterWeight hκ univ univ)⟩

/-- **The infinite-volume local term as a sum over all clusters**: under the hypotheses of
`summable_norm_infiniteLocalClusterSum_sigma`, `𝐄(Y)` is the (absolutely convergent) sum of the
weights `(n!)⁻¹ φᵀ(X) ∏ᵢ w (X i)` of all clusters `X` with union `Y`. -/
theorem hasSum_infiniteLocalClusterSum_sigma (hΛ : ∀ x, supp x ⊆ Y → w x ≠ 0 → x ∈ Λ)
    {κ a : Λ → ℝ} (h : (G.comap ((↑) : Λ → α)).KoteckyPreissCriterion κ a)
    (hw : ∀ x : Λ, ‖w x‖ ≤ κ x) :
    HasSum (fun c : (Σ n, {X : Fin n → α // univ.biUnion (fun i => supp (X i)) = Y}) =>
      (c.1.factorial : ℂ)⁻¹ * ((G.clusterCoeff c.2.1 : ℂ) * ∏ i, w (c.2.1 i)))
      (G.infiniteLocalClusterSum supp w Y) := by
  have hs := (summable_norm_infiniteLocalClusterSum_sigma hΛ h hw).of_norm
  have hfib : ∀ n, HasSum (fun X : {X : Fin n → α // univ.biUnion (fun i => supp (X i)) = Y} =>
      (n.factorial : ℂ)⁻¹ * ((G.clusterCoeff X.1 : ℂ) * ∏ i, w (X.1 i)))
      (G.infiniteLocalClusterTerm supp w Y n) := fun n => by
    rw [infiniteLocalClusterTerm, ← tsum_mul_left]
    exact (hs.sigma_factor n).hasSum
  have hE : G.infiniteLocalClusterSum supp w Y = ∑' c : (Σ n, {X : Fin n → α //
      univ.biUnion (fun i => supp (X i)) = Y}),
        (c.1.factorial : ℂ)⁻¹ * ((G.clusterCoeff c.2.1 : ℂ) * ∏ i, w (c.2.1 i)) :=
    (hs.hasSum.sigma hfib).tsum_eq
  rw [hE]
  exact hs.hasSum

end Summability

/-! ### Real activities -/

/-- For real activities the infinite-volume local terms are real. -/
theorem infiniteLocalClusterSum_ofReal (u : α → ℝ) (Y : Finset B) :
    G.infiniteLocalClusterSum supp (fun x => (u x : ℂ)) Y =
      ((∑' n, (n.factorial : ℝ)⁻¹ *
        ∑' X : {X : Fin n → α // univ.biUnion (fun i => supp (X i)) = Y},
          (G.clusterCoeff X.1 : ℝ) * ∏ i, u (X.1 i) : ℝ) : ℂ) := by
  unfold infiniteLocalClusterSum infiniteLocalClusterTerm
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  push_cast
  rfl

theorem infiniteLocalClusterSum_ofReal_im (u : α → ℝ) (Y : Finset B) :
    (G.infiniteLocalClusterSum supp (fun x => (u x : ℂ)) Y).im = 0 := by
  rw [infiniteLocalClusterSum_ofReal, Complex.ofReal_im]

/-- The partition function commutes with ring homomorphisms applied to the activities. -/
theorem map_indepPartitionFunction [DecidableEq α] [DecidableRel G.Adj] {R R' : Type*}
    [CommSemiring R] [CommSemiring R'] (f : R →+* R') (w : α → R) (Λ : Finset α) :
    f (G.indepPartitionFunction w Λ) = G.indepPartitionFunction (fun x => f (w x)) Λ := by
  simp [indepPartitionFunction, map_sum, map_prod]

/-! ### Covariance -/

section Covariance

variable {α' B' : Type*} [DecidableEq B'] {G' : SimpleGraph α'} {supp' : α' → Finset B'}

/-- An injection of polymers preserving incompatibility preserves the incompatibility graphs of
clusters. -/
theorem clusterGraph_comp_of_injOn {f : α → α'} {s : Set α} (hf : Set.InjOn f s)
    (hadj : ∀ x ∈ s, ∀ y ∈ s, G'.Adj (f x) (f y) ↔ G.Adj x y) {ι : Type*} {X : ι → α}
    (hX : ∀ i, X i ∈ s) : G'.clusterGraph (fun i => f (X i)) = G.clusterGraph X := by
  ext i j
  rw [clusterGraph_adj, clusterGraph_adj, hf.eq_iff (hX i) (hX j), hadj _ (hX i) _ (hX j)]

theorem clusterCoeff_comp_of_injOn {f : α → α'} {s : Set α} (hf : Set.InjOn f s)
    (hadj : ∀ x ∈ s, ∀ y ∈ s, G'.Adj (f x) (f y) ↔ G.Adj x y) {n : ℕ} {X : Fin n → α}
    (hX : ∀ i, X i ∈ s) : G'.clusterCoeff (fun i => f (X i)) = G.clusterCoeff X := by
  rw [clusterCoeff, clusterCoeff, clusterGraph_comp_of_injOn hf hadj hX]

/-- **Covariance at a fixed order.** A bijection `e` of polymers preserving incompatibility and
activities, carrying supports along an injection `τ` of blocks, preserves the clusters of each
order with a given union. -/
theorem infiniteLocalClusterTerm_equiv (e : α ≃ α') {τ : B → B'} (hτ : Function.Injective τ)
    (hadj : ∀ x y, G'.Adj (e x) (e y) ↔ G.Adj x y) (hsupp : ∀ x, supp' (e x) = (supp x).image τ)
    {w : α → ℂ} {w' : α' → ℂ} (hw : ∀ x, w' (e x) = w x) (Y : Finset B) (n : ℕ) :
    G'.infiniteLocalClusterTerm supp' w' (Y.image τ) n = G.infiniteLocalClusterTerm supp w Y n := by
  unfold infiniteLocalClusterTerm
  congr 1
  have hunion : ∀ X : Fin n → α, (univ.biUnion fun i => supp' (e (X i))) =
      (univ.biUnion fun i => supp (X i)).image τ := fun X => by
    simp_rw [hsupp, biUnion_image]
  let E : {X : Fin n → α // univ.biUnion (fun i => supp (X i)) = Y} ≃
      {X' : Fin n → α' // univ.biUnion (fun i => supp' (X' i)) = Y.image τ} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e) fun X => by
      change _ ↔ (univ.biUnion fun i => supp' (e (X i))) = Y.image τ
      rw [hunion, (image_injective hτ).eq_iff]
  rw [← E.tsum_eq]
  refine tsum_congr fun X => ?_
  change (G'.clusterCoeff (fun i => e (X.1 i)) : ℂ) * ∏ i, w' (e (X.1 i)) = _
  rw [clusterCoeff_comp_of_injOn (s := Set.univ) e.injective.injOn
    (fun x _ y _ => hadj x y) (fun _ => Set.mem_univ _)]
  simp_rw [hw]

/-- **Covariance of the infinite-volume local terms** under an isomorphism of polymer gases. -/
theorem infiniteLocalClusterSum_equiv (e : α ≃ α') {τ : B → B'} (hτ : Function.Injective τ)
    (hadj : ∀ x y, G'.Adj (e x) (e y) ↔ G.Adj x y) (hsupp : ∀ x, supp' (e x) = (supp x).image τ)
    {w : α → ℂ} {w' : α' → ℂ} (hw : ∀ x, w' (e x) = w x) (Y : Finset B) :
    G'.infiniteLocalClusterSum supp' w' (Y.image τ) = G.infiniteLocalClusterSum supp w Y :=
  tsum_congr (infiniteLocalClusterTerm_equiv e hτ hadj hsupp hw Y)

open scoped Pointwise in
/-- **Translation covariance**: if a group `Γ` acts on polymers by automorphisms of `G` and on
blocks, compatibly with supports, and the activities are invariant, so are the infinite-volume
local terms: `𝐄(g +ᵥ Y) = 𝐄(Y)`. -/
theorem infiniteLocalClusterSum_vadd {Γ : Type*} [AddGroup Γ] [AddAction Γ α] [AddAction Γ B]
    (hadj : ∀ (g : Γ) x y, G.Adj (g +ᵥ x) (g +ᵥ y) ↔ G.Adj x y)
    (hsupp : ∀ (g : Γ) x, supp (g +ᵥ x) = g +ᵥ supp x) {w : α → ℂ}
    (hw : ∀ (g : Γ) x, w (g +ᵥ x) = w x) (g : Γ) (Y : Finset B) :
    G.infiniteLocalClusterSum supp w (g +ᵥ Y) = G.infiniteLocalClusterSum supp w Y := by
  rw [vadd_finset_def]
  exact infiniteLocalClusterSum_equiv (AddAction.toPerm g) (AddAction.injective g) (hadj g)
    (fun x => by rw [AddAction.toPerm_apply, hsupp, vadd_finset_def]) (hw g) Y

/-- **Transport along a map injective on a finite family.** Let `f` be injective on `Λ` and
preserve incompatibility there, carry supports along `τ`, injective on the blocks of `Y` and of
the supports of `Λ`, and preserve activities on `Λ`. Then the local term of `f(Λ)` at `τ(Y)` is
the local term of `Λ` at `Y`. -/
theorem localClusterSum_image [DecidableEq α'] {Λ : Finset α} {f : α → α'} (hf : Set.InjOn f Λ)
    (hadj : ∀ x ∈ Λ, ∀ y ∈ Λ, G'.Adj (f x) (f y) ↔ G.Adj x y) {τ : B → B'} {Y : Finset B}
    (hτ : Set.InjOn τ ↑(Y ∪ Λ.biUnion supp)) (hsupp : ∀ x ∈ Λ, supp' (f x) = (supp x).image τ)
    {w : α → ℂ} {w' : α' → ℂ} (hw : ∀ x ∈ Λ, w' (f x) = w x) :
    G'.localClusterSum supp' w' (Λ.image f) (Y.image τ) = G.localClusterSum supp w Λ Y := by
  refine tsum_congr fun n => ?_
  simp only [localClusterTerm_eq_mul]
  congr 1
  rw [sum_filter, sum_filter]
  symm
  refine sum_bij (fun X _ i => f (X i)) (fun X hX => ?_) (fun X₁ hX₁ X₂ hX₂ h => ?_)
    (fun X' hX' => ?_) (fun X hX => ?_)
  · rw [Fintype.mem_piFinset] at hX ⊢
    exact fun i => mem_image_of_mem f (hX i)
  · rw [Fintype.mem_piFinset] at hX₁ hX₂
    funext i
    exact hf (hX₁ i) (hX₂ i) (congrFun h i)
  · rw [Fintype.mem_piFinset] at hX'
    choose X hXΛ hXf using fun i => mem_image.1 (hX' i)
    exact ⟨X, Fintype.mem_piFinset.2 hXΛ, funext hXf⟩
  · rw [Fintype.mem_piFinset] at hX
    have hunion : (univ.biUnion fun i => supp' (f (X i))) =
        (univ.biUnion fun i => supp (X i)).image τ := by
      rw [biUnion_image]
      exact biUnion_congr rfl fun i _ => hsupp _ (hX i)
    have hsub : (univ.biUnion fun i => supp (X i)) ⊆ Y ∪ Λ.biUnion supp :=
      biUnion_subset.2 fun i _ => subset_union_right.trans' (subset_biUnion_of_mem supp (hX i))
    have hiff : (univ.biUnion fun i => supp' (f (X i))) = Y.image τ ↔
        (univ.biUnion fun i => supp (X i)) = Y := by
      rw [hunion, ← coe_inj, coe_image, coe_image, hτ.image_eq_image_iff (by exact_mod_cast hsub)
        (by exact_mod_cast subset_union_left), coe_inj]
    by_cases hXY : (univ.biUnion fun i => supp (X i)) = Y
    · rw [ite_eq_left hXY, ite_eq_left (hiff.2 hXY),
        clusterCoeff_comp_of_injOn hf hadj (fun i => mem_coe.2 (hX i))]
      exact congrArg _ (prod_congr rfl fun i _ => (hw _ (hX i)).symm)
    · rw [ite_eq_right hXY, ite_eq_right (mt hiff.1 hXY)]

end Covariance

/-! ### Transfer of finite-volume bounds -/

section Transfer

variable {w : α → ℂ}

/-- **Transfer of rooted bounds to infinite volume.** If only finitely many active polymers are
supported in each `Y`, and the finite-volume rooted bound `∑_{Y ∋ b} ‖P_Λ(Y)‖ g(Y) ≤ C` holds for
every finite family `Λ` of active polymers, then every finite collection of sets `Y ∋ b` has
`∑ ‖𝐄(Y)‖ g(Y) ≤ C`. -/
theorem sum_norm_infiniteLocalClusterSum_mul_le
    (hfin : ∀ Y : Finset B, {x | supp x ⊆ Y ∧ w x ≠ 0}.Finite) {g : Finset B → ℝ}
    (hg : ∀ Y, 0 ≤ g Y) {b : B} {C : ℝ}
    (hC : ∀ Λ : Finset α, (∀ x ∈ Λ, w x ≠ 0) →
      ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y, ‖G.localClusterSum supp w Λ Y‖ * g Y ≤ C)
    (𝒴 : Finset (Finset B)) :
    ∑ Y ∈ 𝒴 with b ∈ Y, ‖G.infiniteLocalClusterSum supp w Y‖ * g Y ≤ C := by
  classical
  set Λ : Finset α := 𝒴.biUnion fun Y => (hfin Y).toFinset with hΛdef
  have hΛ : ∀ x ∈ Λ, w x ≠ 0 := fun x hx => by
    obtain ⟨Y, -, hx⟩ := mem_biUnion.1 hx
    exact ((hfin Y).mem_toFinset.1 hx).2
  have hE : ∀ Y ∈ 𝒴, G.infiniteLocalClusterSum supp w Y = G.localClusterSum supp w Λ Y :=
    fun Y hY => infiniteLocalClusterSum_eq_localClusterSum fun x hx hw =>
      mem_biUnion.2 ⟨Y, hY, (hfin Y).mem_toFinset.2 ⟨hx, hw⟩⟩
  calc ∑ Y ∈ 𝒴 with b ∈ Y, ‖G.infiniteLocalClusterSum supp w Y‖ * g Y
      = ∑ Y ∈ 𝒴 with b ∈ Y, ‖G.localClusterSum supp w Λ Y‖ * g Y :=
        sum_congr rfl fun Y hY => by rw [hE Y (mem_filter.1 hY).1]
    _ = ∑ Y ∈ (𝒴.filter (b ∈ ·)).filter (· ⊆ Λ.biUnion supp),
          ‖G.localClusterSum supp w Λ Y‖ * g Y := by
        refine (sum_subset (filter_subset _ _) fun Y _ hY => ?_).symm
        have hY' : ¬ Y ⊆ Λ.biUnion supp := fun h => hY (mem_filter.2 ⟨‹_›, h⟩)
        rw [localClusterSum_eq_zero_of_not_subset G supp w hY', norm_zero, zero_mul]
    _ ≤ ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y, ‖G.localClusterSum supp w Λ Y‖ * g Y := by
        refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_)
          fun _ _ _ => mul_nonneg (norm_nonneg _) (hg _)
        obtain ⟨hY, hYΛ⟩ := mem_filter.1 hY
        exact mem_filter.2 ⟨mem_powerset.2 hYΛ, (mem_filter.1 hY).2⟩
    _ ≤ C := hC Λ hΛ

theorem sum_subtype_eq_sum_filter_map {b : B} (f : Finset B → ℝ)
    (u : Finset {Y : Finset B // b ∈ Y}) :
    ∑ Y ∈ u, f Y.1 = ∑ Y ∈ u.map (Function.Embedding.subtype _) with b ∈ Y, f Y := by
  rw [filter_true_of_mem fun Y hY => by obtain ⟨Y', -, rfl⟩ := mem_map.1 hY; exact Y'.2,
    sum_map]
  rfl

/-- **The infinite-volume rooted bound is summable**: under the hypotheses of
`sum_norm_infiniteLocalClusterSum_mul_le`, the family `‖𝐄(Y)‖ g(Y)`, `Y ∋ b`, is summable. -/
theorem summable_norm_infiniteLocalClusterSum_mul
    (hfin : ∀ Y : Finset B, {x | supp x ⊆ Y ∧ w x ≠ 0}.Finite) {g : Finset B → ℝ}
    (hg : ∀ Y, 0 ≤ g Y) {b : B} {C : ℝ}
    (hC : ∀ Λ : Finset α, (∀ x ∈ Λ, w x ≠ 0) →
      ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y, ‖G.localClusterSum supp w Λ Y‖ * g Y ≤ C) :
    Summable fun Y : {Y : Finset B // b ∈ Y} => ‖G.infiniteLocalClusterSum supp w Y‖ * g Y :=
  summable_of_sum_le (fun Y => mul_nonneg (norm_nonneg _) (hg _)) fun u => by
    rw [sum_subtype_eq_sum_filter_map (fun Y => ‖G.infiniteLocalClusterSum supp w Y‖ * g Y)]
    exact sum_norm_infiniteLocalClusterSum_mul_le hfin hg hC _

/-- **The infinite-volume rooted bound**: under the hypotheses of
`sum_norm_infiniteLocalClusterSum_mul_le`, `∑_{Y ∋ b} ‖𝐄(Y)‖ g(Y) ≤ C`. -/
theorem tsum_norm_infiniteLocalClusterSum_mul_le
    (hfin : ∀ Y : Finset B, {x | supp x ⊆ Y ∧ w x ≠ 0}.Finite) {g : Finset B → ℝ}
    (hg : ∀ Y, 0 ≤ g Y) {b : B} {C : ℝ}
    (hC : ∀ Λ : Finset α, (∀ x ∈ Λ, w x ≠ 0) →
      ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y, ‖G.localClusterSum supp w Λ Y‖ * g Y ≤ C) :
    ∑' Y : {Y : Finset B // b ∈ Y}, ‖G.infiniteLocalClusterSum supp w Y‖ * g Y ≤ C :=
  Real.tsum_le_of_sum_le (fun Y => mul_nonneg (norm_nonneg _) (hg _)) fun u => by
    rw [sum_subtype_eq_sum_filter_map (fun Y => ‖G.infiniteLocalClusterSum supp w Y‖ * g Y)]
    exact sum_norm_infiniteLocalClusterSum_mul_le hfin hg hC _

end Transfer

/-! ### Finitely many active polymers in a finite set of blocks -/

/-- **Polymers with a size**: under (G2), `∑_{x ∈ s, b ∈ supp x} e^{-κ₀ d (supp x)} ≤ K₀` for every
finite family `s` of active polymers, and if active polymers have nonempty supports, only finitely
many active polymers are supported in a finite set `Y`: the weights `e^{-κ₀ d (supp x)}` of the
polymers supported in `Y` are bounded below, since `d` takes finitely many values on the subsets
of `Y`. -/
theorem finite_setOf_supp_subset_of_size {w : α → ℂ} (d : Finset B → ℝ) {κ₀ K₀ : ℝ}
    (hne : ∀ x, w x ≠ 0 → (supp x).Nonempty)
    (hG2 : ∀ (b : B) (s : Finset α), (∀ x ∈ s, w x ≠ 0) →
      ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀) (Y : Finset B) :
    {x | supp x ⊆ Y ∧ w x ≠ 0}.Finite := by
  classical
  obtain ⟨Z₀, -, hZ₀⟩ := Y.powerset.exists_min_image (fun Z => Real.exp (-κ₀ * d Z))
    ⟨∅, empty_mem_powerset Y⟩
  have hm : 0 < Real.exp (-κ₀ * d Z₀) := Real.exp_pos _
  have hT : ∀ b ∈ (Y : Set B), {x | supp x ⊆ Y ∧ w x ≠ 0 ∧ b ∈ supp x}.Finite := by
    intro b _
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈K₀ / Real.exp (-κ₀ * d Z₀)⌉₊ + 1)
    have h1 := hG2 b t fun x hx => (ht hx).2.1
    rw [filter_true_of_mem fun x hx => (ht hx).2.2] at h1
    have h2 : (#t : ℝ) * Real.exp (-κ₀ * d Z₀) ≤ ∑ x ∈ t, Real.exp (-κ₀ * d (supp x)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => hZ₀ _ (mem_powerset.2 (ht hx).1)
    have h3 : K₀ / Real.exp (-κ₀ * d Z₀) < #t := by
      rw [hcard]
      push_cast
      linarith [Nat.le_ceil (K₀ / Real.exp (-κ₀ * d Z₀))]
    rw [div_lt_iff₀ hm] at h3
    linarith
  refine (Set.Finite.biUnion Y.finite_toSet hT).subset fun x hx => ?_
  obtain ⟨b, hb⟩ := hne x hx.2
  exact Set.mem_biUnion (mem_coe.2 (hx.1 hb)) ⟨hx.1, hx.2, hb⟩

omit [DecidableEq B] in
/-- **A locally finite gas in which overlapping polymers are incompatible** has only finitely many
polymers supported in a finite set `Y`: those containing a block `b` are incompatible with any one
of them. -/
theorem finite_setOf_supp_subset [G.LocallyFinite] (hne : ∀ x, (supp x).Nonempty)
    (hov : ∀ x y, ¬ Disjoint (supp x) (supp y) → x = y ∨ G.Adj x y) (Y : Finset B) :
    {x | supp x ⊆ Y}.Finite := by
  classical
  have hT : ∀ b ∈ (Y : Set B), {x | b ∈ supp x}.Finite := by
    intro b _
    by_cases h : ∃ x₀, b ∈ supp x₀
    · obtain ⟨x₀, hx₀⟩ := h
      refine (G.closedNeighborFinset x₀).finite_toSet.subset fun x hx => ?_
      rw [mem_coe, mem_closedNeighborFinset]
      rcases hov x₀ x (not_disjoint_iff.2 ⟨b, hx₀, hx⟩) with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · convert Set.finite_empty
      ext x
      exact iff_of_false (fun hx => h ⟨x, hx⟩) (Set.notMem_empty x)
  refine (Set.Finite.biUnion Y.finite_toSet hT).subset fun x hx => ?_
  obtain ⟨b, hb⟩ := hne x
  exact Set.mem_biUnion (mem_coe.2 (hx hb)) hb

/-! ### Polymers with a size, in infinite volume -/

section Size

variable (d : Finset B → ℝ) {ε κ κ' κ₀ K₀ c c₁ : ℝ} {w : α → ℂ}

/-- The finite-volume form of (2.39)–(2.40) for every finite family of active polymers, under the
size hypotheses asked of active polymers. -/
theorem sum_norm_localClusterSum_mul_exp_le_of_size_of_active
    (hne : ∀ x, w x ≠ 0 → (supp x).Nonempty)
    (hG : ∀ x y, w x ≠ 0 → w y ≠ 0 → G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x, w x ≠ 0 → ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ (b : B) (s : Finset α), (∀ x ∈ s, w x ≠ 0) →
      ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, w (X i) ≠ 0) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1)
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (b : B) (Λ : Finset α)
    (hΛ : ∀ x ∈ Λ, w x ≠ 0) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        ‖G.localClusterSum supp w Λ Y‖ * Real.exp (κ' * d Y) ≤
      ε * K₀ * Real.exp (c₁ + κ' * c) * Real.exp (-(κ' * c)) :=
  sum_norm_localClusterSum_mul_exp_le_of_size_of_forall_mem (G := G) (supp := supp) (d := d)
    (Λ := Λ) (fun x hx => hne x (hΛ x hx))
    (fun x hx y hy => hG x y (hΛ x hx) (hΛ y hy)) hε hκ' hc hd (fun x hx => hG1 x (hΛ x hx))
    (fun b => hG2 b Λ hΛ) (fun n X hX => hG3 n X fun i => hΛ _ (hX i)) hκ hA
    (fun x _ => hw x) b

/-- **Summability of the localized cluster expansion in infinite volume** for polymers with a
size: under (G1)–(G3) for the active polymers, `‖w x‖ ≤ ε e^{-κ d (supp x)}`, `κ ≥ κ' + κ₀ + c₁`
and `ε K₀ e^{c₁ + κ' c} ≤ 1`, the family `‖𝐄(Y)‖ e^{κ' d Y}`, `Y ∋ b`, is summable. -/
theorem summable_norm_infiniteLocalClusterSum_mul_exp_of_size
    (hne : ∀ x, w x ≠ 0 → (supp x).Nonempty)
    (hG : ∀ x y, w x ≠ 0 → w y ≠ 0 → G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x, w x ≠ 0 → ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ (b : B) (s : Finset α), (∀ x ∈ s, w x ≠ 0) →
      ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, w (X i) ≠ 0) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1)
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (b : B) :
    Summable fun Y : {Y : Finset B // b ∈ Y} =>
      ‖G.infiniteLocalClusterSum supp w Y‖ * Real.exp (κ' * d Y) :=
  summable_norm_infiniteLocalClusterSum_mul (g := fun Y => Real.exp (κ' * d Y))
    (finite_setOf_supp_subset_of_size d hne hG2) (fun _ => (Real.exp_pos _).le)
    (sum_norm_localClusterSum_mul_exp_le_of_size_of_active d hne hG hε hκ' hc hd hG1 hG2 hG3 hκ
      hA hw b)

/-- **The localized cluster expansion in infinite volume** for polymers with a size (CMP 116
(2.39)–(2.40) on the whole polymer space, with the corrections of [CA] II (d2), (d3)): under the
hypotheses of `summable_norm_infiniteLocalClusterSum_mul_exp_of_size`,
`∑_{Y ∋ b} ‖𝐄(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c}`, `A = ε K₀ e^{c₁ + κ' c}`, the sum being over all finite
sets of blocks containing `b`. -/
theorem tsum_norm_infiniteLocalClusterSum_mul_exp_le_of_size
    (hne : ∀ x, w x ≠ 0 → (supp x).Nonempty)
    (hG : ∀ x y, w x ≠ 0 → w y ≠ 0 → G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x, w x ≠ 0 → ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ (b : B) (s : Finset α), (∀ x ∈ s, w x ≠ 0) →
      ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, w (X i) ≠ 0) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1)
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (b : B) :
    ∑' Y : {Y : Finset B // b ∈ Y}, ‖G.infiniteLocalClusterSum supp w Y‖ * Real.exp (κ' * d Y) ≤
      ε * K₀ * Real.exp (c₁ + κ' * c) * Real.exp (-(κ' * c)) :=
  tsum_norm_infiniteLocalClusterSum_mul_le (g := fun Y => Real.exp (κ' * d Y))
    (finite_setOf_supp_subset_of_size d hne hG2) (fun _ => (Real.exp_pos _).le)
    (sum_norm_localClusterSum_mul_exp_le_of_size_of_active d hne hG hε hκ' hc hd hG1 hG2 hG3 hκ
      hA hw b)

/-- **The bound on each infinite-volume local term** (CMP 116 (2.41)): under the hypotheses of
`summable_norm_infiniteLocalClusterSum_mul_exp_of_size`, every nonempty `Y` has
`‖𝐄(Y)‖ ≤ ε K₀ e^{c₁} e^{-κ' d Y}`. -/
theorem norm_infiniteLocalClusterSum_le_of_size
    (hne : ∀ x, w x ≠ 0 → (supp x).Nonempty)
    (hG : ∀ x y, w x ≠ 0 → w y ≠ 0 → G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hκ' : 0 ≤ κ') (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x, w x ≠ 0 → ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ (b : B) (s : Finset α), (∀ x ∈ s, w x ≠ 0) →
      ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (∀ i, w (X i) ≠ 0) → (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1)
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) {Y : Finset B} (hY : Y.Nonempty) :
    ‖G.infiniteLocalClusterSum supp w Y‖ ≤ ε * K₀ * Real.exp c₁ * Real.exp (-(κ' * d Y)) := by
  set Λ := (finite_setOf_supp_subset_of_size d hne hG2 Y).toFinset
  have hΛ : ∀ x ∈ Λ, w x ≠ 0 := fun x hx => (Set.Finite.mem_toFinset _ |>.1 hx).2
  rw [infiniteLocalClusterSum_eq_localClusterSum (Λ := Λ) fun x hx hw =>
    Set.Finite.mem_toFinset _ |>.2 ⟨hx, hw⟩]
  exact norm_localClusterSum_le_of_size (G := G) (supp := supp) (d := d) (Λ := Λ)
    (fun x hx => hne x (hΛ x hx))
    (fun x hx y hy => hG x y (hΛ x hx) (hΛ y hy)) hε hκ' hc hd (fun x hx => hG1 x (hΛ x hx))
    (fun b => hG2 b Λ hΛ) (fun n X hX => hG3 n X fun i => hΛ _ (hX i)) hκ hA
    (fun x _ => hw x) hY

/-- **The gas in a volume, for polymers with a size** (CMP 116 (2.11)–(2.13) with no boundary
term): if `Λ` consists of polymers supported in `V`, contains the active polymers supported in
`V`, and satisfies (G1), (G2), `‖w x‖ ≤ ε e^{-κ d (supp x)}`, `κ ≥ κ₀ + c₁` and
`ε K₀ e^{c₁} ≤ 1` on `Λ`, then `Z_Λ = exp ∑_{Y ⊆ V} 𝐄(Y)` with the infinite-volume local terms. -/
theorem indepPartitionFunction_eq_exp_sum_infiniteLocalClusterSum_of_size [DecidableEq α]
    [DecidableRel G.Adj] {Λ : Finset α} {V : Finset B} (hΛV : ∀ x ∈ Λ, supp x ⊆ V)
    (hVΛ : ∀ x, supp x ⊆ V → w x ≠ 0 → x ∈ Λ) (hne : ∀ x ∈ Λ, (supp x).Nonempty)
    (hG : ∀ x ∈ Λ, ∀ y ∈ Λ, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε)
    (hd : ∀ Y, 0 ≤ d Y) (hG1 : ∀ x ∈ Λ, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ b : B, ∑ x ∈ Λ with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp c₁ ≤ 1)
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) :
    G.indepPartitionFunction w Λ =
      Complex.exp (∑ Y ∈ V.powerset, G.infiniteLocalClusterSum supp w Y) := by
  have hκ0 : 0 + κ₀ + c₁ ≤ κ := by linarith
  have hA0 : ε * K₀ * Real.exp (c₁ + 0 * 0) ≤ 1 := by simpa using hA
  rw [indepPartitionFunction_eq_exp_of_size (d := d) hne hG hε le_rfl le_rfl hd hG1 hG2 hκ0 hA0 hw,
    tsum_clusterTerm_eq_sum_localClusterSum_of_size (d := d) hne hG hε le_rfl le_rfl hd hG1 hG2
      hκ0 hA0 hw, sum_localClusterSum_eq_sum_infiniteLocalClusterSum hΛV hVΛ]

end Size

/-! ### A locally finite gas under the Kotecký–Preiss criterion, in infinite volume -/

section LocallyFinite

variable [DecidableEq α] [G.LocallyFinite] {κ a κ₀ : α → ℝ} {w : α → ℂ}

theorem KoteckyPreissCriterion.sum_norm_localClusterSum_mul_exp_le_of_mem_supp
    (hov : ∀ x y, ¬ Disjoint (supp x) (supp y) → x = y ∨ G.Adj x y)
    (g : Finset B → ℝ) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ Y, 0 ≤ g Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      g (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, g (supp (X i)) + c * n)
    (hκ : ∀ x, κ x = κ₀ x * Real.exp (g (supp x) + c)) (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ x, ‖w x‖ ≤ κ₀ x) {b : B} {x₀ : α} (hx₀ : b ∈ supp x₀) (Λ : Finset α) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        ‖G.localClusterSum supp w Λ Y‖ * Real.exp (g Y) ≤ a x₀ := by
  have hκ0 : ∀ x, 0 ≤ κ x := fun x => by
    rw [hκ]
    exact mul_nonneg ((norm_nonneg _).trans (hw x)) (Real.exp_pos _).le
  refine (KoteckyPreissCriterion.sum_norm_localClusterSum_mul_exp_le supp g hc hg hG3 hκ h hw Λ
    b).trans ((sum_le_sum_of_subset_of_nonneg (t := G.closedNeighborFinset x₀) (fun x hx => ?_)
      fun x _ _ => mul_nonneg (hκ0 x) (Real.exp_pos _).le).trans ?_)
  · rw [mem_closedNeighborFinset]
    rcases hov x₀ x (not_disjoint_iff.2 ⟨b, hx₀, (mem_filter.1 hx).2⟩) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  · refine le_trans (le_of_eq ?_) (h.neighborhood_budget x₀)
    exact sum_congr rfl fun u _ => by rw [abs_of_nonneg (hκ0 u)]

/-- **The localized cluster expansion of a locally finite gas in infinite volume** (KP 1986 with a
weight): if overlapping polymers are incompatible, polymers have nonempty supports, the weight
`g ≥ 0` is subadditive along connected clusters up to `c ≥ 0` per polymer, and the criterion holds
for the majorant `κ x = κ₀ x e^{g (supp x) + c}` of the activities, then for every polymer `x₀`
and block `b ∈ supp x₀`, `∑_{Y ∋ b} ‖𝐄(Y)‖ e^{g Y} ≤ a x₀`, the sum over all finite `Y ∋ b`. -/
theorem KoteckyPreissCriterion.tsum_norm_infiniteLocalClusterSum_mul_exp_le
    (hne : ∀ x, (supp x).Nonempty)
    (hov : ∀ x y, ¬ Disjoint (supp x) (supp y) → x = y ∨ G.Adj x y)
    (g : Finset B → ℝ) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ Y, 0 ≤ g Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      g (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, g (supp (X i)) + c * n)
    (hκ : ∀ x, κ x = κ₀ x * Real.exp (g (supp x) + c)) (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ x, ‖w x‖ ≤ κ₀ x) {b : B} {x₀ : α} (hx₀ : b ∈ supp x₀) :
    Summable (fun Y : {Y : Finset B // b ∈ Y} =>
        ‖G.infiniteLocalClusterSum supp w Y‖ * Real.exp (g Y)) ∧
      ∑' Y : {Y : Finset B // b ∈ Y}, ‖G.infiniteLocalClusterSum supp w Y‖ * Real.exp (g Y) ≤
        a x₀ := by
  have hfin : ∀ Y : Finset B, {x | supp x ⊆ Y ∧ w x ≠ 0}.Finite := fun Y =>
    (finite_setOf_supp_subset hne hov Y).subset fun x hx => hx.1
  have hC := fun Λ (_ : ∀ x ∈ Λ, w x ≠ 0) =>
    KoteckyPreissCriterion.sum_norm_localClusterSum_mul_exp_le_of_mem_supp hov g hc hg hG3 hκ h
      hw hx₀ Λ
  exact ⟨summable_norm_infiniteLocalClusterSum_mul (g := fun Y => Real.exp (g Y)) hfin
    (fun _ => (Real.exp_pos _).le) hC,
    tsum_norm_infiniteLocalClusterSum_mul_le (g := fun Y => Real.exp (g Y)) hfin
    (fun _ => (Real.exp_pos _).le) hC⟩

end LocallyFinite

end SimpleGraph
