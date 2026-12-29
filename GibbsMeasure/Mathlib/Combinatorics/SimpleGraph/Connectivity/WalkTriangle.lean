/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The triangle inequality along a path whose edges carry legs

Let `G` be a graph each of whose adjacencies `u ~ v` is the pair `s(i l, j l)` of some leg `l` of
a finite family, the leg `l` carrying points `qa l ∈ S (i l)` and `qb l ∈ S (j l)` of sets `S w`
of points attached to the vertices, and let `d` be a nonnegative symmetric function on the points
with the triangle inequality. Along a path from `u` to `v` there are points `a ∈ S u` and
`b ∈ S v` whose distance is at most the sum of the leg distances `d (qa l) (qb l)` of the edges of
the path and of bounds `r w` of the diameters of the sets `S w` at its interior vertices. In
exponential form: if weights `c w` dominate `e^d` on the diameters of the sets off the two ends,
`e^{dP}` on the set at one end and `e^{dP'}` on the set at the other, and
`D ≤ dP q + d q q' + dP' q'`, then `e^D ≤ ∏_w c w ∏_l e^{d (qa l) (qb l)}`. This is the weight
condition of the exponentially weighted tree bounds of cluster expansions between two marked
vertices of a spanning tree.

## Main results

* `SimpleGraph.Walk.exists_le_sum_add_sum`: along a path;
* `SimpleGraph.Reachable.exists_le_sum_add_sum`: between two distinct reachable vertices, with
  the sums over all vertices other than the two ends and over all legs;
* `SimpleGraph.Reachable.exp_le_prod_mul_prod_exp`: the exponential form.

## Searches

Mathlib `d13f23b7` has paths of walks (`Reachable.exists_isPath`, `cons_isPath_iff`) and the
triangle inequality of the graph distance (`Metric.lean`), which counts edges; its walk, path and
connectivity files have no sums over walks. The carrier's walk files (`HasseDetour`,
`SelfAvoidingPath`, `Forest/Interpolation`) bound lengths of walks and the interpolation
parameters along tree paths, not distances of points attached to the vertices.

See A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
expansions*, in *Constructive Physics*, Lecture Notes in Physics 446, Springer, 1995, for the
weighted tree bounds.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V Q ι : Type*} {G : SimpleGraph V}

/-- **The triangle inequality along a path whose edges carry legs.** Let every adjacency of `G`
be the pair `s(i l, j l)` of a leg `l` with points `qa l ∈ S (i l)` and `qb l ∈ S (j l)`, and let
`d ≥ 0` be symmetric with the triangle inequality. For a path `p` from `u` to `v ≠ u` and bounds
`r w ≥ 0` of `d` on `S w` at the interior vertices `w` of `p`, there are `a ∈ S u` and `b ∈ S v`
with `d a b ≤ ∑_w r w + ∑_l d (qa l) (qb l)`, the first sum over the interior vertices of `p` and
the second over the legs whose pair is an edge of `p`. -/
theorem Walk.exists_le_sum_add_sum [DecidableEq V] [Fintype ι] (S : V → Set Q) (i j : ι → V)
    (qa qb : ι → Q) (hqa : ∀ l, qa l ∈ S (i l)) (hqb : ∀ l, qb l ∈ S (j l))
    (hG : ∀ u v, G.Adj u v → ∃ l, s(i l, j l) = s(u, v)) (d : Q → Q → ℝ)
    (hd0 : ∀ a b, 0 ≤ d a b) (hds : ∀ a b, d a b = d b a)
    (hdt : ∀ a b c, d a c ≤ d a b + d b c) (r : V → ℝ) :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → u ≠ v →
      (∀ w ∈ p.support, w ≠ u → w ≠ v → 0 ≤ r w) →
      (∀ w ∈ p.support, w ≠ u → w ≠ v → ∀ a ∈ S w, ∀ b ∈ S w, d a b ≤ r w) →
      ∃ a ∈ S u, ∃ b ∈ S v, d a b ≤ ∑ w ∈ (p.support.toFinset.erase u).erase v, r w +
        ∑ l ∈ univ.filter (fun l ↦ s(i l, j l) ∈ p.edges), d (qa l) (qb l) := by
  classical
  intro u v p
  induction p with
  | nil =>
    intro _ h
    exact absurd rfl h
  | @cons u u' v h p ih =>
    intro hp huv hr0 hr
    rw [cons_isPath_iff] at hp
    obtain ⟨hp', hu⟩ := hp
    have hsupp : ∀ w ∈ p.support, w ∈ (cons h p).support := fun w hw ↦ by
      rw [support_cons]
      exact List.mem_cons_of_mem _ hw
    obtain ⟨l₀, hl₀⟩ := hG u u' h
    obtain ⟨a₀, ha₀, b₀, hb₀, hd₀⟩ : ∃ a₀ ∈ S u, ∃ b₀ ∈ S u', d a₀ b₀ = d (qa l₀) (qb l₀) := by
      rcases Sym2.eq_iff.1 hl₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨qa l₀, ?_, qb l₀, ?_, rfl⟩
        · rw [← h1]
          exact hqa l₀
        · rw [← h2]
          exact hqb l₀
      · refine ⟨qb l₀, ?_, qa l₀, ?_, hds _ _⟩
        · rw [← h2]
          exact hqb l₀
        · rw [← h1]
          exact hqa l₀
    have hl₀p : l₀ ∉ univ.filter fun l ↦ s(i l, j l) ∈ p.edges := fun hl ↦ by
      have he : s(u, u') ∈ p.edges := by
        rw [← hl₀]
        exact (mem_filter.1 hl).2
      exact hu (p.fst_mem_support_of_mem_edges he)
    have hLsub : insert l₀ (univ.filter fun l ↦ s(i l, j l) ∈ p.edges) ⊆
        univ.filter fun l ↦ s(i l, j l) ∈ (cons h p).edges := by
      intro l hl
      rw [mem_filter, edges_cons]
      refine ⟨mem_univ _, ?_⟩
      rcases mem_insert.1 hl with hl | hl
      · rw [hl, hl₀]
        exact List.mem_cons.2 (Or.inl rfl)
      · exact List.mem_cons.2 (Or.inr (mem_filter.1 hl).2)
    have hLsum : d (qa l₀) (qb l₀) + ∑ l ∈ univ.filter (fun l ↦ s(i l, j l) ∈ p.edges),
        d (qa l) (qb l) ≤ ∑ l ∈ univ.filter (fun l ↦ s(i l, j l) ∈ (cons h p).edges),
          d (qa l) (qb l) :=
      calc d (qa l₀) (qb l₀) + ∑ l ∈ univ.filter (fun l ↦ s(i l, j l) ∈ p.edges),
            d (qa l) (qb l)
          = ∑ l ∈ insert l₀ (univ.filter fun l ↦ s(i l, j l) ∈ p.edges), d (qa l) (qb l) :=
            (sum_insert (f := fun l ↦ d (qa l) (qb l)) hl₀p).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hLsub fun l _ _ ↦ hd0 _ _
    have hV0 : ∀ w ∈ ((cons h p).support.toFinset.erase u).erase v, 0 ≤ r w := fun w hw ↦ by
      obtain ⟨hwv, hw⟩ := mem_erase.1 hw
      obtain ⟨hwu, hw⟩ := mem_erase.1 hw
      exact hr0 w (List.mem_toFinset.1 hw) hwu hwv
    have hL0 : 0 ≤ ∑ l ∈ univ.filter (fun l ↦ s(i l, j l) ∈ p.edges), d (qa l) (qb l) :=
      sum_nonneg fun l _ ↦ hd0 _ _
    by_cases hu'v : u' = v
    · refine ⟨a₀, ha₀, b₀, hu'v ▸ hb₀, ?_⟩
      have h1 := sum_nonneg hV0
      linarith
    · have hr0' : ∀ w ∈ p.support, w ≠ u' → w ≠ v → 0 ≤ r w := fun w hw _ hwv ↦
        hr0 w (hsupp w hw) (fun hwu ↦ hu (hwu ▸ hw)) hwv
      have hr' : ∀ w ∈ p.support, w ≠ u' → w ≠ v → ∀ a ∈ S w, ∀ b ∈ S w, d a b ≤ r w :=
        fun w hw _ hwv ↦ hr w (hsupp w hw) (fun hwu ↦ hu (hwu ▸ hw)) hwv
      obtain ⟨a', ha', b, hb, hab⟩ := ih hp' hu'v hr0' hr'
      have hdiam := hr u' (hsupp u' p.start_mem_support) h.ne' hu'v b₀ hb₀ a' ha'
      have hu'V : u' ∉ (p.support.toFinset.erase u').erase v := fun hw ↦
        ne_of_mem_erase (mem_of_mem_erase hw) rfl
      have hVsub : insert u' ((p.support.toFinset.erase u').erase v) ⊆
          ((cons h p).support.toFinset.erase u).erase v := by
        intro w hw
        rcases mem_insert.1 hw with hw | hw
        · rw [hw]
          exact mem_erase.2 ⟨hu'v, mem_erase.2 ⟨h.ne',
            List.mem_toFinset.2 (hsupp u' p.start_mem_support)⟩⟩
        · obtain ⟨hwv, hw⟩ := mem_erase.1 hw
          obtain ⟨-, hw⟩ := mem_erase.1 hw
          have hw' := List.mem_toFinset.1 hw
          exact mem_erase.2 ⟨hwv, mem_erase.2 ⟨fun hwu ↦ hu (hwu ▸ hw'),
            List.mem_toFinset.2 (hsupp w hw')⟩⟩
      have hVsum : r u' + ∑ w ∈ (p.support.toFinset.erase u').erase v, r w ≤
          ∑ w ∈ ((cons h p).support.toFinset.erase u).erase v, r w :=
        calc r u' + ∑ w ∈ (p.support.toFinset.erase u').erase v, r w
            = ∑ w ∈ insert u' ((p.support.toFinset.erase u').erase v), r w :=
              (sum_insert hu'V).symm
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hVsub fun w hw _ ↦ hV0 w hw
      refine ⟨a₀, ha₀, b, hb, ?_⟩
      linarith [hdt a₀ b₀ b, hdt b₀ a' b]

/-- **The triangle inequality between two marked vertices.** Let every adjacency of `G` be the
pair `s(i l, j l)` of a leg `l` with points `qa l ∈ S (i l)` and `qb l ∈ S (j l)`, and let `d ≥ 0`
be symmetric with the triangle inequality. If `i₀ ≠ j₀` are joined in `G` and `r w ≥ 0` bounds `d`
on `S w` for every `w ∉ {i₀, j₀}`, there are `a ∈ S i₀` and `b ∈ S j₀` with
`d a b ≤ ∑_{w ∉ {i₀, j₀}} r w + ∑_l d (qa l) (qb l)`. -/
theorem Reachable.exists_le_sum_add_sum [DecidableEq V] [Fintype V] [Fintype ι] {i₀ j₀ : V}
    (hR : G.Reachable i₀ j₀) (hij : i₀ ≠ j₀) (S : V → Set Q) (i j : ι → V) (qa qb : ι → Q)
    (hqa : ∀ l, qa l ∈ S (i l)) (hqb : ∀ l, qb l ∈ S (j l))
    (hG : ∀ u v, G.Adj u v → ∃ l, s(i l, j l) = s(u, v)) (d : Q → Q → ℝ)
    (hd0 : ∀ a b, 0 ≤ d a b) (hds : ∀ a b, d a b = d b a)
    (hdt : ∀ a b c, d a c ≤ d a b + d b c) (r : V → ℝ) (hr0 : ∀ w, w ≠ i₀ → w ≠ j₀ → 0 ≤ r w)
    (hr : ∀ w, w ≠ i₀ → w ≠ j₀ → ∀ a ∈ S w, ∀ b ∈ S w, d a b ≤ r w) :
    ∃ a ∈ S i₀, ∃ b ∈ S j₀,
      d a b ≤ ∑ w ∈ (univ.erase i₀).erase j₀, r w + ∑ l, d (qa l) (qb l) := by
  obtain ⟨p, hp⟩ := hR.exists_isPath
  obtain ⟨a, ha, b, hb, hab⟩ := Walk.exists_le_sum_add_sum S i j qa qb hqa hqb hG d hd0 hds hdt
    r p hp hij (fun w _ hw₁ hw₂ ↦ hr0 w hw₁ hw₂) fun w _ hw₁ hw₂ ↦ hr w hw₁ hw₂
  refine ⟨a, ha, b, hb, hab.trans (add_le_add ?_ ?_)⟩
  · refine sum_le_sum_of_subset_of_nonneg
      (erase_subset_erase _ (erase_subset_erase _ (subset_univ _))) fun w hw _ ↦ ?_
    obtain ⟨hwj, hw⟩ := mem_erase.1 hw
    exact hr0 w (ne_of_mem_erase hw) hwj
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ ↦ hd0 _ _

/-- **The weight condition between two marked vertices.** Let every adjacency of `G` be the pair
`s(i l, j l)` of a leg `l` with points `qa l ∈ S (i l)` and `qb l ∈ S (j l)`, and let `d ≥ 0` be
symmetric with the triangle inequality. If `i₀ ≠ j₀` are joined in `G`, the weights satisfy
`c w ≥ 1` and `e^{d a b} ≤ c w` on `S w` for every `w ∉ {i₀, j₀}`, `e^{dP a} ≤ c i₀` on `S i₀`,
`e^{dP' b} ≤ c j₀` on `S j₀`, and `D ≤ dP a + d a b + dP' b` on `S i₀ × S j₀`, then
`e^D ≤ ∏_w c w ∏_l e^{d (qa l) (qb l)}`. -/
theorem Reachable.exp_le_prod_mul_prod_exp [Fintype V] [Fintype ι] {i₀ j₀ : V}
    (hR : G.Reachable i₀ j₀) (hij : i₀ ≠ j₀) (S : V → Set Q) (i j : ι → V) (qa qb : ι → Q)
    (hqa : ∀ l, qa l ∈ S (i l)) (hqb : ∀ l, qb l ∈ S (j l))
    (hG : ∀ u v, G.Adj u v → ∃ l, s(i l, j l) = s(u, v)) (d : Q → Q → ℝ)
    (hd0 : ∀ a b, 0 ≤ d a b) (hds : ∀ a b, d a b = d b a)
    (hdt : ∀ a b c, d a c ≤ d a b + d b c) (dP dP' : Q → ℝ) (D : ℝ)
    (hD : ∀ a ∈ S i₀, ∀ b ∈ S j₀, D ≤ dP a + d a b + dP' b) (c : V → ℝ)
    (hc₁ : ∀ w, w ≠ i₀ → w ≠ j₀ → 1 ≤ c w)
    (hci : ∀ a ∈ S i₀, Real.exp (dP a) ≤ c i₀) (hcj : ∀ b ∈ S j₀, Real.exp (dP' b) ≤ c j₀)
    (hc : ∀ w, w ≠ i₀ → w ≠ j₀ → ∀ a ∈ S w, ∀ b ∈ S w, Real.exp (d a b) ≤ c w) :
    Real.exp D ≤ (∏ w, c w) * ∏ l, Real.exp (d (qa l) (qb l)) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := hR.exists_le_sum_add_sum hij S i j qa qb hqa hqb hG d hd0 hds
    hdt (fun w ↦ Real.log (c w)) (fun w h1 h2 ↦ Real.log_nonneg (hc₁ w h1 h2))
    fun w h1 h2 a' ha' b' hb' ↦ (Real.le_log_iff_exp_le (zero_lt_one.trans_le (hc₁ w h1 h2))).2
      (hc w h1 h2 a' ha' b' hb')
  have hj : j₀ ∈ univ.erase i₀ := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  have hmid : Real.exp (∑ w ∈ (univ.erase i₀).erase j₀, Real.log (c w)) =
      ∏ w ∈ (univ.erase i₀).erase j₀, c w := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun w hw ↦ Real.exp_log ?_
    obtain ⟨hwj, hw⟩ := mem_erase.1 hw
    exact zero_lt_one.trans_le (hc₁ w (ne_of_mem_erase hw) hwj)
  have hprod : ∏ w, c w = c i₀ * (c j₀ * ∏ w ∈ (univ.erase i₀).erase j₀, c w) := by
    rw [← mul_prod_erase univ c (mem_univ i₀), ← mul_prod_erase (univ.erase i₀) c hj]
  have hci0 : 0 ≤ c i₀ := (Real.exp_pos _).le.trans (hci a ha)
  calc Real.exp D ≤ Real.exp (dP a + d a b + dP' b) := Real.exp_le_exp.2 (hD a ha b hb)
    _ = Real.exp (dP a) * Real.exp (d a b) * Real.exp (dP' b) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ c i₀ * Real.exp (∑ w ∈ (univ.erase i₀).erase j₀, Real.log (c w) +
          ∑ l, d (qa l) (qb l)) * c j₀ :=
        mul_le_mul (mul_le_mul (hci a ha) (Real.exp_le_exp.2 hab) (Real.exp_pos _).le hci0)
          (hcj b hb) (Real.exp_pos _).le (mul_nonneg hci0 (Real.exp_pos _).le)
    _ = (∏ w, c w) * ∏ l, Real.exp (d (qa l) (qb l)) := by
        rw [Real.exp_add, hmid, Real.exp_sum, hprod]
        ring

end SimpleGraph
