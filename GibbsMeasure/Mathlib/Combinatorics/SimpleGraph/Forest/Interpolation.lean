/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Penrose
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Pi
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.CubeIntegral
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.MixedPartial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forest interpolation

For an edge set `K` of pairs of a finite vertex type, weights `x : Sym2 V → ℝ` and a level `u`, the
**forest interpolation** `SimpleGraph.forestInterpolation K x u : Sym2 V → ℝ` takes, at a pair
`s(a, b)` joined by `K`, the minimum weight of the edges of `K` separating `a` from `b`
(`SimpleGraph.separatingEdges`; for a forest, the edges of the path from `a` to `b`), with value `1`
if there is none (as for `a = b`), and the value `u` at the pairs not joined by `K`
(`SimpleGraph.crossPairs K`). It is the interpolation point of the forest formula of Brydges and
Kennedy and of Abdesselam and Rivasseau.

* `separatingEdges_eq_edges`, `forestInterpolation_eq_inf'_edges`: in a forest, the separating
  edges of `a, b` are the edges of the path from `a` to `b`, so `x^K(u)` at `s(a, b)` is the
  minimum weight on that path;
* `forestInterpolation_eq_add_smul`: it is affine in `u`, along the cross pairs;
* `forestInterpolation_empty_one`: for `K = ∅` and `u = 1` it is the constant `1`;
* `forestInterpolation_insert`: **merging two components**: adding a cross pair `ℓ` with weight `w`
  at most the weights of `K` leaves the interpolation at level `w` unchanged;
* `forestsAbove K`, the forests containing `K`, and `mem_crossPairs_of_mem_forestsAbove`,
  `insert_mem_forestsAbove`, `mem_forestsAbove_insert_iff`, `crossPairs_insert_ssubset`.

## Searches

Mathlib `d13f23b7` has acyclicity and bridges (`isAcyclic_sup_fromEdgeSet_iff`,
`IsAcyclic.sup_edge_of_not_reachable`); the carrier has `reachable_sup_edge_iff` (`Penrose`). No
forest interpolation, BKAR or forest formula in Mathlib or the carrier (searched `forest`, `BKAR`,
`Brydges`, `interpolation` in `Mathlib/Combinatorics`, `GibbsMeasure/`).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph of an edge set. -/
abbrev ofEdges (K : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (K : Set (Sym2 V))

/-- Reachability in the graph of `K`, as a predicate on unordered pairs. -/
def reachableSym2 (K : Finset (Sym2 V)) : Sym2 V → Prop :=
  Sym2.lift ⟨fun a b ↦ (ofEdges K).Reachable a b,
    fun _ _ ↦ propext ⟨Reachable.symm, Reachable.symm⟩⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem reachableSym2_mk (K : Finset (Sym2 V)) (a b : V) :
    reachableSym2 K s(a, b) ↔ (ofEdges K).Reachable a b := Iff.rfl

open Classical in
/-- The pairs whose endpoints are not joined by `K`. -/
noncomputable def crossPairs (K : Finset (Sym2 V)) : Finset (Sym2 V) :=
  univ.filter fun ℓ ↦ ¬ reachableSym2 K ℓ

omit [DecidableEq V] in
theorem mem_crossPairs {K : Finset (Sym2 V)} {ℓ : Sym2 V} :
    ℓ ∈ crossPairs K ↔ ¬ reachableSym2 K ℓ := by
  simp [crossPairs]

open Classical in
/-- The edges of `K` whose removal disconnects `a` from `b`. -/
noncomputable def separatingEdges (K : Finset (Sym2 V)) (a b : V) : Finset (Sym2 V) :=
  K.filter fun m ↦ ¬ (ofEdges (K.erase m)).Reachable a b

theorem mem_separatingEdges {K : Finset (Sym2 V)} {a b : V} {m : Sym2 V} :
    m ∈ separatingEdges K a b ↔ m ∈ K ∧ ¬ (ofEdges (K.erase m)).Reachable a b := by
  simp [separatingEdges]

theorem separatingEdges_comm (K : Finset (Sym2 V)) (a b : V) :
    separatingEdges K a b = separatingEdges K b a := by
  ext m
  simp only [mem_separatingEdges, reachable_comm]

open Classical in
/-- The value of the forest interpolation at a pair `a, b`: the minimum of `x` over the edges
of `K` separating `a` from `b` if `K` joins them (`1` if there is none, as for `a = b`), and `u`
if `K` does not join them. -/
noncomputable def forestValue (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (u : ℝ) (a b : V) : ℝ :=
  if (ofEdges K).Reachable a b then
    if h : (separatingEdges K a b).Nonempty then (separatingEdges K a b).inf' h x else 1
  else u

theorem forestValue_comm (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (u : ℝ) (a b : V) :
    forestValue K x u a b = forestValue K x u b a := by
  simp only [forestValue, reachable_comm, separatingEdges_comm K a b]

/-- **The forest interpolation** `x^K(u)`: at a pair joined by `K`, the minimum weight `x` on the
edges of `K` separating its endpoints (for a forest, the edges of the path between them); at the
other pairs, `u`. -/
noncomputable def forestInterpolation (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (u : ℝ) :
    Sym2 V → ℝ :=
  Sym2.lift ⟨forestValue K x u, forestValue_comm K x u⟩

@[simp] theorem forestInterpolation_mk (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (u : ℝ)
    (a b : V) : forestInterpolation K x u s(a, b) = forestValue K x u a b := rfl

theorem forestInterpolation_of_mem_crossPairs {K : Finset (Sym2 V)} (x : Sym2 V → ℝ) (u : ℝ)
    {ℓ : Sym2 V} (hℓ : ℓ ∈ crossPairs K) : forestInterpolation K x u ℓ = u := by
  induction ℓ using Sym2.ind with
  | _ a b =>
    rw [mem_crossPairs, reachableSym2_mk] at hℓ
    simp [forestValue, hℓ]

theorem forestInterpolation_of_notMem_crossPairs {K : Finset (Sym2 V)} (x : Sym2 V → ℝ)
    (u v : ℝ) {ℓ : Sym2 V} (hℓ : ℓ ∉ crossPairs K) :
    forestInterpolation K x u ℓ = forestInterpolation K x v ℓ := by
  induction ℓ using Sym2.ind with
  | _ a b =>
    rw [mem_crossPairs, reachableSym2_mk, not_not] at hℓ
    simp [forestValue, hℓ]

/-- The interpolation is affine in `u`, along the cross pairs. -/
theorem forestInterpolation_eq_add_smul (K : Finset (Sym2 V)) (x : Sym2 V → ℝ) (u : ℝ) :
    forestInterpolation K x u =
      forestInterpolation K x 0 + u • ∑ ℓ ∈ crossPairs K, Pi.single ℓ (1 : ℝ) := by
  ext m
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  by_cases hm : m ∈ crossPairs K
  · simp [hm, forestInterpolation_of_mem_crossPairs x _ hm]
  · simp [hm, forestInterpolation_of_notMem_crossPairs x u 0 hm]

theorem forestInterpolation_empty_one (x : Sym2 V → ℝ) : forestInterpolation ∅ x 1 = 1 := by
  ext ℓ
  induction ℓ using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab
      simp [forestValue, separatingEdges]
    · have : ¬ (ofEdges (∅ : Finset (Sym2 V))).Reachable a b := by
        simp [ofEdges, fromEdgeSet_empty, reachable_bot, hab]
      simp [forestValue, this]

omit [Fintype V] in
theorem ofEdges_insert (K : Finset (Sym2 V)) (c d : V) :
    ofEdges (insert s(c, d) K) = ofEdges K ⊔ edge c d := by
  rw [ofEdges, ofEdges, edge, Finset.coe_insert, Set.insert_eq, fromEdgeSet_union, sup_comm]

omit [Fintype V] [DecidableEq V] in
theorem ofEdges_mono {K L : Finset (Sym2 V)} (h : K ⊆ L) : ofEdges K ≤ ofEdges L :=
  fromEdgeSet_mono (Finset.coe_subset.2 h)

omit [DecidableEq V] in
theorem not_isDiag_of_mem_crossPairs {K : Finset (Sym2 V)} {ℓ : Sym2 V}
    (hℓ : ℓ ∈ crossPairs K) : ¬ ℓ.IsDiag := by
  induction ℓ using Sym2.ind with
  | _ a b =>
    rw [mem_crossPairs, reachableSym2_mk] at hℓ
    rintro (rfl : a = b)
    exact hℓ Reachable.rfl

omit [DecidableEq V] in
theorem notMem_of_mem_crossPairs {K : Finset (Sym2 V)} {ℓ : Sym2 V}
    (hℓ : ℓ ∈ crossPairs K) : ℓ ∉ K := by
  intro hK
  have hd := not_isDiag_of_mem_crossPairs hℓ
  induction ℓ using Sym2.ind with
  | _ a b =>
    rw [mem_crossPairs, reachableSym2_mk] at hℓ
    exact hℓ (Adj.reachable ((fromEdgeSet_adj _).2 ⟨hK, fun h ↦ hd (Sym2.mk_isDiag_iff.2 h)⟩))

theorem crossPairs_insert_ssubset {K : Finset (Sym2 V)} {ℓ : Sym2 V} (hℓ : ℓ ∈ crossPairs K) :
    crossPairs (insert ℓ K) ⊂ crossPairs K := by
  refine Finset.ssubset_iff_of_subset (fun m hm ↦ ?_) |>.2 ⟨ℓ, hℓ, ?_⟩
  · rw [mem_crossPairs] at hm ⊢
    induction m using Sym2.ind with
    | _ a b => exact fun h ↦ hm (h.mono (ofEdges_mono (Finset.subset_insert _ _)))
  · have hd := not_isDiag_of_mem_crossPairs hℓ
    rw [mem_crossPairs, not_not]
    induction ℓ using Sym2.ind with
    | _ a b =>
      exact Adj.reachable ((fromEdgeSet_adj _).2 ⟨by simp,
        fun h ↦ hd (Sym2.mk_isDiag_iff.2 h)⟩)

/-- **Merging two components.** Adding a cross pair `ℓ` of `K` with weight `w`, at most the
weights of `K`, does not change the interpolation at level `w`. -/
theorem forestInterpolation_insert {K : Finset (Sym2 V)} {ℓ : Sym2 V} (hℓ : ℓ ∈ crossPairs K)
    {x : Sym2 V → ℝ} {w : ℝ} (hw : ∀ m ∈ K, w ≤ x m) :
    forestInterpolation (insert ℓ K) (update x ℓ w) w = forestInterpolation K x w := by
  have hℓK := notMem_of_mem_crossPairs hℓ
  induction ℓ using Sym2.ind with
  | _ c d =>
  rw [mem_crossPairs, reachableSym2_mk] at hℓ
  have hreach : ∀ (L : Finset (Sym2 V)) (a b : V), (ofEdges (insert s(c, d) L)).Reachable a b ↔
      (ofEdges L).Reachable a b ∨ ((ofEdges L).Reachable a c ∧ (ofEdges L).Reachable d b) ∨
        ((ofEdges L).Reachable a d ∧ (ofEdges L).Reachable c b) := fun L a b ↦ by
    rw [ofEdges_insert]
    exact reachable_sup_edge_iff c d a b
  have herase : (insert s(c, d) K).erase s(c, d) = K := Finset.erase_insert hℓK
  ext p
  induction p using Sym2.ind with
  | _ a b =>
  simp only [forestInterpolation_mk, forestValue]
  by_cases hab : (ofEdges K).Reachable a b
  · have hab' : (ofEdges (insert s(c, d) K)).Reachable a b :=
      hab.mono (ofEdges_mono (Finset.subset_insert _ _))
    have hsep : separatingEdges (insert s(c, d) K) a b = separatingEdges K a b := by
      ext m
      simp only [mem_separatingEdges, Finset.mem_insert]
      constructor
      · rintro ⟨hm | hm, hnr⟩
        · subst hm
          rw [herase] at hnr
          exact absurd hab hnr
        · refine ⟨hm, fun h ↦ hnr (h.mono (ofEdges_mono ?_))⟩
          exact Finset.erase_subset_erase _ (Finset.subset_insert _ _)
      · rintro ⟨hm, hnr⟩
        refine ⟨Or.inr hm, fun h ↦ ?_⟩
        have hmℓ : m ≠ s(c, d) := fun h ↦ hℓK (h ▸ hm)
        rw [Finset.erase_insert_of_ne hmℓ.symm, hreach] at h
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnr h
        · have hs := ofEdges_mono (K := K.erase m) (L := K) (Finset.erase_subset _ _)
          exact hℓ ((h1.mono hs).symm.trans (hab.trans (h2.mono hs).symm))
        · have hs := ofEdges_mono (K := K.erase m) (L := K) (Finset.erase_subset _ _)
          exact hℓ ((h2.mono hs).trans (hab.symm.trans (h1.mono hs)))
    have hx : ∀ m ∈ separatingEdges K a b, update x s(c, d) w m = x m := fun m hm ↦ by
      have hmK := (mem_separatingEdges.1 hm).1
      exact update_of_ne (fun h : m = s(c, d) ↦ hℓK (h ▸ hmK)) _ _
    rw [ite_eq_left hab', ite_eq_left hab, hsep]
    split_ifs with hne
    · exact Finset.inf'_congr hne rfl hx
    · rfl
  · rw [ite_eq_right hab]
    by_cases hab' : (ofEdges (insert s(c, d) K)).Reachable a b
    · rw [ite_eq_left hab']
      have hmem : s(c, d) ∈ separatingEdges (insert s(c, d) K) a b := by
        rw [mem_separatingEdges, herase]
        exact ⟨Finset.mem_insert_self _ _, hab⟩
      rw [dite_eq_left ⟨_, hmem⟩]
      refine le_antisymm ((Finset.inf'_le _ hmem).trans_eq (update_self _ _ _)) ?_
      refine Finset.le_inf' _ _ fun m hm ↦ ?_
      rcases Finset.mem_insert.1 (mem_separatingEdges.1 hm).1 with h | h
      · rw [h, update_self]
      · rw [update_of_ne (fun h' : m = s(c, d) ↦ hℓK (h' ▸ h))]
        exact hw m h
    · rw [ite_eq_right hab']

theorem continuous_forestInterpolation (K : Finset (Sym2 V)) (u : ℝ) :
    Continuous fun x : Sym2 V → ℝ ↦ forestInterpolation K x u := by
  refine continuous_pi fun p ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
  simp only [forestInterpolation_mk, forestValue]
  split_ifs with h hne
  · exact Continuous.finset_inf'_apply hne fun m _ ↦ continuous_apply m
  · exact continuous_const
  · exact continuous_const

open Classical in
/-- The forests containing `K`: edge sets `F ⊇ K` of pairs of distinct vertices whose graph is
acyclic. -/
noncomputable def forestsAbove (K : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  (⊤ : SimpleGraph V).edgeFinset.powerset.filter fun F ↦ K ⊆ F ∧ (ofEdges F).IsAcyclic

theorem mem_forestsAbove {K F : Finset (Sym2 V)} :
    F ∈ forestsAbove K ↔ (∀ m ∈ F, ¬ m.IsDiag) ∧ K ⊆ F ∧ (ofEdges F).IsAcyclic := by
  simp only [forestsAbove, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm ↦ ?_, h2⟩
    have := h1 hm
    rw [mem_edgeFinset, edgeSet_top] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm ↦ ?_, h2⟩
    rw [mem_edgeFinset, edgeSet_top]
    exact h1 m hm

theorem mem_crossPairs_of_mem_forestsAbove {K F : Finset (Sym2 V)} (hF : F ∈ forestsAbove K)
    {ℓ : Sym2 V} (hℓF : ℓ ∈ F) (hℓK : ℓ ∉ K) : ℓ ∈ crossPairs K := by
  obtain ⟨hdiag, hKF, hac⟩ := mem_forestsAbove.1 hF
  have hd := hdiag ℓ hℓF
  induction ℓ using Sym2.ind with
  | _ c d =>
  rw [mem_crossPairs, reachableSym2_mk]
  have hcd : c ≠ d := fun h ↦ hd (Sym2.mk_isDiag_iff.2 h)
  have hle : ofEdges K ⊔ edge c d ≤ ofEdges F := by
    rw [← ofEdges_insert]
    exact ofEdges_mono (Finset.insert_subset hℓF hKF)
  intro hr
  rcases (isAcyclic_sup_fromEdgeSet_iff.1 (hac.anti hle)).2 hr with h | h
  · exact hcd h
  · exact hℓK ((fromEdgeSet_adj _).1 h).1

theorem insert_mem_forestsAbove {K : Finset (Sym2 V)} (hK : K ∈ forestsAbove K) {ℓ : Sym2 V}
    (hℓ : ℓ ∈ crossPairs K) : insert ℓ K ∈ forestsAbove (insert ℓ K) := by
  obtain ⟨hdiag, -, hac⟩ := mem_forestsAbove.1 hK
  have hd := not_isDiag_of_mem_crossPairs hℓ
  refine mem_forestsAbove.2 ⟨fun m hm ↦ ?_, subset_rfl, ?_⟩
  · rcases Finset.mem_insert.1 hm with rfl | h
    · exact hd
    · exact hdiag m h
  · induction ℓ using Sym2.ind with
    | _ c d =>
    rw [mem_crossPairs, reachableSym2_mk] at hℓ
    rw [ofEdges_insert]
    exact hac.sup_edge_of_not_reachable hℓ

theorem mem_forestsAbove_insert_iff {K F : Finset (Sym2 V)} {ℓ : Sym2 V} :
    F ∈ forestsAbove (insert ℓ K) ↔ F ∈ forestsAbove K ∧ ℓ ∈ F := by
  simp only [mem_forestsAbove, Finset.insert_subset_iff]
  tauto

omit [Fintype V] [DecidableEq V] in
theorem mem_of_mem_edges_ofEdges {K : Finset (Sym2 V)} {a b : V} (p : (ofEdges K).Walk a b)
    {m : Sym2 V} (hm : m ∈ p.edges) : m ∈ K := by
  have := p.edges_subset_edgeSet hm
  rw [ofEdges, edgeSet_fromEdgeSet] at this
  exact this.1

/-- **In a forest the separating edges are the edges of the path.** -/
theorem separatingEdges_eq_edges {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic) {a b : V}
    (p : (ofEdges K).Walk a b) (hp : p.IsPath) :
    separatingEdges K a b = p.edges.toFinset := by
  ext m
  rw [mem_separatingEdges, List.mem_toFinset]
  constructor
  · rintro ⟨hmK, hnr⟩
    by_contra hm
    refine hnr ⟨p.transfer _ fun e he ↦ ?_⟩
    rw [ofEdges, edgeSet_fromEdgeSet]
    refine ⟨Finset.mem_erase.2 ⟨fun h ↦ hm (h ▸ he), mem_of_mem_edges_ofEdges p he⟩, ?_⟩
    exact (p.edges_subset_edgeSet he |> fun h ↦ by
      rw [ofEdges, edgeSet_fromEdgeSet] at h; exact h.2)
  · intro hm
    refine ⟨mem_of_mem_edges_ofEdges p hm, ?_⟩
    rintro ⟨q⟩
    have hle : ofEdges (K.erase m) ≤ ofEdges K := ofEdges_mono (Finset.erase_subset _ _)
    have hq' : (q.bypass.mapLe hle).IsPath := (Walk.isPath_mapLe hle).2 (q.bypass_isPath)
    have heq := (hK.subsingleton_path a b).elim ⟨p, hp⟩ ⟨_, hq'⟩
    have hmq : m ∈ (q.bypass.mapLe hle).edges := by
      rw [← congrArg (fun r : (ofEdges K).Path a b ↦ r.1.edges) heq]
      exact hm
    rw [Walk.edges_mapLe_eq_edges] at hmq
    have := mem_of_mem_edges_ofEdges q (q.edges_bypass_subset_edges hmq)
    exact (Finset.mem_erase.1 this).1 rfl

/-- **The forest interpolation is the minimum weight on the path**: in a forest, at a pair joined by
a nonempty path `p`, `x^K(u)` is the minimum of `x` over the edges of `p`. -/
theorem forestInterpolation_eq_inf'_edges {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic)
    (x : Sym2 V → ℝ) (u : ℝ) {a b : V} (p : (ofEdges K).Walk a b) (hp : p.IsPath)
    (hne : p.edges.toFinset.Nonempty) :
    forestInterpolation K x u s(a, b) = p.edges.toFinset.inf' hne x := by
  rw [forestInterpolation_mk, forestValue, ite_eq_left ⟨p⟩]
  have hs := separatingEdges_eq_edges hK p hp
  rw [dite_eq_left (hs ▸ hne)]
  exact Finset.inf'_congr _ hs fun _ _ ↦ rfl

section Formula

open MeasureTheory Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem continuous_iteratedFDeriv_forestInterpolation {f : (Sym2 V → ℝ) → E}
    (hf : ContDiff ℝ ∞ f) (F : Finset (Sym2 V)) (n : ℕ) (m : Fin n → Sym2 V → ℝ) :
    Continuous fun y ↦ iteratedFDeriv ℝ n f (forestInterpolation F y 0) m :=
  (continuous_eval_const m).comp
    ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_forestInterpolation F 0))

omit [Fintype V] [DecidableEq V] in
/-- The fundamental theorem of calculus along a line. -/
theorem eq_add_intervalIntegral_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} (hf : ContDiff ℝ 1 f) (a v : X) (u : ℝ) :
    f (a + u • v) = f a + ∫ w in (0 : ℝ)..u, fderiv ℝ f (a + w • v) v := by
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w ↦ f (a + w • v)) (fderiv ℝ f (a + w • v) v) w :=
    fun w ↦ by
      have h := ((hf.differentiable one_ne_zero) (a + w • v)).hasFDerivAt.comp_hasDerivAt w
        (((hasDerivAt_id w).smul_const v).const_add a)
      simpa [Function.comp_def] using h
  have hcont : Continuous fun w : ℝ ↦ fderiv ℝ f (a + w • v) v :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hderiv w)
    (hcont.intervalIntegrable _ _)]
  simp

/-- **The forest expansion above a forest `K`** (the induction behind the forest formula): for
`0 ≤ u ≤` the weights `x` of `K`, `f (x^K(u))` is the sum over the forests `F ⊇ K` of the
integrals over `[0, u]^{F \ K}` of `∂^{F \ K} f (x^F(·, 0))`. -/
theorem forestExpansion (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) (n : ℕ) :
    ∀ (K : Finset (Sym2 V)), #(crossPairs K) = n → K ∈ forestsAbove K →
      ∀ (f : (Sym2 V → ℝ) → E), ContDiff ℝ ∞ f → ∀ (x : Sym2 V → ℝ) (u : ℝ), 0 ≤ u →
        (∀ m ∈ K, u ≤ x m) →
          f (forestInterpolation K x u) = ∑ F ∈ forestsAbove K, cubeIntegral (F \ K) u
            (fun y ↦ iteratedFDeriv ℝ #(F \ K) f (forestInterpolation F y 0)
              (fun l ↦ Pi.single (e (F \ K) l : Sym2 V) 1)) x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hn hK f hf x u hu hxu
  set C := crossPairs K
  set v : Sym2 V → ℝ := ∑ ℓ ∈ C, Pi.single ℓ 1
  set a := forestInterpolation K x 0
  set ψ : Finset (Sym2 V) → (Sym2 V → ℝ) → E := fun F y ↦
    iteratedFDeriv ℝ #(F \ K) f (forestInterpolation F y 0)
      (fun l ↦ Pi.single (e (F \ K) l : Sym2 V) 1) with hψ
  have hψc : ∀ F, Continuous (ψ F) := fun F ↦
    continuous_iteratedFDeriv_forestInterpolation hf F _ _
  have hline : ∀ w, forestInterpolation K x w = a + w • v := forestInterpolation_eq_add_smul K x
  have hftc : f (forestInterpolation K x u) =
      f a + ∫ w in (0 : ℝ)..u, fderiv ℝ f (a + w • v) v := by
    rw [hline]
    exact eq_add_intervalIntegral_fderiv (hf.of_le (by simp)) a v u
  -- the integrand, by merging and the induction hypothesis
  have hint : ∀ w ∈ Icc (0 : ℝ) u, fderiv ℝ f (a + w • v) v = ∑ ℓ ∈ C,
      ∑ F ∈ forestsAbove (insert ℓ K), cubeIntegral (F \ insert ℓ K) w (ψ F) (update x ℓ w) := by
    intro w hw
    rw [← hline w, map_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hwK : ∀ m ∈ K, w ≤ x m := fun m hm ↦ hw.2.trans (hxu m hm)
    rw [← forestInterpolation_insert hℓ hwK]
    have hlt : #(crossPairs (insert ℓ K)) < n := hn ▸ Finset.card_lt_card
      (crossPairs_insert_ssubset hℓ)
    have hf' : ContDiff ℝ ∞ fun z ↦ fderiv ℝ f z (Pi.single ℓ 1) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [ih _ hlt (insert ℓ K) rfl (insert_mem_forestsAbove hK hℓ) _ hf' (update x ℓ w) w hw.1
      (fun m hm ↦ ?_)]
    · refine Finset.sum_congr rfl fun F hF ↦ ?_
      obtain ⟨hFK, hℓF⟩ := (mem_forestsAbove_insert_iff).1 hF
      refine cubeIntegral_congr fun y ↦ ?_
      exact hf.iteratedFDeriv_single_erase
        (Finset.mem_sdiff.2 ⟨hℓF, notMem_of_mem_crossPairs hℓ⟩)
        (fun m ↦ by simp only [Finset.mem_sdiff, Finset.mem_insert]; tauto) _ _ _
    · rcases Finset.mem_insert.1 hm with rfl | hm
      · simp
      · rw [update_of_ne (fun h : m = ℓ ↦ notMem_of_mem_crossPairs hℓ (h ▸ hm))]
        exact hwK m hm
  -- integrability of the pieces
  have hII : ∀ ℓ ∈ C, ∀ F ∈ forestsAbove (insert ℓ K), IntervalIntegrable
      (fun w ↦ cubeIntegral (F \ insert ℓ K) w (ψ F) (update x ℓ w)) volume 0 u := by
    intro ℓ _ F _
    have h := integrableOn_cubeIntegral_erase (F \ K) ℓ (u := u) (hψc F) x
    rw [← Finset.sdiff_insert] at h
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 h
  rw [hftc, intervalIntegral.integral_congr (g := fun w ↦ ∑ ℓ ∈ C,
      ∑ F ∈ forestsAbove (insert ℓ K), cubeIntegral (F \ insert ℓ K) w (ψ F) (update x ℓ w))
      (fun w hw ↦ hint w (by rwa [uIcc_of_le hu] at hw))]
  rw [intervalIntegral.integral_finsetSum (f := fun ℓ w ↦ ∑ F ∈ forestsAbove (insert ℓ K),
      cubeIntegral (F \ insert ℓ K) w (ψ F) (update x ℓ w))
      (fun ℓ hℓ ↦ by
        have h := IntervalIntegrable.sum _ fun F hF ↦ hII ℓ hℓ F hF
        convert h using 1
        ext w
        simp [Finset.sum_apply])]
  rw [Finset.sum_congr rfl fun ℓ hℓ ↦ intervalIntegral.integral_finsetSum
      (f := fun F w ↦ cubeIntegral (F \ insert ℓ K) w (ψ F) (update x ℓ w))
      fun F hF ↦ hII ℓ hℓ F hF]
  rw [Finset.sum_comm' (s' := fun F ↦ F \ K) (t' := forestsAbove K) (fun ℓ F ↦ by
    constructor
    · rintro ⟨hℓ, hF⟩
      obtain ⟨hFK, hℓF⟩ := (mem_forestsAbove_insert_iff).1 hF
      exact ⟨Finset.mem_sdiff.2 ⟨hℓF, notMem_of_mem_crossPairs hℓ⟩, hFK⟩
    · rintro ⟨hℓ, hF⟩
      obtain ⟨hℓF, hℓK⟩ := Finset.mem_sdiff.1 hℓ
      exact ⟨mem_crossPairs_of_mem_forestsAbove hF hℓF hℓK,
        (mem_forestsAbove_insert_iff).2 ⟨hF, hℓF⟩⟩)]
  have hrhs : ∀ F ∈ forestsAbove K, cubeIntegral (F \ K) u (ψ F) x =
      (if F = K then f a else 0) + ∑ ℓ ∈ F \ K,
        ∫ w in (0 : ℝ)..u, cubeIntegral (F \ insert ℓ K) w (ψ F) (update x ℓ w) := by
    intro F hF
    by_cases hFK : F = K
    · subst hFK
      have h0 : ∀ (k : ℕ) (hk : k = 0) (m : Fin k → Sym2 V → ℝ),
          iteratedFDeriv ℝ k f (forestInterpolation F x 0) m = f a := by
        intro k hk m
        subst hk
        simp [a]
      simp only [Finset.sdiff_self, cubeIntegral_empty, Finset.sum_empty, add_zero, ite_true]
      exact h0 _ (by simp) _
    · have hKF := (mem_forestsAbove.1 hF).2.1
      have hne : (F \ K).Nonempty :=
        Finset.sdiff_nonempty.2 fun h ↦ hFK (Finset.Subset.antisymm h hKF)
      rw [cubeIntegral_eq_sum_setIntegral hne (hψc F) x, ite_eq_right hFK, zero_add]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [intervalIntegral.integral_of_le hu, ← integral_Icc_eq_integral_Ioc,
        Finset.sdiff_insert]
  rw [Finset.sum_congr rfl hrhs, Finset.sum_add_distrib, Finset.sum_ite_eq' _ K, ite_eq_left hK]

theorem empty_mem_forestsAbove : (∅ : Finset (Sym2 V)) ∈ forestsAbove ∅ :=
  mem_forestsAbove.2 ⟨by simp, subset_rfl, by simp [ofEdges, fromEdgeSet_empty, isAcyclic_bot]⟩

/-- **The forest formula** of Brydges–Kennedy and Abdesselam–Rivasseau (BKAR). For a smooth
`f : (Sym2 V → ℝ) → E` of the pair variables of a finite vertex set,
`f 1 = ∑_F ∫_{[0,1]^F} (∏_{ℓ ∈ F} ∂_ℓ) f (x^F(h)) dh`, the sum over the forests `F` on `V`
(`forestsAbove ∅`), where `x^F(h) = forestInterpolation F h 0` is `1` on the diagonal, the minimum
of `h` over the edges of `F` separating `a` from `b` (the edges of the path) when `F` joins them,
and `0` otherwise. The derivatives are taken in the order of any enumerations `e F`. -/
theorem eq_sum_forest_setIntegral_iteratedFDeriv {f : (Sym2 V → ℝ) → E} (hf : ContDiff ℝ ∞ f)
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) :
    f 1 = ∑ F ∈ forestsAbove ∅, ∫ h in Icc (0 : F → ℝ) 1,
      iteratedFDeriv ℝ #F f (forestInterpolation F (updateFinset 0 F h) 0)
        (fun l ↦ Pi.single (e F l : Sym2 V) 1) := by
  have h := forestExpansion e _ ∅ rfl empty_mem_forestsAbove f hf 0 1 zero_le_one (by simp)
  rw [forestInterpolation_empty_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have key : ∀ D : Finset (Sym2 V), D = F → ∀ z,
      iteratedFDeriv ℝ #D f z (fun l ↦ Pi.single (e D l : Sym2 V) 1) =
        iteratedFDeriv ℝ #F f z (fun l ↦ Pi.single (e F l : Sym2 V) 1) := by
    rintro D rfl z
    rfl
  simp only [key _ (Finset.sdiff_empty)]
  rw [Finset.sdiff_empty, cubeIntegral, pi_restrict_Icc]
  rfl

end Formula

end SimpleGraph
