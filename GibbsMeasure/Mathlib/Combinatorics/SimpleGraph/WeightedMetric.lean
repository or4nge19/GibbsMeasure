/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Weighted path metrics of graphs

For a cost `c : V → V → ℝ` on the edges of a simple graph, the **weighted length** of a walk is the
sum of `c u v` over its edges (`SimpleGraph.Walk.weightedLength`, summed over `Walk.darts`), and
the **weighted distance** `G.weightedDist c u v` is the infimum of the weighted lengths of the walks
from `u` to `v`; as for `SimpleGraph.dist`, it is `0` when there is no such walk. For `c = 1` it
is `SimpleGraph.dist` (`SimpleGraph.weightedDist_one`).

For nonnegative costs:

* `weightedDist_le`: a walk bounds the distance from above; `weightedDist_nonneg`,
  `weightedDist_self`, `weightedDist_comm` (symmetric costs), `weightedDist_triangle`;
* `Reachable.exists_walk_weightedLength_lt`: the infimum is approached by walks;
* `Reachable.sub_le_weightedDist`: a function with `F v - F u ≤ c u v` along the edges is
  `1`-Lipschitz for the weighted distance, `F v - F u ≤ G.weightedDist c u v`, the lower-bound
  principle (McShane);
* `weightedDist_le_weightedLength_of_mem_support`: every vertex of a walk from `u` is at weighted
  distance from `u` at most the weighted length of the walk;
* `Walk.mul_length_le_weightedLength`: costs at least `m` give `m * length ≤ weightedLength`;
  `mul_dist_le_weightedDist`: costs at least `m ≥ 0` give `m * G.dist ≤ G.weightedDist c`.

Searched (pin `d13f23b7`): `Mathlib/Combinatorics/SimpleGraph/{Metric,Walks,Paths}` (`dist`,
`edist`, unweighted); GibbsMeasure `Combinatorics/SimpleGraph/Metric.lean` (integer Lipschitz
functions); Mathlib PRs "weighted path metric", "weighted distance graph" (none).
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (c : V → V → ℝ)

namespace Walk

/-- The **weighted length** of a walk: the sum of the costs `c u v` of its edges `(u, v)`. -/
def weightedLength {u v : V} (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d ↦ c d.fst d.snd).sum

@[simp]
theorem weightedLength_nil (u : V) : (nil : G.Walk u u).weightedLength c = 0 := by
  simp [weightedLength]

@[simp]
theorem weightedLength_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).weightedLength c = c u v + p.weightedLength c := by
  simp [weightedLength]

@[simp]
theorem weightedLength_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).weightedLength c = p.weightedLength c + q.weightedLength c := by
  simp [weightedLength, darts_append]

theorem weightedLength_reverse (hc : ∀ u v, c u v = c v u) {u v : V} (p : G.Walk u v) :
    p.reverse.weightedLength c = p.weightedLength c := by
  simp only [weightedLength, darts_reverse, List.map_reverse, List.map_map, List.sum_reverse]
  congr 2
  funext d
  exact hc _ _

variable {c}

theorem weightedLength_nonneg (hc : ∀ u v, 0 ≤ c u v) {u v : V} (p : G.Walk u v) :
    0 ≤ p.weightedLength c :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
    exact hc _ _

/-- Costs at least `m` along a walk give `m * length ≤ weightedLength`. -/
theorem mul_length_le_weightedLength {m : ℝ} {u v : V} (p : G.Walk u v)
    (hm : ∀ d ∈ p.darts, m ≤ c d.fst d.snd) : m * p.length ≤ p.weightedLength c := by
  have h := List.length_nsmul_le_sum (p.darts.map fun d ↦ c d.fst d.snd) m fun x hx ↦ by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    exact hm d hd
  rwa [List.length_map, length_darts, nsmul_eq_mul, mul_comm] at h

/-- **A function changing along each edge by at most its cost** changes along a walk by at most
the weighted length. -/
theorem sub_le_weightedLength {F : V → ℝ} (hF : ∀ u v, G.Adj u v → F v - F u ≤ c u v)
    {u v : V} (p : G.Walk u v) : F v - F u ≤ p.weightedLength c := by
  induction p with
  | nil => simp
  | @cons a b w h p ih =>
    rw [weightedLength_cons]
    linarith [hF a b h]

end Walk

variable (G) in
/-- The **weighted distance**: the infimum of the weighted lengths `∑ c u v` of the walks from `u`
to `v`; `0` if there is none, as for `SimpleGraph.dist`. -/
noncomputable def weightedDist (u v : V) : ℝ :=
  ⨅ p : G.Walk u v, p.weightedLength c

variable {c}

theorem weightedDist_le (hc : ∀ u v, 0 ≤ c u v) {u v : V} (p : G.Walk u v) :
    G.weightedDist c u v ≤ p.weightedLength c :=
  ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact q.weightedLength_nonneg hc⟩ p

theorem weightedDist_nonneg (hc : ∀ u v, 0 ≤ c u v) (u v : V) : 0 ≤ G.weightedDist c u v :=
  Real.iInf_nonneg fun p ↦ p.weightedLength_nonneg hc

@[simp]
theorem weightedDist_self (hc : ∀ u v, 0 ≤ c u v) (u : V) : G.weightedDist c u u = 0 :=
  le_antisymm ((weightedDist_le hc Walk.nil).trans_eq (Walk.weightedLength_nil c u))
    (weightedDist_nonneg hc u u)

theorem weightedDist_le_of_adj (hc : ∀ u v, 0 ≤ c u v) {u v : V} (h : G.Adj u v) :
    G.weightedDist c u v ≤ c u v :=
  (weightedDist_le hc (Walk.cons h Walk.nil)).trans_eq (by simp)

/-- With unit costs the weighted distance is the graph distance. -/
theorem weightedDist_one (u v : V) : G.weightedDist (fun _ _ ↦ 1) u v = G.dist u v := by
  by_cases h : G.Reachable u v
  · have : Nonempty (G.Walk u v) := h
    refine le_antisymm ?_ (le_ciInf fun p ↦ ?_)
    · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
      refine (weightedDist_le (fun _ _ ↦ zero_le_one) p).trans_eq ?_
      rw [← hp]
      simp [Walk.weightedLength, Walk.length_darts]
    · have : p.weightedLength (fun _ _ ↦ (1 : ℝ)) = p.length := by
        simp [Walk.weightedLength, Walk.length_darts]
      rw [this]
      exact_mod_cast dist_le p
  · have : IsEmpty (G.Walk u v) := ⟨fun p ↦ h ⟨p⟩⟩
    rw [weightedDist, Real.iInf_of_isEmpty, dist_eq_zero_of_not_reachable h, Nat.cast_zero]

/-- **Costs at least `m` bound the weighted distance below by `m` times the graph distance**:
if `0 ≤ m ≤ c u v` on every edge, `m * G.dist u v ≤ G.weightedDist c u v` (both sides vanish
between unreachable vertices). -/
theorem mul_dist_le_weightedDist {m : ℝ} (hm : 0 ≤ m) (hc : ∀ u v, G.Adj u v → m ≤ c u v)
    (u v : V) : m * G.dist u v ≤ G.weightedDist c u v := by
  by_cases h : G.Reachable u v
  · have : Nonempty (G.Walk u v) := h
    refine le_ciInf fun p ↦ ?_
    calc m * G.dist u v ≤ m * p.length :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast dist_le p) hm
      _ ≤ p.weightedLength c := p.mul_length_le_weightedLength fun d _ ↦ hc _ _ d.adj
  · have : IsEmpty (G.Walk u v) := ⟨fun p ↦ h ⟨p⟩⟩
    rw [weightedDist, Real.iInf_of_isEmpty, dist_eq_zero_of_not_reachable h, Nat.cast_zero,
      mul_zero]

theorem Reachable.exists_walk_weightedLength_lt {u v : V} (h : G.Reachable u v) {T : ℝ}
    (hT : G.weightedDist c u v < T) : ∃ p : G.Walk u v, p.weightedLength c < T :=
  have : Nonempty (G.Walk u v) := h
  exists_lt_of_ciInf_lt hT

/-- **The lower-bound principle**: a function with `F v - F u ≤ c u v` along the edges has
`F v - F u ≤ G.weightedDist c u v` between reachable vertices. -/
theorem Reachable.sub_le_weightedDist {F : V → ℝ} (hF : ∀ u v, G.Adj u v → F v - F u ≤ c u v)
    {u v : V} (h : G.Reachable u v) : F v - F u ≤ G.weightedDist c u v :=
  have : Nonempty (G.Walk u v) := h
  le_ciInf fun p ↦ p.sub_le_weightedLength hF

theorem weightedDist_comm (hc0 : ∀ u v, 0 ≤ c u v) (hc : ∀ u v, c u v = c v u) (u v : V) :
    G.weightedDist c u v = G.weightedDist c v u := by
  have key : ∀ u v : V, G.weightedDist c u v ≤ G.weightedDist c v u := fun u v ↦ by
    by_cases h : G.Reachable v u
    · have : Nonempty (G.Walk v u) := h
      exact le_ciInf fun p ↦ (weightedDist_le hc0 p.reverse).trans_eq
        (p.weightedLength_reverse c hc)
    · have : IsEmpty (G.Walk u v) := ⟨fun p ↦ h ⟨p.reverse⟩⟩
      rw [weightedDist, Real.iInf_of_isEmpty]
      exact weightedDist_nonneg hc0 v u
  exact le_antisymm (key u v) (key v u)

theorem weightedDist_triangle (hc : ∀ u v, 0 ≤ c u v) {u v w : V} (huv : G.Reachable u v)
    (hvw : G.Reachable v w) :
    G.weightedDist c u w ≤ G.weightedDist c u v + G.weightedDist c v w := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨p, hp⟩ := huv.exists_walk_weightedLength_lt (c := c)
    (show G.weightedDist c u v < G.weightedDist c u v + ε / 2 by linarith)
  obtain ⟨q, hq⟩ := hvw.exists_walk_weightedLength_lt (c := c)
    (show G.weightedDist c v w < G.weightedDist c v w + ε / 2 by linarith)
  calc G.weightedDist c u w ≤ (p.append q).weightedLength c := weightedDist_le hc _
    _ = p.weightedLength c + q.weightedLength c := Walk.weightedLength_append c p q
    _ < _ := by linarith

theorem Connected.weightedDist_triangle (hG : G.Connected) (hc : ∀ u v, 0 ≤ c u v) (u v w : V) :
    G.weightedDist c u w ≤ G.weightedDist c u v + G.weightedDist c v w :=
  SimpleGraph.weightedDist_triangle hc (hG u v) (hG v w)

/-- Every vertex `w` of a walk from `u` is at weighted distance from `u` at most the weighted
length of the walk. -/
theorem weightedDist_le_weightedLength_of_mem_support (hc : ∀ u v, 0 ≤ c u v) {u v w : V}
    (p : G.Walk u v) (hw : w ∈ p.support) : G.weightedDist c u w ≤ p.weightedLength c := by
  classical
  calc G.weightedDist c u w ≤ (p.takeUntil w hw).weightedLength c := weightedDist_le hc _
    _ ≤ (p.takeUntil w hw).weightedLength c + (p.dropUntil w hw).weightedLength c :=
        le_add_of_nonneg_right ((p.dropUntil w hw).weightedLength_nonneg hc)
    _ = p.weightedLength c := by
        rw [← Walk.weightedLength_append, Walk.take_spec]

end SimpleGraph
