/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Functions changing by at most one along each edge

An integer function `F` on the vertices of a simple graph which changes by at most one along
each edge is `1`-Lipschitz for the graph distance: `|F u − F v|` is at most the length of every
walk from `u` to `v` (`SimpleGraph.Walk.natAbs_sub_le_length`), hence at most the extended
distance `G.edist u v` (`SimpleGraph.natAbs_sub_le_edist`), with no connectivity assumption
(`G.edist u v = ⊤` between unreachable vertices). This is how a combinatorial distance is
compared with a geometric one, e.g. a coordinate of the base sites of lattice links.

Searched (pin `d13f23b7`): `Mathlib/Combinatorics/SimpleGraph/{Metric,Walk,Path}` — `edist_le`,
`dist_le` bound the distance above by a walk; nothing bounds a Lipschitz function by it.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {F : V → ℤ}

/-- An integer function changing by at most one along each edge changes along a walk by at most
its length. -/
theorem Walk.natAbs_sub_le_length (hF : ∀ u v, G.Adj u v → (F u - F v).natAbs ≤ 1) {u v : V}
    (p : G.Walk u v) : (F u - F v).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.length_cons]
    calc (F a - F c).natAbs = ((F a - F b) + (F b - F c)).natAbs := by rw [sub_add_sub_cancel]
      _ ≤ (F a - F b).natAbs + (F b - F c).natAbs := Int.natAbs_add_le _ _
      _ ≤ 1 + p.length := Nat.add_le_add (hF a b h) ih
      _ = p.length + 1 := Nat.add_comm _ _

/-- **An integer function changing by at most one along each edge is `1`-Lipschitz for the
extended graph distance**: `|F u − F v| ≤ d_G(u, v)`. -/
theorem natAbs_sub_le_edist (hF : ∀ u v, G.Adj u v → (F u - F v).natAbs ≤ 1) (u v : V) :
    ((F u - F v).natAbs : ℕ∞) ≤ G.edist u v := by
  by_cases h : G.Reachable u v
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
    rw [← hp]
    exact_mod_cast p.natAbs_sub_le_length hF
  · rw [edist_eq_top_of_not_reachable h]
    exact le_top

end SimpleGraph
