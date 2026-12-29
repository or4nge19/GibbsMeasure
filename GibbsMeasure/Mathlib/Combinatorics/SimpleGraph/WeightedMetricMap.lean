/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.WeightedMetric

/-!
# Graph distances under maps that contract edges

A map sending each edge to an edge or a point contracts weighted path distance when its
edge costs decrease. The reachability hypothesis excludes the disconnected default value.
-/

@[expose] public section

namespace SimpleGraph

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {c : V → V → ℝ}
  {c' : V' → V' → ℝ}

theorem Walk.weightedLength_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).weightedLength c = p.weightedLength c := by
  subst hu hv
  rfl

/-- **Projecting a walk**: for a map sending every edge to an edge or to a point, with the cost
of the image edge at most the cost of the edge, every walk has an image walk of at most its
weighted length. -/
theorem Walk.exists_weightedLength_le_of_map (hc : ∀ u v, 0 ≤ c u v) (f : V' → V)
    (hf : ∀ u v, G'.Adj u v → f u = f v ∨ G.Adj (f u) (f v))
    (hcf : ∀ u v, G'.Adj u v → c (f u) (f v) ≤ c' u v) {u v : V'} (p : G'.Walk u v) :
    ∃ q : G.Walk (f u) (f v), q.weightedLength c ≤ p.weightedLength c' := by
  induction p with
  | nil => exact ⟨Walk.nil, by simp⟩
  | @cons u w v hadj p ih =>
    obtain ⟨q, hq⟩ := ih
    have h0 : 0 ≤ c' u w := (hc _ _).trans (hcf _ _ hadj)
    rcases hf _ _ hadj with he | he
    · refine ⟨q.copy he.symm rfl, ?_⟩
      rw [Walk.weightedLength_copy, Walk.weightedLength_cons]
      linarith only [hq, h0]
    · refine ⟨Walk.cons he q, ?_⟩
      rw [Walk.weightedLength_cons, Walk.weightedLength_cons]
      linarith only [hq, hcf _ _ hadj]

/-- **The weighted distance does not increase under a projection** sending every edge to an edge
or to a point, with image costs at most the costs. -/
theorem weightedDist_map_le (hc : ∀ u v, 0 ≤ c u v) (f : V' → V)
    (hf : ∀ u v, G'.Adj u v → f u = f v ∨ G.Adj (f u) (f v))
    (hcf : ∀ u v, G'.Adj u v → c (f u) (f v) ≤ c' u v) {u v : V'} (huv : G'.Reachable u v) :
    G.weightedDist c (f u) (f v) ≤ G'.weightedDist c' u v := by
  obtain ⟨p⟩ := huv
  have : Nonempty (G'.Walk u v) := ⟨p⟩
  refine le_ciInf fun p ↦ ?_
  obtain ⟨q, hq⟩ := Walk.exists_weightedLength_le_of_map hc f hf hcf p
  exact (weightedDist_le hc q).trans hq

/-- **The graph distance does not increase under a projection** sending every edge to an edge or
to a point. -/
theorem dist_map_le (f : V' → V) (hf : ∀ u v, G'.Adj u v → f u = f v ∨ G.Adj (f u) (f v))
    {u v : V'} (huv : G'.Reachable u v) : G.dist (f u) (f v) ≤ G'.dist u v := by
  have h := weightedDist_map_le (G := G) (G' := G') (c := fun _ _ ↦ 1) (c' := fun _ _ ↦ 1)
    (fun _ _ ↦ zero_le_one) f hf (fun _ _ _ ↦ le_rfl) huv
  rw [weightedDist_one, weightedDist_one] at h
  exact_mod_cast h

end SimpleGraph
