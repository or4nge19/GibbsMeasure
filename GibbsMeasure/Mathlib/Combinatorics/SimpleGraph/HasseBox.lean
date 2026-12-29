/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.HasseDetour
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph

/-!
# Boxes of `ℤ^ι` are connected

* `SimpleGraph.connected_induce_hasse_pi_int_Icc`: for `a ≤ b` the nearest-neighbour graph
  `hasse (ι → ℤ)` induced on the box `[a, b]` is connected, in every finite dimension (every site
  `x` is joined to the corner `a` by a monotone walk inside `[a, x]`,
  `exists_walk_hasse_pi_int_of_le`; the case without holes of
  `connected_induce_hasse_pi_int_sdiff_iUnion_Icc`, which needs `|ι| ≥ 2`).
* `SimpleGraph.cubeWallGraph_adj_of_hasse_adj`: the nearest-neighbour graph of `ℤ^ι` is the cube
  wall graph (`hasse_pi_int_adj`, `cubeWallGraph_adj_iff`).
-/

@[expose] public section

namespace SimpleGraph

variable {ι : Type*}

/-- **A box of `ℤ^ι` is connected**: for `a ≤ b` the nearest-neighbour graph induced on `[a, b]`
is connected (each site `x` is joined to the corner `a` inside `[a, x] ⊆ [a, b]` by the monotone
walk of `exists_walk_hasse_pi_int_of_le`). -/
theorem connected_induce_hasse_pi_int_Icc [Finite ι] {a b : ι → ℤ} (hab : a ≤ b) :
    ((hasse (ι → ℤ)).induce (Set.Icc a b)).Connected := by
  have := Fintype.ofFinite ι
  have hr : ∀ x : Set.Icc a b,
      ((hasse (ι → ℤ)).induce (Set.Icc a b)).Reachable ⟨a, le_rfl, hab⟩ x := by
    rintro ⟨x, hax, hxb⟩
    obtain ⟨p, -, hp⟩ := exists_walk_hasse_pi_int_of_le hax
    exact ⟨p.induce (Set.Icc a b) fun w hw ↦ ⟨(hp w hw).1, (hp w hw).2.trans hxb⟩⟩
  exact (connected_iff _).2 ⟨fun x y ↦ (hr x).symm.trans (hr y), ⟨⟨a, le_rfl, hab⟩⟩⟩

/-- **Nearest neighbours of `ℤ^ι` share a wall**: an edge of `hasse (ι → ℤ)` is an edge of the
cube wall graph. -/
theorem cubeWallGraph_adj_of_hasse_adj [DecidableEq ι] {x y : ι → ℤ}
    (h : (hasse (ι → ℤ)).Adj x y) : (cubeWallGraph ι ℤ).Adj x y := by
  obtain ⟨μ, hμ⟩ := (hasse_pi_int_adj x y).1 h
  exact cubeWallGraph_adj_iff.2 ⟨h.ne, μ, hμ.imp id Eq.symm⟩

end SimpleGraph
