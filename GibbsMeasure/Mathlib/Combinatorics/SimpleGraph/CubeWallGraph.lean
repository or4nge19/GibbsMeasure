/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# The cube wall graph

The unit cubes of `ℤ^ι` are indexed by their corners `n : ι → ℤ`, and those of the discrete torus
by `ι → ZMod N`; two cubes share a wall iff their indices differ by a unit vector `± eᵢ`. The
**cube wall graph** `SimpleGraph.cubeWallGraph ι R` of `ι → R` is this adjacency: the additive
Cayley graph `SimpleGraph.addCayley` of the unit vectors `Pi.single i 1`. It is an `abbrev`, so
every statement about `addCayley (Set.range fun i ↦ Pi.single i 1)` applies to it.

* `cubeWallGraph_adj_iff`: `x ~ y` iff `x ≠ y` and `y = x + eᵢ` or `x = y + eᵢ` for some `i`.
-/

@[expose] public section

namespace SimpleGraph

/-- **The cube wall graph** of `ι → R`: two indices are adjacent iff they differ by a unit
vector, i.e. the cubes they index share a wall. -/
abbrev cubeWallGraph (ι R : Type*) [DecidableEq ι] [AddMonoidWithOne R] :
    SimpleGraph (ι → R) :=
  addCayley (Set.range fun i : ι ↦ Pi.single i (1 : R))

theorem cubeWallGraph_adj_iff {ι R : Type*} [DecidableEq ι] [AddGroupWithOne R] {x y : ι → R} :
    (cubeWallGraph ι R).Adj x y ↔
      x ≠ y ∧ ∃ i, x + Pi.single i 1 = y ∨ x = y + Pi.single i 1 := by
  rw [cubeWallGraph, addCayley_adj]
  simp only [Set.mem_range, eq_neg_add_iff_add_eq, ← exists_or]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ or_congr_right eq_comm

end SimpleGraph
