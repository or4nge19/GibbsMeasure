/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# The cube touch graph

The closed unit cubes `n + [0, 1]^ι` and `m + [0, 1]^ι` of `ℤ^ι` meet iff `|nᵢ - mᵢ| ≤ 1` for every
`i`. The **cube touch graph** `SimpleGraph.cubeTouchGraph ι R` of `ι → R` joins two indices that
differ by a nonzero vector with entries in `{-1, 0, 1}`: the additive Cayley graph of the steps
`fun i ↦ v i - 1`, `v : ι → Fin 3`. The set of cubes met by a connected set is connected in this
graph, not in the wall graph `SimpleGraph.cubeWallGraph` (two cubes meeting at a corner share no
wall).

* `cubeTouchGraph_adj_of_abs_sub_le`: on `ℤ^ι`, `n ≠ m` with `|mᵢ - nᵢ| ≤ 1` are adjacent;
* `intCast_eq_or_cubeTouchGraph_adj`: reducing the coordinates to any `R` (the torus `ZMod N`)
  maps adjacent indices to equal or adjacent ones;
* `degree_cubeTouchGraph_le`: the degree is at most `2 · 3^#ι`.

## Searches

The carrier has the wall graph `cubeWallGraph` (unit steps), the torus sup distance
`ZMod.torusSupDist` with `card_filter_torusSupDist_le_one_le` (Data/ZMod/TorusSupDist, no graph)
and the model-layer neighbourhoods `cubeNbhd` (RegularClass); no graph of touching cubes (searched
`King`, `touch`, `Touch`, `{-1, 0, 1}` in `GibbsMeasure/`). Mathlib `d13f23b7` has no such graph.
-/

@[expose] public section

namespace SimpleGraph

/-- **The cube touch graph** of `ι → R`: two indices are adjacent iff they differ by a nonzero
vector with entries in `{-1, 0, 1}`, i.e. for `R = ℤ` the closed unit cubes they index meet. -/
abbrev cubeTouchGraph (ι R : Type*) [AddGroupWithOne R] : SimpleGraph (ι → R) :=
  addCayley (Set.range fun v : ι → Fin 3 ↦ fun i ↦ ((v i : ℕ) : R) - 1)

/-- On `ℤ^ι`, distinct indices with `|mᵢ - nᵢ| ≤ 1` for every `i` are adjacent. -/
theorem cubeTouchGraph_adj_of_abs_sub_le {ι : Type*} {n m : ι → ℤ} (hne : n ≠ m)
    (h : ∀ i, |m i - n i| ≤ 1) : (cubeTouchGraph ι ℤ).Adj n m := by
  rw [addCayley_adj']
  refine ⟨hne, _, ⟨fun i ↦ ⟨(m i - n i + 1).toNat, by have := abs_le.1 (h i); omega⟩, rfl⟩,
    Or.inl ?_⟩
  funext i
  have := abs_le.1 (h i)
  simp only [Pi.add_apply]
  rw [Int.toNat_of_nonneg (by omega)]
  omega

/-- **Reduction preserves touching**: casting the coordinates to `R` maps adjacent indices of
`ℤ^ι` to equal or adjacent indices of `ι → R`. -/
theorem intCast_eq_or_cubeTouchGraph_adj {ι R : Type*} [AddGroupWithOne R] {n m : ι → ℤ}
    (h : (cubeTouchGraph ι ℤ).Adj n m) :
    (fun i ↦ (n i : R)) = (fun i ↦ (m i : R)) ∨
      (cubeTouchGraph ι R).Adj (fun i ↦ (n i : R)) (fun i ↦ (m i : R)) := by
  rw [addCayley_adj'] at h
  obtain ⟨-, _, ⟨v, rfl⟩, h⟩ := h
  by_cases heq : (fun i ↦ (n i : R)) = (fun i ↦ (m i : R))
  · exact Or.inl heq
  refine Or.inr ((addCayley_adj' _ _ _).2 ⟨heq, _, ⟨v, rfl⟩, ?_⟩)
  rcases h with h | h
  · refine Or.inl (funext fun i ↦ ?_)
    rw [← h]
    simp only [Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  · refine Or.inr (funext fun i ↦ ?_)
    rw [h]
    simp only [Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]

/-- **The degree of the cube touch graph** is at most `2 · 3^#ι`. -/
theorem degree_cubeTouchGraph_le {ι R : Type*} [Fintype ι] [AddGroupWithOne R] (x : ι → R)
    [Fintype ((cubeTouchGraph ι R).neighborSet x)] :
    (cubeTouchGraph ι R).degree x ≤ 2 * 3 ^ Fintype.card ι := by
  classical
  exact (degree_addCayley_le _ x).trans (Nat.mul_le_mul_left 2 ((Fintype.card_range_le _).trans
    (by rw [Fintype.card_fun, Fintype.card_fin])))

end SimpleGraph
