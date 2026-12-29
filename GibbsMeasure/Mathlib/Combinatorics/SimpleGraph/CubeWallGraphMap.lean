/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph
public import Mathlib.Data.ZMod.Defs

/-!
# Cayley graphs and the cube wall graph under maps

A multiplicative map `f : M → N` sends two vertices of the Cayley graph `mulCayley s` that are
adjacent to equal vertices or to vertices adjacent in `mulCayley (f '' s)`: a generator step
`u * g = v` goes to the step `f u * f g = f v` (`mulCayley_adj_map`; additively
`addCayley_adj_map`). For the cube wall graph and an additive map of the coordinates that fixes
the unit vectors, e.g. a coordinatewise reduction `(ℤ/n)^ι → (ℤ/m)^ι`, two cubes that share a wall
go to equal cubes or to cubes that share a wall (`cubeWallGraph_adj_map`). Both alternatives
occur: a map that is not injective can identify two adjacent cubes
(`cubeWallGraph_adj_map_witness`, `(ℤ/2)¹ → (ℤ/1)¹`).
-/

@[expose] public section

namespace SimpleGraph

/-- **A multiplicative map sends adjacent vertices of a Cayley graph to equal or adjacent
vertices** of the Cayley graph of the image of the generators. -/
@[to_additive /-- **An additive map sends adjacent vertices of a Cayley graph to equal or
adjacent vertices** of the Cayley graph of the image of the generators. -/]
theorem mulCayley_adj_map {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N]
    (f : F) {s : Set M} {u v : M} (h : (mulCayley s).Adj u v) :
    f u = f v ∨ (mulCayley (f '' s)).Adj (f u) (f v) := by
  rw [mulCayley_adj'] at h ⊢
  obtain ⟨-, g, hg, h⟩ := h
  by_cases hf : f u = f v
  · exact Or.inl hf
  · refine Or.inr ⟨hf, f g, Set.mem_image_of_mem f hg, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl (map_mul f u g).symm
    · exact Or.inr (map_mul f v g)

/-- **Two cubes that share a wall go to equal cubes or to cubes that share a wall** under an
additive map of the coordinates that fixes the unit vectors. -/
theorem cubeWallGraph_adj_map {ι R S F : Type*} [DecidableEq ι] [AddMonoidWithOne R]
    [AddMonoidWithOne S] [FunLike F (ι → R) (ι → S)] [AddHomClass F (ι → R) (ι → S)] (f : F)
    (hf : ∀ i, f (Pi.single i 1) = Pi.single i 1) {x y : ι → R}
    (h : (cubeWallGraph ι R).Adj x y) : f x = f y ∨ (cubeWallGraph ι S).Adj (f x) (f y) := by
  have hs : f '' Set.range (fun i : ι ↦ Pi.single i (1 : R)) =
      Set.range fun i : ι ↦ Pi.single i (1 : S) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hf)
  simpa only [cubeWallGraph, hs] using addCayley_adj_map f h

/-- **Witness: two adjacent cubes can go to one cube.** On `(ℤ/2)¹` the cubes `0` and `e₀` share a
wall, and an additive map to `(ℤ/1)¹` (which fixes the unit vectors, the target having one point)
identifies them: the first alternative of `cubeWallGraph_adj_map` occurs. -/
theorem cubeWallGraph_adj_map_witness :
    (cubeWallGraph (Fin 1) (ZMod 2)).Adj 0 (Pi.single 0 1) ∧
      ∃ f : (Fin 1 → ZMod 2) →+ (Fin 1 → ZMod 1),
        (∀ i, f (Pi.single i 1) = Pi.single i 1) ∧ f 0 = f (Pi.single 0 1) :=
  ⟨cubeWallGraph_adj_iff.2 ⟨by decide, 0, Or.inl (zero_add _)⟩, 0, by decide, by decide⟩

end SimpleGraph
