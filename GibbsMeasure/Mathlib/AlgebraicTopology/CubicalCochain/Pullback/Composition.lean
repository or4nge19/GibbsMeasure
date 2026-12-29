/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic

/-!
# Naturality of cubical coboundaries

Composition with a map preserving lattice steps commutes with the cubical
coboundary, for arbitrary additive coefficients and arbitrary direction sets.
Each cell has finitely many directions, so the ambient direction set need not be finite.
-/

@[expose] public section

namespace CubicalCochain

variable {X Y ι R : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι]
  [AddCommGroup R] {e : ι → X} {e' : ι → Y} {k : ℕ}

/-- Coboundaries commute with composition by a map preserving each lattice step.
No finiteness condition on the lattice or the direction set is needed. -/
theorem coboundary_comp_map_add_step (φ : X → Y)
    (hφ : ∀ x i, φ (x + e i) = φ x + e' i) (u : CubicalCell Y ι k → R) :
    coboundary e k (fun c ↦ u ⟨φ c.site, c.dirs⟩) =
      fun c ↦ coboundary e' k u ⟨φ c.site, c.dirs⟩ := by
  ext c
  simp only [coboundary_apply_zsmul, extend, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hφ]

end CubicalCochain
