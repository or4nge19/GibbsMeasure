/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection
import Mathlib.Tactic.Abel

/-!
# A lattice reflection followed by a translation that it reverses

For a lattice reflection `θ` of `X` and a translation `v` that `θ` reverses,
`θ (x + v) = θ x - v` (a translation along the normal of the mirror), the map `x ↦ θ x + v` is
again a lattice reflection, with the same directions and signs (`LatticeReflection.translate`):
the reflection in the mirror moved by half of `v`. Along a chain of a cylinder in the normal
direction it carries the sites of the slab above a mirror, read from the base point of that slab,
onto the sites of the slab below it, read from its own base point.
-/

@[expose] public section

namespace CubicalCochain.LatticeReflection

variable {X ι : Type*} [AddCommGroup X] {e : ι → X} (θ : LatticeReflection e)

/-- **A lattice reflection followed by a translation that it reverses**: `x ↦ θ x + v` for
`θ (x + v) = θ x - v`. -/
def translate (v : X) (hv : ∀ x, θ.toFun (x + v) = θ.toFun x - v) : LatticeReflection e where
  toFun x := θ.toFun x + v
  dirs := θ.dirs
  sign := θ.sign
  map_add_step x i := by
    rw [θ.map_add_step]
    abel
  toFun_toFun x := by rw [hv, θ.toFun_toFun, sub_add_cancel]
  dirs_dirs := θ.dirs_dirs
  sign_dirs := θ.sign_dirs

variable (v : X) (hv : ∀ x, θ.toFun (x + v) = θ.toFun x - v)

@[simp]
theorem translate_toFun (x : X) : (θ.translate v hv).toFun x = θ.toFun x + v :=
  rfl

@[simp]
theorem translate_dirs : (θ.translate v hv).dirs = θ.dirs :=
  rfl

@[simp]
theorem translate_sign : (θ.translate v hv).sign = θ.sign :=
  rfl

/-- **The cells under the translated reflection** are the reflected cells translated by `v`. -/
theorem translate_cellMap {k : ℕ} (c : CubicalCell X ι k) :
    (θ.translate v hv).cellMap c = ⟨(θ.cellMap c).site + v, (θ.cellMap c).dirs⟩ := by
  refine CubicalCell.ext ?_ rfl
  simp only [cellMap_site, translate_toFun, translate_sign, translate_dirs]
  abel

end CubicalCochain.LatticeReflection
