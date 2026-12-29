/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Isometry
public import Mathlib.Tactic.LinearCombination

/-!
# Lattice isometries preserve the pairing of cochains on infinite lattices

The oriented pullback along a lattice isometry `φ` preserves the pairing
`∑' c, u c * v c` of cochains on any (possibly infinite) lattice
(`LatticeIsometry.tsum_pullback_mul_pullback`): the orientation signs square to one and the cell
map is a bijection. This is the unsummable-safe `tsum` form of
`LatticeIsometry.sum_pullback_mul_pullback`, and the polarized form of
`LatticeReflection.tsum_pullback_sq`.
-/

@[expose] public section

namespace CubicalCochain.LatticeIsometry

variable {X Y ι ι' : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [LinearOrder ι']
  {e : ι → X} {e' : ι' → Y} (φ : LatticeIsometry e e') {k : ℕ} {R : Type*} [CommRing R]
  [TopologicalSpace R]

/-- **Lattice isometries preserve the pairing** `∑' c, u c * v c` on any lattice. -/
theorem tsum_pullback_mul_pullback (u v : CubicalCell Y ι' k → R) :
    ∑' c, pullback φ.toFun φ.dirs φ.sign e' k u c * pullback φ.toFun φ.dirs φ.sign e' k v c =
      ∑' c, u c * v c := by
  have h : ∀ c : CubicalCell X ι k, pullback φ.toFun φ.dirs φ.sign e' k u c *
      pullback φ.toFun φ.dirs φ.sign e' k v c = u (φ.cellMap c) * v (φ.cellMap c) := by
    intro c
    rw [φ.pullback_eq, φ.pullback_eq]
    linear_combination
      (u (φ.cellMap c) * v (φ.cellMap c)) * φ.orientation_mul_self (R := R) (c.dirs : Finset ι)
  simp_rw [h]
  exact (φ.cellEquiv k).tsum_eq (fun d ↦ u d * v d)

end CubicalCochain.LatticeIsometry
