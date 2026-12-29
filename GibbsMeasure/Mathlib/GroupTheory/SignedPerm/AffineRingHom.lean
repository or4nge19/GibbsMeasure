/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Affine

/-!
# Affine signed permutations and ring homomorphisms of the coordinates

The affine signed permutations act on `ι → R` for every ring `R` (`AffineSignedPerm.smul_apply`).
A ring homomorphism `φ : R →+* S` applied coordinatewise intertwines the actions on `ι → R` and on
`ι → S` (`AffineSignedPerm.comp_smul`), as an additive map does for the signed permutations
(`SignedPerm.comp_smul`). For the reduction `ℤ/n → ℤ/m`, `m ∣ n`, this says that the symmetries
of the cubic lattice commute with the covering map of the tori `(ℤ/n)^ι → (ℤ/m)^ι`.
-/

@[expose] public section

namespace AffineSignedPerm

variable {ι R S : Type*} [Ring R] [Ring S]

/-- **Ring homomorphisms of the coordinates commute with the affine signed permutations**:
`φ ∘ (g • x) = g • (φ ∘ x)`. -/
theorem comp_smul (φ : R →+* S) (g : AffineSignedPerm ι) (x : ι → R) :
    (fun i ↦ φ ((g • x) i)) = g • fun i ↦ φ (x i) := by
  ext i
  simp only [AffineSignedPerm.smul_apply, SignedPerm.smul_apply, Units.smul_def, map_add,
    map_intCast, map_zsmul]

end AffineSignedPerm
