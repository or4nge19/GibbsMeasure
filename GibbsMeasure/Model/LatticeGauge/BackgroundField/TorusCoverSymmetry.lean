/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusCover
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.AffineRingHom

/-!
# The reduction of the torus and the lattice symmetries

The reduction `torusReduce ι h : (ℤ/n)^ι → (ℤ/m)^ι`, `m ∣ n`, is the coordinatewise ring
homomorphism `ℤ/n → ℤ/m`, so it commutes with every affine signed permutation
(`torusReduce_smul`, from `AffineSignedPerm.comp_smul`): in particular with every block symmetry
`blockSymm s r a`, which acts on both tori by the same formula. The case of the deck translations
`blockSymm 1 1 (K v)`, which fix the reduction, is `torusReduce_blockSymm_one_one_smul`.
-/

@[expose] public section

namespace LatticeGauge.Abelian

variable {ι : Type*} {m n : ℕ}

/-- **The reduction of the torus commutes with the affine signed permutations**: for `m ∣ n`,
every affine signed permutation `g` and every site `x` of `(ℤ/n)^ι`,
`torusReduce (g • x) = g • torusReduce x`. -/
theorem torusReduce_smul (h : m ∣ n) (g : AffineSignedPerm ι) (x : ι → ZMod n) :
    torusReduce ι h (g • x) = g • torusReduce ι h x :=
  AffineSignedPerm.comp_smul (ZMod.castHom h (ZMod m)) g x

end LatticeGauge.Abelian
