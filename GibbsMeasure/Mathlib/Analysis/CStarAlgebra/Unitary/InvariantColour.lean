/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjRepRestrict
public import GibbsMeasure.Mathlib.RepresentationTheory.OrthogonalColour

/-!
# The colour of an invariant subspace

For a real subspace `𝔤` of a C⋆-algebra which is invariant under the conjugations by the unitaries
and a basis `b` of `𝔤` orthonormal for a real trace, `Submodule.invariantColour` is the
representation of the unitary group on `𝔤` by conjugation, in the coordinates of `b`, as a
homomorphism to the unitary operators of `ℂ^κ`.
-/

@[expose] public section

namespace Submodule

variable {A κ : Type*} [CStarAlgebra A] {𝔤 : Submodule ℝ A} [𝔤.IsUnitaryConjInvariant] [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ ℝ 𝔤) {τ : A →L[ℝ] ℝ}

/-- **The colour of an invariant subspace** `𝔤`: `u ↦ (x ↦ u x u⋆)` on `𝔤` in the coordinates of a
basis `b` which is orthonormal for the real trace `τ`. -/
noncomputable abbrev invariantColour (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0) :
    unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
  ((Unitary.conjRep ℝ A).subrepresentation 𝔤 IsUnitaryConjInvariant.le_comap).toEuclideanUnitary b
    fun u ↦ Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb
      (IsUnitaryConjInvariant.le_comap u)

end Submodule
