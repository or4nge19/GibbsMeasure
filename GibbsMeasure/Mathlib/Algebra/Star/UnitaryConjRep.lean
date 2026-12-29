/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.RepresentationTheory.Basic

/-!
# The conjugation representation of the unitary group

The unitary group of a star algebra `A` over `S` acts on `A` by conjugation, `x ↦ u x u⋆`.
`Unitary.conjRep S A : Representation S (unitary A) A` is this action as a Mathlib
representation: the pullback of `Representation.ofDistribMulAction S (ConjAct Aˣ) A` along
`ConjAct.toConjAct ∘ Unitary.toUnits`. Its values are the linear maps underlying
`Unitary.conjStarAlgAut S A` (`Unitary.conjRep_eq_conjStarAlgAut`).

A submodule `𝔤` with `𝔤 ≤ 𝔤.comap (conjRep S A u)` is stable under the conjugation by `u`
(`Unitary.le_comap_conjRep_iff`). For all `u` in the image of `ρ : G →* unitary A` this is the
argument of `Representation.subrepresentation ((conjRep S A).comp ρ) 𝔤`.

Host: none. Searched at Mathlib `d13f23b7` and the carrier `b277aece8` by type and mechanism
(`Representation _ (unitary _)`, `unitary _ →* (_ →ₗ _)`, uses of `ofDistribMulAction` and of
`ConjAct`). Nearest objects: `Unitary.conjStarAlgAut` (values in `A ≃⋆ₐ[S] A`) and
`Subgroup.expAdjoint` (a closed subgroup of the units acting on its Lie algebra).
-/

@[expose] public section

namespace Unitary

variable (S A : Type*) [CommSemiring S] [Semiring A] [StarMul A] [Algebra S A]

/-- **The conjugation representation of the unitary group**, `u ↦ (x ↦ u x u⋆)`: Mathlib's
representation of `ConjAct Aˣ` on `A`, pulled back along `Unitary.toUnits`. -/
def conjRep : Representation S (unitary A) A :=
  (Representation.ofDistribMulAction S (ConjAct Aˣ) A).comp
    ((ConjAct.toConjAct : Aˣ ≃* ConjAct Aˣ).toMonoidHom.comp toUnits)


variable {S A}

@[simp]
theorem conjRep_apply (u : unitary A) (x : A) : conjRep S A u x = u * x * (star u : A) :=
  rfl

/-- The values of `conjRep` are the linear maps underlying `Unitary.conjStarAlgAut`. -/
theorem conjRep_eq_conjStarAlgAut (u : unitary A) :
    conjRep S A u = (conjStarAlgAut S A u).toAlgEquiv.toLinearMap :=
  LinearMap.ext fun _ ↦ rfl

/-- A submodule is stable under `conjRep S A u` iff it is closed under `x ↦ u x u⋆`. -/
theorem le_comap_conjRep_iff {𝔤 : Submodule S A} {u : unitary A} :
    𝔤 ≤ 𝔤.comap (conjRep S A u) ↔ ∀ x ∈ 𝔤, (u : A) * x * (star u : A) ∈ 𝔤 :=
  Iff.rfl
end Unitary

/-! ### Axiom guards -/

/-- info:
'Unitary.conjRep'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.conjRep
/-- info:
'Unitary.conjRep_apply'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.conjRep_apply
/-- info:
'Unitary.conjRep_eq_conjStarAlgAut'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.conjRep_eq_conjStarAlgAut
/-- info:
'Unitary.le_comap_conjRep_iff'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.le_comap_conjRep_iff
