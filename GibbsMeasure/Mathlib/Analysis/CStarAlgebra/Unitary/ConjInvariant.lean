/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Star.UnitaryConjRep
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessUnitaryConj
public import Mathlib.Algebra.Star.Module

/-!
# Submodules invariant under the conjugation by every unitary

`Submodule.IsUnitaryConjInvariant 𝔤`: `x ↦ u x u⋆` maps `𝔤` into itself for every unitary `u`, that
is `𝔤 ≤ 𝔤.comap (Unitary.conjRep S A u)` (a Prop class, as `Subgroup.Normal`). Instances: the
self-adjoint part `selfAdjoint.submodule R A` and the traceless self-adjoint matrices
`Matrix.tracelessSelfAdjoint n`. The class discharges the stability hypothesis of the statements
along a homomorphism `ρ : G →* unitary A` (`Submodule.IsUnitaryConjInvariant.le_comap_comp`); it
is not an assumption of those statements.

Host: none. Searched at Mathlib `d13f23b7` and the carrier `b277aece8` by mechanism (classes over
`Submodule` with a unitary or `ConjAct` action, `invtSubmodule` of a representation):
`Representation.invtSubmodule` (a sublattice, no class); the carrier's
`Matrix.IsUnitaryConjInvariant` is a predicate on bilinear forms, a different object.
-/

@[expose] public section

namespace Submodule

variable {S A : Type*} [CommSemiring S] [Semiring A] [StarMul A] [Algebra S A]

/-- A submodule `𝔤` is **invariant under the conjugation by unitaries** if `u x u⋆ ∈ 𝔤` for every
unitary `u` and every `x ∈ 𝔤`. -/
class IsUnitaryConjInvariant (𝔤 : Submodule S A) : Prop where
  le_comap : ∀ u : unitary A, 𝔤 ≤ 𝔤.comap (Unitary.conjRep S A u)


/-- An invariant submodule is stable along every homomorphism `ρ : G →* unitary A`: the argument
of `Representation.subrepresentation ((Unitary.conjRep S A).comp ρ) 𝔤`. -/
theorem IsUnitaryConjInvariant.le_comap_comp (𝔤 : Submodule S A) [𝔤.IsUnitaryConjInvariant]
    {G : Type*} [Monoid G] (ρ : G →* unitary A) (g : G) :
    𝔤 ≤ 𝔤.comap (((Unitary.conjRep S A).comp ρ) g) :=
  IsUnitaryConjInvariant.le_comap (ρ g)

/-- The self-adjoint part is invariant under the conjugation by unitaries. -/
instance isUnitaryConjInvariant_selfAdjoint {R B : Type*} [CommSemiring R] [StarRing R]
    [TrivialStar R] [Ring B] [StarRing B] [Algebra R B] [StarModule R B] :
    (selfAdjoint.submodule R B).IsUnitaryConjInvariant :=
  ⟨fun u ↦ Unitary.le_comap_conjRep_iff.2 fun _ hx ↦ IsSelfAdjoint.conjugate hx (u : B)⟩
end Submodule

namespace Matrix

/-- The traceless self-adjoint matrices are invariant under the conjugation by unitaries. -/
instance isUnitaryConjInvariant_tracelessSelfAdjoint {n : Type*} [Fintype n] [DecidableEq n] :
    (tracelessSelfAdjoint n).IsUnitaryConjInvariant :=
  ⟨fun u ↦ Unitary.le_comap_conjRep_iff.2 fun _ hX ↦
    unitary_mul_mul_star_mem_tracelessSelfAdjoint u hX⟩

end Matrix

/-! ### Axiom guards -/

/-- info:
'Submodule.IsUnitaryConjInvariant'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.IsUnitaryConjInvariant
/-- info:
'Submodule.IsUnitaryConjInvariant.le_comap_comp'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.IsUnitaryConjInvariant.le_comap_comp
/-- info:
'Submodule.isUnitaryConjInvariant_selfAdjoint'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.isUnitaryConjInvariant_selfAdjoint
/-- info:
'Matrix.isUnitaryConjInvariant_tracelessSelfAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isUnitaryConjInvariant_tracelessSelfAdjoint
