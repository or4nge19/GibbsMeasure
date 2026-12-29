/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.RealForm

/-!
# A complex basis from a real basis of the self-adjoint part

For a complex star module `A`, a real basis `b` of `selfAdjoint A` is a complex basis of `A`
(`Module.Basis.ofSelfAdjoint`): the case `V = ⊤` of `Submodule.realFormBasis`, through the
identity of `selfAdjoint A` with the real form of `⊤` (`selfAdjoint.realFormTopEquiv`, the element
form of `Submodule.realForm_top`). Its coordinates are `x ↦ b.repr (ℜ x) + i b.repr (ℑ x)`
(`Module.Basis.ofSelfAdjoint_repr_apply`): at a self-adjoint point they are those of `b`
(`Module.Basis.ofSelfAdjoint_repr_coe`), at `star x` they are the conjugates
(`Module.Basis.ofSelfAdjoint_repr_star`). Its vectors are those of `b`
(`Module.Basis.ofSelfAdjoint_apply`, `Module.Basis.coe_ofSelfAdjoint`).

Searched (pin `d13f23b7`): Mathlib has `IsBaseChange.basis` for every index type but no
`IsBaseChange ℂ` statement for the inclusion of `selfAdjoint A`, and no complex basis of `A` from a
real basis of `selfAdjoint A`.
-/

@[expose] public section

open Complex ComplexStarModule

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

namespace Submodule

/-- **The real form of the whole space is the self-adjoint part.** -/
theorem realForm_top : (⊤ : Submodule ℂ A).realForm = selfAdjoint.submodule ℝ A :=
  Submodule.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩

end Submodule

namespace selfAdjoint

/-- **The self-adjoint part is the real form of the whole space**: the identity of the elements,
as a real linear equivalence `selfAdjoint A ≃ₗ[ℝ] (⊤ : Submodule ℂ A).realForm`; the element form
of `(⊤ : Submodule ℂ A).realForm = selfAdjoint.submodule ℝ A`. A transport for
`Module.Basis.ofSelfAdjoint`; no choice. -/
def realFormTopEquiv : selfAdjoint A ≃ₗ[ℝ] (⊤ : Submodule ℂ A).realForm where
  toFun x := ⟨x, trivial, x.2⟩
  invFun x := ⟨x, x.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end selfAdjoint

namespace Module.Basis

variable {κ : Type*} [Fintype κ]

/-- **A real basis of the self-adjoint part of a complex star module is a complex basis**, for a
finite index type: `Submodule.realFormBasis` at `V = ⊤`, read on `A`. Its vectors are those of
`b` (`ofSelfAdjoint_apply`); its coordinates are `x ↦ b.repr (ℜ x) + i b.repr (ℑ x)`
(`ofSelfAdjoint_repr_apply`). Finiteness of the index is inherited from
`Submodule.realFormEquivFun`; the statement does not need it. Searched (pin `d13f23b7`): Mathlib
has `IsBaseChange.basis` for every index type but no `IsBaseChange ℂ` statement for the inclusion
of `selfAdjoint A`. -/
noncomputable def ofSelfAdjoint (b : Module.Basis κ ℝ (selfAdjoint A)) : Module.Basis κ ℂ A :=
  (Submodule.realFormBasis (V := ⊤) (fun _ _ ↦ trivial)
    (b.map selfAdjoint.realFormTopEquiv)).map Submodule.topEquiv

/-- **The coordinates of the complex basis**: `x ↦ b.repr (ℜ x) + i b.repr (ℑ x)`. -/
theorem ofSelfAdjoint_repr_apply (b : Module.Basis κ ℝ (selfAdjoint A)) (x : A) (a : κ) :
    b.ofSelfAdjoint.repr x a = (b.repr (ℜ x) a : ℂ) + I * (b.repr (ℑ x) a : ℂ) :=
  rfl

/-- **The vectors of the complex basis are those of `b`.** -/
@[simp]
theorem ofSelfAdjoint_apply (b : Module.Basis κ ℝ (selfAdjoint A)) (a : κ) :
    b.ofSelfAdjoint a = (b a : A) := by
  rw [ofSelfAdjoint, Module.Basis.map_apply, Submodule.topEquiv_apply]
  exact Submodule.coe_realFormBasis_apply _ _ a

/-- **The vectors of the complex basis, as a function**: `⇑b.ofSelfAdjoint = (↑) ∘ b`. -/
theorem coe_ofSelfAdjoint (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ⇑b.ofSelfAdjoint = ((↑) : selfAdjoint A → A) ∘ ⇑b :=
  funext (ofSelfAdjoint_apply b)

/-- **At a self-adjoint point the coordinates are those of `b`**, cast to `ℂ`. -/
theorem ofSelfAdjoint_repr_coe (b : Module.Basis κ ℝ (selfAdjoint A)) (x : selfAdjoint A)
    (a : κ) : b.ofSelfAdjoint.repr (x : A) a = (b.repr x a : ℂ) := by
  rw [ofSelfAdjoint_repr_apply, selfAdjoint.realPart_coe, selfAdjoint.imaginaryPart_coe, map_zero,
    Finsupp.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]

/-- **The coordinates of `star x` are the conjugates of those of `x`.** -/
theorem ofSelfAdjoint_repr_star (b : Module.Basis κ ℝ (selfAdjoint A)) (x : A) (a : κ) :
    b.ofSelfAdjoint.repr (star x) a = starRingEnd ℂ (b.ofSelfAdjoint.repr x a) := by
  have hre : ℜ (star x) = ℜ x :=
    Subtype.ext (by simp only [realPart_apply_coe, star_star, add_comm])
  have him : ℑ (star x) = -ℑ x := Subtype.ext (show (ℑ (star x) : A) = -(ℑ x : A) by
    simp only [imaginaryPart_apply_coe, star_star, ← smul_neg, neg_sub])
  rw [ofSelfAdjoint_repr_apply, ofSelfAdjoint_repr_apply, hre, him, map_neg, Finsupp.neg_apply,
    Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

end Module.Basis
