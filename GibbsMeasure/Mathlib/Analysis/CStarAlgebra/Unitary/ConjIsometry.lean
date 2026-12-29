/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.DetConj
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# The conjugation by a unitary as a linear isometric equivalence of the self-adjoint part

`selfAdjoint.exists_linearIsometryEquiv_unitaryConjLinear`: for a unitary `u` of a C⋆-algebra,
`a ↦ u a u⋆` (`selfAdjoint.unitaryConjLinear`) is the map of a real linear isometric equivalence
of the self-adjoint part, whose inverse is the conjugation by `u⁻¹`
(`CStarRing.norm_coe_unitary_mul`, `CStarRing.norm_mul_coe_unitary`). In particular derivatives
commute with the composition by it (`LinearIsometryEquiv.comp_fderiv`).

Searched: Mathlib at the pin (`Unitary.conjStarAlgAut` on the algebra; `Unitary.mulLeft`,
`Unitary.mulRight` as linear isometric equivalences of the algebra,
`Analysis/CStarAlgebra/Unitary/Maps`; no isometric equivalence of the self-adjoint part);
`selfAdjoint.unitaryConjLinear` (`Analysis/CStarAlgebra/Unitary/DetConj`).
-/

@[expose] public section

namespace selfAdjoint

variable {A : Type*} [CStarAlgebra A]

/-- **The conjugation by a unitary is a linear isometric equivalence of the self-adjoint part**:
there is a linear isometric equivalence with the values `a ↦ u a u⋆` (`unitaryConjLinear`),
whose inverse is the conjugation by `u⁻¹`. -/
theorem exists_linearIsometryEquiv_unitaryConjLinear (u : unitary A) :
    ∃ T : selfAdjoint A ≃ₗᵢ[ℝ] selfAdjoint A,
      (∀ a, T a = unitaryConjLinear u a) ∧ ∀ a, T.symm a = unitaryConjLinear u⁻¹ a := by
  have h₁ : unitaryConjLinear u ∘ₗ unitaryConjLinear u⁻¹ = LinearMap.id := by
    rw [← unitaryConjLinear_mul, mul_inv_cancel, unitaryConjLinear_one]
  have h₂ : unitaryConjLinear u⁻¹ ∘ₗ unitaryConjLinear u = LinearMap.id := by
    rw [← unitaryConjLinear_mul, inv_mul_cancel, unitaryConjLinear_one]
  have hn : ∀ a : selfAdjoint A, ‖unitaryConjLinear u a‖ = ‖a‖ := fun a ↦ by
    change ‖(u : A) * (a : A) * star (u : A)‖ = ‖(a : A)‖
    rw [mul_assoc, CStarRing.norm_coe_unitary_mul,
      show star (u : A) = ((star u : unitary A) : A) from rfl, CStarRing.norm_mul_coe_unitary]
  exact ⟨⟨(LinearEquiv.ofLinearMap (unitaryConjLinear u) (unitaryConjLinear u⁻¹) h₁ h₂ :
    selfAdjoint A ≃ₗ[ℝ] selfAdjoint A), hn⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end selfAdjoint

/-! ### Axiom guards -/

/-- info:
'selfAdjoint.exists_linearIsometryEquiv_unitaryConjLinear' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selfAdjoint.exists_linearIsometryEquiv_unitaryConjLinear
