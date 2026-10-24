/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# Products of unitaries perturbed factor by factor

In a C⋆-ring the distance between two ordered products of unitaries is at most the sum of the
distances of the factors, by telescoping and since multiplication by a unitary is an isometry:

* `CStarRing.norm_coe_unitary_list_ofFn_prod_sub_le`:
  `‖u₀ ⋯ uₙ₋₁ - v₀ ⋯ vₙ₋₁‖ ≤ ∑ ‖uᵢ - vᵢ‖`;
* `CStarRing.norm_coe_unitary_list_ofFn_prod_sub_one_le`: `‖g₀ ⋯ gₙ₋₁ - 1‖ ≤ ∑ ‖gᵢ - 1‖`;
* `CStarRing.norm_coe_unitary_mul_mul_inv_mul_inv_sub_le`: the four-factor form
  `‖u₁ u₂ u₃⁻¹ u₄⁻¹ - v₁ v₂ v₃⁻¹ v₄⁻¹‖ ≤ ∑ ‖uⱼ - vⱼ‖` of a plaquette holonomy, the inverse
  factors costing the same since inversion is an isometry of the unitaries.

For a self-adjoint `x` and a unitary `v` of a C⋆-algebra, `‖exp (i x) v - v‖ ≤ ‖x‖`
(`Unitary.norm_coe_expUnitary_mul_sub_le`, from `Unitary.norm_expUnitary_sub_one_le`). Hence if
the four transports of a plaquette are perturbed to `exp (i xⱼ) vⱼ`, its holonomy moves by at most
`∑ ‖xⱼ‖` (`Unitary.norm_coe_expUnitary_mul_mul_inv_mul_inv_sub_one_le`).

## Source

The four-link estimate is the plaquette step of the core-regularity bound in Bałaban's
large-field operation (T. Bałaban, CMP 122 (1989) 175, p. 194, and CMP 122 (1989) 355,
pp. 358–359); the product estimate `‖g₁ ⋯ g_r - 1‖ ≤ ∑ ‖gᵢ - 1‖` is the step "undo the gauge"
of CMP 122 (1989) 175, p. 193.
-/

@[expose] public section

namespace CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

/-- **Telescoping for ordered products of unitaries**:
`‖u₀ ⋯ uₙ₋₁ - v₀ ⋯ vₙ₋₁‖ ≤ ∑ ‖uᵢ - vᵢ‖`. -/
theorem norm_coe_unitary_list_ofFn_prod_sub_le : ∀ {n : ℕ} (u v : Fin n → unitary E),
    ‖(((List.ofFn u).prod : unitary E) : E) - ((List.ofFn v).prod : unitary E)‖ ≤
      ∑ i, ‖(u i : E) - v i‖
  | 0, u, v => by simp
  | n + 1, u, v => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    exact (norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans
      (add_le_add le_rfl (norm_coe_unitary_list_ofFn_prod_sub_le _ _))

/-- **An ordered product of unitaries close to `1`**: `‖g₀ ⋯ gₙ₋₁ - 1‖ ≤ ∑ ‖gᵢ - 1‖`. -/
theorem norm_coe_unitary_list_ofFn_prod_sub_one_le {n : ℕ} (g : Fin n → unitary E) :
    ‖(((List.ofFn g).prod : unitary E) : E) - 1‖ ≤ ∑ i, ‖(g i : E) - 1‖ := by
  simpa using norm_coe_unitary_list_ofFn_prod_sub_le g fun _ => 1

/-- **Plaquette-shaped products of unitaries**:
`‖u₁ u₂ u₃⁻¹ u₄⁻¹ - v₁ v₂ v₃⁻¹ v₄⁻¹‖ ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ + ‖u₃ - v₃‖ + ‖u₄ - v₄‖`. -/
theorem norm_coe_unitary_mul_mul_inv_mul_inv_sub_le (u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : unitary E) :
    ‖((u₁ * u₂ * u₃⁻¹ * u₄⁻¹ : unitary E) : E) - ((v₁ * v₂ * v₃⁻¹ * v₄⁻¹ : unitary E) : E)‖ ≤
      ‖(u₁ : E) - v₁‖ + ‖(u₂ : E) - v₂‖ + ‖(u₃ : E) - v₃‖ + ‖(u₄ : E) - v₄‖ := by
  have h₁ := norm_coe_unitary_mul_sub_mul_le u₁ v₁ u₂ v₂
  have h₂ := norm_coe_unitary_mul_sub_mul_le (u₁ * u₂) (v₁ * v₂) u₃⁻¹ v₃⁻¹
  have h₃ := norm_coe_unitary_mul_sub_mul_le (u₁ * u₂ * u₃⁻¹) (v₁ * v₂ * v₃⁻¹) u₄⁻¹ v₄⁻¹
  rw [norm_coe_unitary_inv_sub_inv] at h₂ h₃
  linarith

end CStarRing

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

/-- `‖exp (i x) v - v‖ ≤ ‖x‖` for `x` self-adjoint and `v` unitary. -/
theorem norm_coe_expUnitary_mul_sub_le (x : selfAdjoint A) (v : unitary A) :
    ‖((selfAdjoint.expUnitary x * v : unitary A) : A) - v‖ ≤ ‖x‖ := by
  rw [CStarRing.norm_coe_unitary_sub, mul_inv_cancel_right]
  exact norm_expUnitary_sub_one_le x

/-- **A plaquette holonomy with its four transports perturbed by exponentials**: if
`uⱼ = exp (i xⱼ) vⱼ` with `xⱼ` self-adjoint, then
`‖u₁ u₂ u₃⁻¹ u₄⁻¹ - 1‖ ≤ ‖v₁ v₂ v₃⁻¹ v₄⁻¹ - 1‖ + (‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖)`. -/
theorem norm_coe_expUnitary_mul_mul_inv_mul_inv_sub_one_le (x₁ x₂ x₃ x₄ : selfAdjoint A)
    (v₁ v₂ v₃ v₄ : unitary A) :
    ‖((selfAdjoint.expUnitary x₁ * v₁ * (selfAdjoint.expUnitary x₂ * v₂) *
        (selfAdjoint.expUnitary x₃ * v₃)⁻¹ * (selfAdjoint.expUnitary x₄ * v₄)⁻¹ :
          unitary A) : A) - 1‖ ≤
      ‖((v₁ * v₂ * v₃⁻¹ * v₄⁻¹ : unitary A) : A) - 1‖ + (‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖) := by
  have h := CStarRing.norm_coe_unitary_mul_mul_inv_mul_inv_sub_le
    (selfAdjoint.expUnitary x₁ * v₁) (selfAdjoint.expUnitary x₂ * v₂)
    (selfAdjoint.expUnitary x₃ * v₃) (selfAdjoint.expUnitary x₄ * v₄) v₁ v₂ v₃ v₄
  have h₁ := norm_coe_expUnitary_mul_sub_le x₁ v₁
  have h₂ := norm_coe_expUnitary_mul_sub_le x₂ v₂
  have h₃ := norm_coe_expUnitary_mul_sub_le x₃ v₃
  have h₄ := norm_coe_expUnitary_mul_sub_le x₄ v₄
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((v₁ * v₂ * v₃⁻¹ * v₄⁻¹ : unitary A) : A) _).trans ?_
  linarith

end Unitary
