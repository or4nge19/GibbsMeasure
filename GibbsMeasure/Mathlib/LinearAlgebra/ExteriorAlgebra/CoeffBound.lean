/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Coefficient bounds and measurable coefficients in a complex Grassmann algebra

For the Grassmann algebra of `ℂ^I` with the basis of ordered monomials `ψ^S`, write
`x = ∑_S x_S ψ^S` and `‖x‖₁ = ∑_S |x_S|` (`weightedCoeffNorm` with unit weights).

* `norm_repr_le_weightedCoeffNorm`: `|x_S| ≤ ‖x‖₁`.
* `weightedCoeffNorm_le_of_expansion`: a map `F` with `F x = ∑_S τ(x_S) F(ψ^S)`, `|τ c| ≤ |c|`
  (a linear substitution, or a conjugate-linear reflection) satisfies `‖F x‖₁ ≤ K ‖x‖₁`.
* `measurable_repr_of_expansion`, `measurable_repr_mul`: if the coefficients of `x(a)`, `y(a)`
  depend measurably on a parameter `a`, so do those of `F (x a)` and of `x a * y a`.
* `map_eq_sum_repr_smul`: the expansion of a linear substitution.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

variable {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

theorem norm_repr_le_weightedCoeffNorm (x : ExteriorAlgebra ℂ (I → ℂ)) (S : Finset I) :
    ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖ ≤
      weightedCoeffNorm (Pi.basisFun ℂ I) (fun _ ↦ 1) x := by
  rw [weightedCoeffNorm]
  calc ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖ =
        ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖ * ∏ _i ∈ S, (1 : ℝ) := by simp
    _ ≤ _ := single_le_sum (f := fun S ↦ ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖ *
        ∏ _i ∈ S, (1 : ℝ)) (fun _ _ ↦ by simp) (mem_univ S)

omit [Fintype J] [LinearOrder J] in
/-- **A linear substitution is the combination of its values on the monomials.** -/
theorem map_eq_sum_repr_smul (f : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (x : ExteriorAlgebra ℂ (I → ℂ)) :
    map f x = ∑ S, (Pi.basisFun ℂ I).ExteriorAlgebra.repr x S •
      map f ((Pi.basisFun ℂ I).ExteriorAlgebra S) := by
  conv_lhs => rw [← (Pi.basisFun ℂ I).ExteriorAlgebra.sum_repr x]
  rw [map_sum]
  simp only [map_smul]

/-- **`ℓ¹` bound through an expansion over the monomials**: if
`F x = ∑_S τ(x_S) F(ψ^S)` with `|τ c| ≤ |c|`, then `‖F x‖₁ ≤ (∑_S ‖F ψ^S‖₁) ‖x‖₁`. -/
theorem weightedCoeffNorm_le_of_expansion {F : ExteriorAlgebra ℂ (I → ℂ) →
      ExteriorAlgebra ℂ (J → ℂ)} {τ : ℂ → ℂ} (hτ : ∀ c, ‖τ c‖ ≤ ‖c‖)
    (hF : ∀ x, F x = ∑ S, τ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) •
      F ((Pi.basisFun ℂ I).ExteriorAlgebra S)) (x : ExteriorAlgebra ℂ (I → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ J) (fun _ ↦ 1) (F x) ≤
      (∑ S, weightedCoeffNorm (Pi.basisFun ℂ J) (fun _ ↦ 1)
        (F ((Pi.basisFun ℂ I).ExteriorAlgebra S))) *
        weightedCoeffNorm (Pi.basisFun ℂ I) (fun _ ↦ 1) x := by
  have hw : (0 : J → ℝ) ≤ fun _ ↦ 1 := fun _ ↦ zero_le_one
  rw [hF, sum_mul]
  refine (weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun S _ ↦ ?_)
  refine (weightedCoeffNorm_smul_le hw _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((hτ _).trans (norm_repr_le_weightedCoeffNorm x S))
    (weightedCoeffNorm_nonneg hw _)

omit [Fintype J] in
theorem repr_eq_sum_of_expansion [Finite J]
    {F : ExteriorAlgebra ℂ (I → ℂ) → ExteriorAlgebra ℂ (J → ℂ)} {τ : ℂ → ℂ}
    (hF : ∀ x, F x = ∑ S, τ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) •
      F ((Pi.basisFun ℂ I).ExteriorAlgebra S)) (x : ExteriorAlgebra ℂ (I → ℂ))
    (T : Finset J) :
    (Pi.basisFun ℂ J).ExteriorAlgebra.repr (F x) T =
      ∑ S, τ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) *
        (Pi.basisFun ℂ J).ExteriorAlgebra.repr (F ((Pi.basisFun ℂ I).ExteriorAlgebra S)) T := by
  rw [hF, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

variable {α : Type*} [MeasurableSpace α]

omit [Fintype J] in
/-- **Measurable coefficients through an expansion over the monomials.** -/
theorem measurable_repr_of_expansion [Finite J] {F : ExteriorAlgebra ℂ (I → ℂ) →
      ExteriorAlgebra ℂ (J → ℂ)} {τ : ℂ → ℂ} (hτ : Measurable τ)
    (hF : ∀ x, F x = ∑ S, τ ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) •
      F ((Pi.basisFun ℂ I).ExteriorAlgebra S)) {f : α → ExteriorAlgebra ℂ (I → ℂ)}
    (hf : ∀ S, Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (f a) S)
    (T : Finset J) :
    Measurable fun a ↦ (Pi.basisFun ℂ J).ExteriorAlgebra.repr (F (f a)) T := by
  have h (a : α) := repr_eq_sum_of_expansion hF (f a) T
  simp only [h]
  exact Finset.measurable_sum _ fun S _ ↦ (hτ.comp (hf S)).mul_const _

omit [Fintype I] in
/-- **Measurable coefficients of a product.** -/
theorem measurable_repr_mul [Finite I] {f g : α → ExteriorAlgebra ℂ (I → ℂ)}
    (hf : ∀ S, Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (f a) S)
    (hg : ∀ S, Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (g a) S)
    (T : Finset I) :
    Measurable fun a ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (f a * g a) T := by
  have := Fintype.ofFinite I
  have h (a : α) : (Pi.basisFun ℂ I).ExteriorAlgebra.repr (f a * g a) T =
      ∑ S, ∑ S', (Pi.basisFun ℂ I).ExteriorAlgebra.repr (f a) S *
        (Pi.basisFun ℂ I).ExteriorAlgebra.repr (g a) S' *
        (Pi.basisFun ℂ I).ExteriorAlgebra.repr ((Pi.basisFun ℂ I).ExteriorAlgebra S *
          (Pi.basisFun ℂ I).ExteriorAlgebra S') T := by
    conv_lhs => rw [← (Pi.basisFun ℂ I).ExteriorAlgebra.sum_repr (f a),
      ← (Pi.basisFun ℂ I).ExteriorAlgebra.sum_repr (g a), sum_mul_sum]
    simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  simp only [h]
  exact Finset.measurable_sum _ fun S _ ↦ Finset.measurable_sum _ fun S' _ ↦
    ((hf S).mul (hg S')).mul_const _

end ExteriorAlgebra
