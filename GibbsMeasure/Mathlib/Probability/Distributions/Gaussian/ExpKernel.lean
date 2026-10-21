/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Gaussian features of the exponential kernel

Under the standard Gaussian measure `γ` on `ℝ^J`, the Wick exponential of the linear form
`⟨a, ·⟩`, `ξ ↦ e^{⟨a, ξ⟩ - |a|²/2}` (`ProbabilityTheory.gaussianFeature`), is a positive function in
`L²(γ)` (`memLp_gaussianFeature`), and the exponential kernel is the Gram kernel of these features:

  `∫ e^{⟨a, ξ⟩ - |a|²/2} e^{⟨b, ξ⟩ - |b|²/2} dγ(ξ) = e^{⟨a, b⟩}`
  (`integral_gaussianFeature_mul`).

This is the factorisation of `e^{x₀ Re tr (g h⁻¹)}` through a Gaussian variable that makes a
transfer operator with this kernel of the form `B B⋆` with `B` Hilbert–Schmidt, in place of
Mercer's theorem.

## Searches

Mathlib `d13f23b7` has the moment-generating function of `gaussianReal`
(`ProbabilityTheory.mgf_gaussianReal`) and Fubini for products (`integral_fintype_prod_eq_prod`);
it has no feature map or Gram factorisation of the exponential kernel.
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {J : Type*} [Fintype J]

/-- The standard Gaussian measure on `ℝ^J`. -/
noncomputable abbrev stdGaussianPi (J : Type*) [Fintype J] : Measure (J → ℝ) :=
  Measure.pi fun _ : J ↦ gaussianReal 0 1

/-- **The Gaussian feature of `a ∈ ℝ^J`**: `ξ ↦ e^{⟨a, ξ⟩ - |a|²/2}`, the Wick exponential of
`⟨a, ·⟩` under the standard Gaussian measure. -/
noncomputable def gaussianFeature (a ξ : J → ℝ) : ℝ :=
  rexp (∑ j, (a j * ξ j - a j ^ 2 / 2))

theorem gaussianFeature_pos (a ξ : J → ℝ) : 0 < gaussianFeature a ξ :=
  exp_pos _

theorem measurable_gaussianFeature (a : J → ℝ) : Measurable (gaussianFeature a) :=
  measurable_exp.comp (Finset.measurable_sum _ fun j _ ↦
    ((measurable_const.mul (measurable_pi_apply j)).sub measurable_const))

/-- The product of two features is a product over the coordinates. -/
theorem gaussianFeature_mul_eq_prod (a b ξ : J → ℝ) :
    gaussianFeature a ξ * gaussianFeature b ξ =
      ∏ j, rexp ((a j + b j) * ξ j - (a j ^ 2 + b j ^ 2) / 2) := by
  rw [gaussianFeature, gaussianFeature, ← exp_add, ← Finset.sum_add_distrib, exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by ring_nf

theorem integral_exp_mul_sub_gaussianReal (t c : ℝ) :
    ∫ x, rexp (t * x - c) ∂gaussianReal 0 1 = rexp (t ^ 2 / 2 - c) := by
  simp_rw [exp_sub]
  rw [integral_div]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf, id, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  rw [h]

theorem integrable_gaussianFeature_mul (a b : J → ℝ) :
    Integrable (fun ξ ↦ gaussianFeature a ξ * gaussianFeature b ξ) (stdGaussianPi J) := by
  simp_rw [gaussianFeature_mul_eq_prod]
  refine Integrable.fintype_prod (f := fun j x ↦ rexp ((a j + b j) * x - (a j ^ 2 + b j ^ 2) / 2))
    fun j ↦ ?_
  simp_rw [exp_sub]
  exact (integrable_exp_mul_gaussianReal _).div_const _

/-- **The exponential kernel is the Gram kernel of the Gaussian features**:
`∫ e^{⟨a, ξ⟩ - |a|²/2} e^{⟨b, ξ⟩ - |b|²/2} dγ(ξ) = e^{⟨a, b⟩}`. -/
theorem integral_gaussianFeature_mul (a b : J → ℝ) :
    ∫ ξ, gaussianFeature a ξ * gaussianFeature b ξ ∂stdGaussianPi J = rexp (∑ j, a j * b j) := by
  simp_rw [gaussianFeature_mul_eq_prod]
  rw [integral_fintype_prod_eq_prod (f := fun j x ↦
    rexp ((a j + b j) * x - (a j ^ 2 + b j ^ 2) / 2)), exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [integral_exp_mul_sub_gaussianReal]; ring_nf

/-- **The Gaussian features are square-integrable**, with `∫ (e^{⟨a, ξ⟩ - |a|²/2})² dγ = e^{|a|²}`
(`integral_gaussianFeature_mul a a`). -/
theorem memLp_gaussianFeature (a : J → ℝ) : MemLp (gaussianFeature a) 2 (stdGaussianPi J) := by
  rw [memLp_two_iff_integrable_sq (measurable_gaussianFeature a).aestronglyMeasurable]
  simp_rw [sq]
  exact integrable_gaussianFeature_mul a a

end ProbabilityTheory
