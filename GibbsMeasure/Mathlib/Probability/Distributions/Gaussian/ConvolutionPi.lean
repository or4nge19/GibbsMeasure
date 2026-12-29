/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Convolution

/-!
# Convolution of centred Gaussian densities with a variance in each coordinate

The product form of `integral_gaussianPDFReal_mul_gaussianPDFReal` on `L → ℝ`, `L` finite, with a
variance `v l` in each coordinate:

`∫ ∏_l g_{s_l}(x_l - y_l) ∏_l g_{t_l}(y_l - z_l) dy = ∏_l g_{s_l + t_l}(x_l - z_l)`

(`integral_prod_gaussianPDFReal_pi_mul_prod_gaussianPDFReal_pi`), and its form in `ℝ≥0∞`
(`lintegral_ofReal_prod_gaussianPDFReal_pi_mul`). The constant variances are
`integral_prod_gaussianPDFReal_mul_prod_gaussianPDFReal`. These are the kernels of the electric
operators `e^{-∑_l v_l E_l²/2}` with different variances on different links: in [LP1,
eq:diag-mixed-trace] the kernel `K_{β, S}` has the variance `1/2` on the links of `S` and `1` on
the others, and its square root `1/4` and `1/2`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.2, eq:diag-mixed-trace, eq:diag-variance-trace.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

variable {L : Type*} [Fintype L]

/-- **The convolution semigroup on `L → ℝ` with a variance in each coordinate**:
`∫ ∏_l g_{s_l}(x_l - y_l) ∏_l g_{t_l}(y_l - z_l) dy = ∏_l g_{s_l + t_l}(x_l - z_l)`. -/
theorem integral_prod_gaussianPDFReal_pi_mul_prod_gaussianPDFReal_pi {v₁ v₂ : L → ℝ≥0}
    (h₁ : ∀ l, v₁ l ≠ 0) (h₂ : ∀ l, v₂ l ≠ 0) (x z : L → ℝ) :
    ∫ y : L → ℝ, (∏ l, gaussianPDFReal 0 (v₁ l) (x l - y l)) *
        ∏ l, gaussianPDFReal 0 (v₂ l) (y l - z l) =
      ∏ l, gaussianPDFReal 0 (v₁ l + v₂ l) (x l - z l) := by
  simp only [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun l y ↦ gaussianPDFReal 0 (v₁ l) (x l - y) * gaussianPDFReal 0 (v₂ l) (y - z l))]
  exact Finset.prod_congr rfl fun l _ ↦
    integral_gaussianPDFReal_mul_gaussianPDFReal (h₁ l) (h₂ l) (x l) (z l)

/-- **The product heat kernel with a variance in each coordinate is bounded**. -/
theorem prod_gaussianPDFReal_pi_le (v : L → ℝ≥0) (x : L → ℝ) :
    ∏ l, gaussianPDFReal 0 (v l) (x l) ≤ ∏ l, (√(2 * π * v l))⁻¹ :=
  Finset.prod_le_prod₀ (fun l _ ↦ gaussianPDFReal_nonneg 0 (v l) _)
    fun l _ ↦ gaussianPDFReal_le 0 (v l) _

/-- **The convolution semigroup on `L → ℝ` with a variance in each coordinate, in `ℝ≥0∞`**:
`∫ g_s(y - x) g_t(x) dx = g_{s+t}(y)`. -/
theorem lintegral_ofReal_prod_gaussianPDFReal_pi_mul {v₁ v₂ : L → ℝ≥0} (h₁ : ∀ l, v₁ l ≠ 0)
    (h₂ : ∀ l, v₂ l ≠ 0) (y : L → ℝ) :
    ∫⁻ x : L → ℝ, ENNReal.ofReal (∏ l, gaussianPDFReal 0 (v₁ l) (y l - x l)) *
        ENNReal.ofReal (∏ l, gaussianPDFReal 0 (v₂ l) (x l)) =
      ENNReal.ofReal (∏ l, gaussianPDFReal 0 (v₁ l + v₂ l) (y l)) := by
  have hnn : ∀ (v : L → ℝ≥0) (x : L → ℝ), 0 ≤ ∏ l, gaussianPDFReal 0 (v l) (x l) :=
    fun v x ↦ Finset.prod_nonneg fun l _ ↦ gaussianPDFReal_nonneg 0 (v l) _
  have hint : Integrable (fun x : L → ℝ ↦
      (∏ l, gaussianPDFReal 0 (v₁ l) (y l - x l)) * ∏ l, gaussianPDFReal 0 (v₂ l) (x l)) := by
    refine (Integrable.fintype_prod (f := fun l ↦ gaussianPDFReal 0 (v₂ l))
      fun l ↦ integrable_gaussianPDFReal 0 (v₂ l)).bdd_mul
      (c := ∏ l, (√(2 * π * v₁ l))⁻¹) ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (Finset.measurable_prod _ fun l _ ↦ (measurable_gaussianPDFReal 0 (v₁ l)).comp
        (measurable_const.sub (measurable_pi_apply l))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hnn v₁ _)]
      exact prod_gaussianPDFReal_pi_le v₁ (fun l ↦ y l - x l)
  simp only [← ENNReal.ofReal_mul (hnn v₁ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦
    mul_nonneg (hnn v₁ _) (hnn v₂ _))]
  congr 1
  have h := integral_prod_gaussianPDFReal_pi_mul_prod_gaussianPDFReal_pi h₁ h₂ y 0
  simp only [Pi.zero_apply, sub_zero] at h
  exact h

end ProbabilityTheory
