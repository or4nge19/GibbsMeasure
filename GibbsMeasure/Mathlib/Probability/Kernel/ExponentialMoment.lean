/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.IntegralCExp
public import GibbsMeasure.Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Integral

/-!
# Complex exponential insertions through a fixed Markov kernel

Complex sources enter as integrands against the original positive measure and kernel. All
absolute exponential moments suffice for entire dependence and arbitrary mixed derivatives.
The constant observable preserves the sourced mass. No complex density measure is introduced.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset

namespace ProbabilityTheory.Kernel

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
  {μ : Measure X} (P : Kernel X Y) [IsMarkovKernel P]

/-- A Markov transition contracts every uniform bound on a test observable. -/
theorem norm_integral_apply_le {F : Y → ℂ} {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C) (x : X) :
    ‖∫ y, F y ∂P x‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := P x) (ae_of_all _ hF)

/-- All absolute exponential moments survive multiplication by a bounded Markov expectation. -/
theorem integrable_exp_norm_integral_apply {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun x ↦ Real.exp (R * ∑ i, ‖V i x‖)) μ)
    {F : Y → ℂ} (hFm : StronglyMeasurable F) {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C)
    (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun x ↦ ‖∫ y, F y ∂P x‖ * Real.exp (R * ∑ i, ‖V i x‖)) μ := by
  refine ((hi R hR).const_mul C).mono'
    (hFm.integral_kernel.aestronglyMeasurable.norm.mul
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hV i).norm).const_mul R)))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (norm_integral_apply_le P hF x) (Real.exp_nonneg _)

/-- A bounded observable transported by a frozen Markov kernel has an entire sourced integral.
Absolute exponential integrability replaces boundedness of the source observables. -/
theorem analyticOnNhd_integral_exp_apply {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun x ↦ Real.exp (R * ∑ i, ‖V i x‖)) μ)
    {F : Y → ℂ} (hFm : StronglyMeasurable F) {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦
      ∫ x, (∫ y, F y ∂P x) * Complex.exp (∑ i, z i * V i x) ∂μ) Set.univ :=
  analyticOnNhd_integral_mul_exp_of_integrable_exp_norm
    hFm.integral_kernel.aestronglyMeasurable hV
    (integrable_exp_norm_integral_apply P hV hi hFm hF)

/-- Arbitrary mixed derivatives pass through a frozen Markov step with the exact product
insertion. Directions may repeat, so this includes every multi-index. -/
theorem iteratedFDeriv_integral_exp_apply {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun x ↦ Real.exp (R * ∑ i, ‖V i x‖)) μ)
    {F : Y → ℂ} (hFm : StronglyMeasurable F) {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C)
    (n : ℕ) (z : ι → ℂ) (m : Fin n → ι → ℂ) :
    iteratedFDeriv ℂ n (fun z : ι → ℂ ↦
      ∫ x, (∫ y, F y ∂P x) * Complex.exp (∑ i, z i * V i x) ∂μ) z m =
      ∫ x, ((∫ y, F y ∂P x) * ∏ j, ∑ i, m j i * V i x) *
        Complex.exp (∑ i, z i * V i x) ∂μ :=
  iteratedFDeriv_integral_mul_exp_sum hFm.integral_kernel.aestronglyMeasurable hV
    (integrable_exp_norm_integral_apply P hV hi hFm hF) n z m

/-- The Markov bound retains the real part of the source exponent, rather than its norm. -/
theorem norm_integral_exp_apply_le {V : ι → X → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun x ↦ Real.exp (R * ∑ i, ‖V i x‖)) μ)
    {F : Y → ℂ} {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C) (z : ι → ℂ) :
    ‖∫ x, (∫ y, F y ∂P x) * Complex.exp (∑ i, z i * V i x) ∂μ‖ ≤
      C * ∫ x, Real.exp (∑ i, z i * V i x).re ∂μ := by
  have he := integrable_mul_exp_sum_of_integrable_exp_norm
    (w := fun _ : X ↦ (1 : ℂ)) aestronglyMeasurable_const hV
    (fun R hR ↦ by simpa using hi R hR) z
  have hr : Integrable (fun x ↦ Real.exp (∑ i, z i * V i x).re) μ := by
    simpa only [one_mul, Complex.norm_exp] using he.norm
  calc
    _ ≤ ∫ x, C * Real.exp (∑ i, z i * V i x).re ∂μ := by
      apply norm_integral_le_of_norm_le (hr.const_mul C)
      exact ae_of_all _ fun x ↦ by
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul_of_nonneg_right (norm_integral_apply_le P hF x) (Real.exp_nonneg _)
    _ = _ := integral_const_mul _ _

/-- A nonnegative real tilt has exactly the usual test integral after the same kernel.
The density and kernel may be singular; no reference density on the output space is needed. -/
theorem integral_bind_withDensity_ofReal {w : X → ℝ} (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) {F : Y → ℂ} (hFm : StronglyMeasurable F)
    {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C) :
    (∫ y, F y ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (w x))).bind P) =
      ∫ x, (w x : ℂ) * ∫ y, F y ∂P x ∂μ := by
  have : IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) :=
    isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  have hFi : Integrable F ((μ.withDensity (fun x ↦ ENNReal.ofReal (w x))).bind P) :=
    Integrable.of_bound hFm.aestronglyMeasurable C (ae_of_all _ hF)
  rw [Measure.integral_bind hFi]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun x ↦ ENNReal.ofReal (w x))
    (ENNReal.measurable_ofReal.comp_aemeasurable hw.aemeasurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hw0.mono fun x hx ↦ by
    simp [ENNReal.toReal_ofReal hx, Complex.real_smul])

/-- A frozen Markov step preserves the full complex sourced mass. -/
theorem integral_exp_one_apply (V : ι → X → ℂ) (z : ι → ℂ) :
    (∫ x, (∫ _y, (1 : ℂ) ∂P x) * Complex.exp (∑ i, z i * V i x) ∂μ) =
      ∫ x, Complex.exp (∑ i, z i * V i x) ∂μ := by simp

end ProbabilityTheory.Kernel
