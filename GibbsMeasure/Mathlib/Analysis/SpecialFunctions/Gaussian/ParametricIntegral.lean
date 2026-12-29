/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Integral
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Fiber
public import Mathlib.MeasureTheory.Integral.Prod

/-!+# Analytic parameter integrals with Gaussian weights

An exponentially growing Borel observable times a Gaussian and a uniformly locally bounded
holomorphic family has an analytic integral. The integration space can be any finite-dimensional
real normed space with an additive Haar measure, with an additional finite-measure variable.
The Gaussian majorant retains one quarter of the quadratic decay.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace MeasureTheory

/-- Exponential linear growth consumes only one quarter of Gaussian quadratic decay. -/
theorem norm_mul_exp_neg_norm_sq_div_two_mul_le {U : Type*} [NormedAddCommGroup U]
    {Φ : U → ℂ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * ‖u‖)) {D : ℂ} {u : U} (hD : ‖D‖ ≤ K) :
    ‖Φ u * (Real.exp (-‖u‖ ^ 2 / 2) : ℂ) * D‖ ≤
      C * K * Real.exp (C ^ 2) * Real.exp (-‖u‖ ^ 2 / 4) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    ‖Φ u‖ * Real.exp (-‖u‖ ^ 2 / 2) * ‖D‖ ≤
        (C * Real.exp (C * ‖u‖)) * Real.exp (-‖u‖ ^ 2 / 2) * K := by
      gcongr
      exact hΦ u
    _ = C * K * Real.exp (C * ‖u‖ - ‖u‖ ^ 2 / 2) := by
      rw [show C * ‖u‖ - ‖u‖ ^ 2 / 2 = C * ‖u‖ + (-‖u‖ ^ 2 / 2) by ring,
        Real.exp_add]
      ring
    _ ≤ C * K * Real.exp (C ^ 2 - ‖u‖ ^ 2 / 4) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC hK)
      nlinarith [sq_nonneg (C - ‖u‖ / 2)]
    _ = C * K * Real.exp (C ^ 2) * Real.exp (-‖u‖ ^ 2 / 4) := by
      rw [show C ^ 2 - ‖u‖ ^ 2 / 4 = C ^ 2 + (-‖u‖ ^ 2 / 4) by ring, Real.exp_add]
      ring

variable {Θ U E : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsFiniteMeasure ν]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U] {μ : Measure U} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- A locally bounded entire family with an exponentially growing observable and Gaussian
weight has locally integrable majorants, uniformly in both integration variables. -/
theorem exists_integrable_bound_mul_gaussian {D : E → Θ × U → ℂ}
    (hD : ∀ s > 0, ∃ K : ℝ, ∀ a, ‖a‖ ≤ s → ∀ y, ‖D a y‖ ≤ K)
    {Φ : U → ℂ} {C : ℝ} (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * ‖u‖)) (s : ℝ)
    (hs : 0 < s) :
    ∃ bound : Θ × U → ℝ, Integrable bound (ν.prod μ) ∧
      ∀ a, ‖a‖ ≤ s → ∀ y,
        ‖Φ y.2 * (Real.exp (-‖y.2‖ ^ 2 / 2) : ℂ) * D a y‖ ≤ bound y := by
  obtain ⟨K, hK⟩ := hD s hs
  have hC : 0 ≤ C := by simpa using (norm_nonneg (Φ 0)).trans (hΦ 0)
  refine ⟨fun y ↦ C * max K 0 * Real.exp (C ^ 2) * Real.exp (-‖y.2‖ ^ 2 / 4), ?_, ?_⟩
  · have hi := (integrable_exp_neg_mul_norm_sq μ (a := 1 / 4) (by norm_num)).comp_snd ν
    convert hi.const_mul (C * max K 0 * Real.exp (C ^ 2)) using 1
    ext y
    congr 2
    ring
  · intro a ha y
    exact norm_mul_exp_neg_norm_sq_div_two_mul_le hC (le_max_right _ _) hΦ
      ((hK a ha y).trans (le_max_left _ _))

/-- The Gaussian parameter integral is entire and absolutely convergent at every parameter.
The parameter space is any finite-dimensional complex normed space; in sup norm its balls
are polydiscs. -/
theorem analyticOnNhd_integral_mul_gaussian {D : E → Θ × U → ℂ}
    (hm : ∀ a, Measurable (D a)) (hd : ∀ y, Differentiable ℂ (fun a ↦ D a y))
    (hb : ∀ s > 0, ∃ K : ℝ, ∀ a, ‖a‖ ≤ s → ∀ y, ‖D a y‖ ≤ K)
    {Φ : U → ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * ‖u‖)) :
    (∀ a, Integrable (fun y ↦
      Φ y.2 * (Real.exp (-‖y.2‖ ^ 2 / 2) : ℂ) * D a y) (ν.prod μ)) ∧
      AnalyticOnNhd ℂ (fun a ↦ ∫ y,
        Φ y.2 * (Real.exp (-‖y.2‖ ^ 2 / 2) : ℂ) * D a y ∂ν.prod μ) univ := by
  let f : E → Θ × U → ℂ := fun a y ↦
    Φ y.2 * (Real.exp (-‖y.2‖ ^ 2 / 2) : ℂ) * D a y
  have hfm (a : E) : Measurable (f a) := by
    exact ((hΦm.comp measurable_snd).mul (by fun_prop)).mul (hm a)
  have hbound (a : E) := exists_integrable_bound_mul_gaussian
    (ν := ν) (μ := μ) hb hΦ (‖a‖ + 1) (by positivity)
  refine ⟨fun a ↦ ?_, analyticOnNhd_integral_of_locally_dominated isOpen_univ
    (fun a _ ↦ (hfm a).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ((hd y).const_mul _).differentiableOn) ?_⟩
  · obtain ⟨bound, hi, h⟩ := hbound a
    exact hi.mono' (hfm a).aestronglyMeasurable (ae_of_all _ (h a (by linarith)))
  · intro a _
    obtain ⟨bound, hi, h⟩ := hbound a
    refine ⟨1, one_pos, bound, hi, ae_of_all _ fun y b hb ↦ h b ?_ y⟩
    have hba : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by simpa using norm_add_le (b - a) a
    rw [mem_ball, dist_eq_norm] at hb
    linarith

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
/-- Absolute tails of the Gaussian parameter integral tend uniformly to zero on every source
ball (every polydisc for the sup norm), along any measurable exhaustion of the integration
space. Thus absolute convergence is locally uniform, not just pointwise. -/
theorem tendstoUniformlyOn_integral_norm_compl_mul_gaussian {D : E → Θ × U → ℂ}
    (hm : ∀ a, Measurable (D a))
    (hb : ∀ s > 0, ∃ K : ℝ, ∀ a, ‖a‖ ≤ s → ∀ y, ‖D a y‖ ≤ K)
    {Φ : U → ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * ‖u‖)) {R : ℝ} (hR : 0 < R)
    {t : ℕ → Set (Θ × U)} (ht : ∀ n, MeasurableSet (t n))
    (hcover : ∀ᵐ y ∂ν.prod μ, ∀ᶠ n in atTop, y ∈ t n) :
    TendstoUniformlyOn (fun n a ↦ ∫ y in (t n)ᶜ,
      ‖Φ y.2 * (Real.exp (-‖y.2‖ ^ 2 / 2) : ℂ) * D a y‖ ∂ν.prod μ)
        (fun _ ↦ 0) atTop (closedBall 0 R) := by
  obtain ⟨bound, hi, hbound⟩ :=
    exists_integrable_bound_mul_gaussian (ν := ν) (μ := μ) hb hΦ R hR
  refine tendstoUniformlyOn_integral_norm_compl_of_dominated (fun a _ ↦ ?_) hi
    (ae_of_all _ fun y a ha ↦ hbound a ?_ y) ht hcover
  · exact (((hΦm.comp measurable_snd).mul (by fun_prop)).mul (hm a)).aestronglyMeasurable
  · simpa only [mem_closedBall, dist_zero_right] using ha

/-- Fubini gives the same analytic Gaussian integral in iterated form, with the finite-measure
variable outside. Absolute convergence is supplied by `analyticOnNhd_integral_mul_gaussian`. -/
theorem analyticOnNhd_integral_integral_mul_gaussian {D : E → Θ × U → ℂ}
    (hm : ∀ a, Measurable (D a)) (hd : ∀ y, Differentiable ℂ (fun a ↦ D a y))
    (hb : ∀ s > 0, ∃ K : ℝ, ∀ a, ‖a‖ ≤ s → ∀ y, ‖D a y‖ ≤ K)
    {Φ : U → ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * ‖u‖)) :
    AnalyticOnNhd ℂ (fun a ↦ ∫ θ, ∫ u,
      Φ u * (Real.exp (-‖u‖ ^ 2 / 2) : ℂ) * D a (θ, u) ∂μ ∂ν) univ := by
  have h := analyticOnNhd_integral_mul_gaussian (ν := ν) (μ := μ) hm hd hb hΦm hΦ
  have heq : (fun a ↦ ∫ θ, ∫ u,
      Φ u * (Real.exp (-‖u‖ ^ 2 / 2) : ℂ) * D a (θ, u) ∂μ ∂ν) =
      fun a ↦ ∫ y, Φ y.2 * (Real.exp (-‖y.2‖ ^ 2 / 2) : ℂ) * D a y ∂ν.prod μ :=
    funext fun a ↦ (integral_prod _ (h.1 a)).symm
  rw [heq]
  exact h.2

end MeasureTheory
