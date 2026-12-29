/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.ParametricIntegral
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!+# Locally dominated analytic integrals

An integrable bound on each parameter neighbourhood suffices for analyticity of a parametric
integral on a finite-dimensional complex space. The bound is on the integrand; Cauchy's estimate
supplies the derivative bound on smaller discs. No bound on the integration variable is needed.

The one-variable differentiation theorem and Osgood's lemma are reused. Searched the pinned
Mathlib parametric-integral and dominated-convergence APIs, the carrier, and lgt's analytic APIs;
the several-variable bounded-kernel lemma in lgt is the special case of a fixed weighted bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Topology

namespace MeasureTheory

variable {α P : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The absolute tails of an integrably dominated family tend uniformly to zero on its
parameter set, along any measurable exhaustion that eventually contains almost every point.
Applying this on each parameter neighbourhood gives locally uniform absolute convergence. -/
theorem tendstoUniformlyOn_integral_norm_compl_of_dominated
    {f : P → α → ℂ} {s : Set P} (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ)
    {bound : α → ℝ} (hi : Integrable bound μ)
    (hb : ∀ᵐ x ∂μ, ∀ z ∈ s, ‖f z x‖ ≤ bound x)
    {t : ℕ → Set α} (ht : ∀ n, MeasurableSet (t n))
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ t n) :
    TendstoUniformlyOn (fun n z ↦ ∫ x in (t n)ᶜ, ‖f z x‖ ∂μ) (fun _ ↦ 0) atTop s := by
  have htend : Tendsto (fun n ↦ ∫ x in (t n)ᶜ, ‖bound x‖ ∂μ) atTop (𝓝 0) := by
    simp_rw [← integral_indicator (ht _).compl]
    have h := tendsto_integral_of_dominated_convergence (fun x ↦ ‖bound x‖)
      (fun n ↦ hi.norm.aestronglyMeasurable.indicator (ht n).compl) hi.norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        simpa using norm_indicator_le_norm_self (s := (t n)ᶜ) (f := fun x ↦ ‖bound x‖) x)
      (hcover.mono fun x hx ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr'
        (hx.mono fun n hn ↦ by simp [hn]))
    simpa using h
  rw [tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn z hz
  have hzi : Integrable (f z) μ := hi.mono' (hm z hz) (hb.mono fun x hx ↦ hx z hz)
  have hle : (∫ x in (t n)ᶜ, ‖f z x‖ ∂μ) ≤ ∫ x in (t n)ᶜ, ‖bound x‖ ∂μ := by
    apply integral_mono_ae hzi.norm.integrableOn hi.norm.integrableOn
    exact ae_restrict_of_ae (hb.mono fun x hx ↦ (hx z hz).trans (le_abs_self _))
  rw [dist_zero_left, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hle.trans_lt hn

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- An integrably dominated holomorphic family has an analytic integral in finitely many
complex parameters. -/
theorem analyticOnNhd_integral_of_dominated {f : E → α → F} {s : Set E} (hs : IsOpen s)
    (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z ↦ f z x) s)
    {bound : α → ℝ} (hb : ∀ᵐ x ∂μ, ∀ z ∈ s, ‖f z x‖ ≤ bound x)
    (hi : Integrable bound μ) : AnalyticOnNhd ℂ (fun z ↦ ∫ x, f z x ∂μ) s := by
  have hc : ContinuousOn (fun z ↦ ∫ x, f z x ∂μ) s :=
    continuousOn_of_dominated hm (fun z hz ↦ hb.mono fun x hx ↦ hx z hz) hi
      (hd.mono fun _ hx ↦ hx.continuousOn)
  refine hc.analyticOnNhd_of_differentiableAt_add_smul (Module.finBasis ℂ E) hs ?_
  intro z hz j
  let l : ℂ → E := fun t ↦ z + t • Module.finBasis ℂ E j
  have hl : Differentiable ℂ l :=
    (differentiable_const _).add (differentiable_id.smul_const _)
  have hO : IsOpen (l ⁻¹' s) := hs.preimage hl.continuous
  have h0 : (0 : ℂ) ∈ l ⁻¹' s := by simpa [l] using hz
  have h := differentiableOn_integral_of_dominated hO (fun t ht ↦ hm _ ht)
    (hd.mono fun x hx ↦ hx.comp hl.differentiableOn (mapsTo_preimage _ _))
    (hb.mono fun x hx t ht ↦ hx _ ht) hi
  exact h.differentiableAt (hO.mem_nhds h0)

/-- Local integrable bounds suffice: the majorant may depend on the parameter neighbourhood. -/
theorem analyticOnNhd_integral_of_locally_dominated {f : E → α → F} {s : Set E}
    (hs : IsOpen s) (hm : ∀ z ∈ s, AEStronglyMeasurable (f z) μ)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z ↦ f z x) s)
    (hb : ∀ z ∈ s, ∃ r > 0, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖f w x‖ ≤ bound x) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, f z x ∂μ) s := by
  intro z hz
  obtain ⟨r, hr, bound, hi, hb⟩ := hb z hz
  exact analyticOnNhd_integral_of_dominated (isOpen_ball.inter hs)
    (fun w hw ↦ hm w hw.2) (hd.mono fun _ hx ↦ hx.mono inter_subset_right)
    (hb.mono fun x hx w hw ↦ hx w hw.1) hi z ⟨mem_ball_self hr, hz⟩

/-- A locally uniformly bounded entire family integrated against an integrable complex weight
is entire. The local bounds are uniform in the integration variable, not bounds on it. -/
theorem analyticOnNhd_integral_mul_of_locally_bounded {w : α → ℂ} (hw : Integrable w μ)
    {D : E → α → ℂ} (hm : ∀ z, AEStronglyMeasurable (D z) μ)
    (hd : ∀ᵐ x ∂μ, Differentiable ℂ (fun z ↦ D z x))
    (hb : ∀ R > 0, ∃ K : ℝ, ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖D z x‖ ≤ K) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, w x * D z x ∂μ) univ := by
  have hc : ∀ z, ∃ R > 0, ∃ K : ℝ, ∀ᵐ x ∂μ, ∀ y ∈ ball z R, ‖D y x‖ ≤ K := by
    intro z
    obtain ⟨K, hK⟩ := hb (‖z‖ + 1) (by positivity)
    refine ⟨1, one_pos, K, hK.mono fun x hx y hy ↦ hx y ?_⟩
    have hnorm : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
    rw [mem_ball, dist_eq_norm] at hy
    linarith
  refine analyticOnNhd_integral_of_locally_dominated isOpen_univ
    (fun z _ ↦ hw.aestronglyMeasurable.mul (hm z))
    (hd.mono fun x hx ↦ (hx.const_mul _).differentiableOn) ?_
  intro z _
  obtain ⟨R, hR, K, hK⟩ := hc z
  refine ⟨R, hR, fun x ↦ ‖w x‖ * |K|, hw.norm.mul_const _, hK.mono fun x hx y hy ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hx y hy).trans (le_abs_self _)) (norm_nonneg _)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
/-- Differentiation under a locally dominated integral along an arbitrary holomorphic curve.
In particular this gives every coordinate or directional derivative of the integral. The
derivative's integrability is a conclusion, supplied by Cauchy's estimate on a larger disc. -/
theorem integrable_deriv_and_hasDerivAt_integral_comp_of_locally_dominated
    {f : E → α → F} (hm : ∀ z, AEStronglyMeasurable (f z) μ)
    (hd : ∀ᵐ x ∂μ, Differentiable ℂ (fun z ↦ f z x))
    (hb : ∀ z, ∃ r > 0, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖f w x‖ ≤ bound x)
    {γ : ℂ → E} (hγ : Differentiable ℂ γ) (t : ℂ) :
    Integrable (fun x ↦ deriv (fun z ↦ f (γ z) x) t) μ ∧
      HasDerivAt (fun z ↦ ∫ x, f (γ z) x ∂μ)
        (∫ x, deriv (fun z ↦ f (γ z) x) t ∂μ) t := by
  obtain ⟨r, hr, bound, hi, hb⟩ := hb (γ t)
  have hO : IsOpen (γ ⁻¹' ball (γ t) r) := isOpen_ball.preimage hγ.continuous
  exact integrable_deriv_and_hasDerivAt_integral_of_dominated hO
    (fun z _ ↦ hm (γ z)) (hd.mono fun x hx ↦ (hx.comp hγ).differentiableOn)
    (hb.mono fun x hx z hz ↦ hx _ hz) hi (mem_ball_self hr)

omit [FiniteDimensional ℂ E] in
/-- All orders of differentiation along a holomorphic parameter curve pass under the integral.
The local bounds are still on the original integrands, with no derivative hypotheses. -/
theorem integrable_iteratedDeriv_and_iteratedDeriv_integral_comp_of_locally_dominated
    {f : E → α → F} (hm : ∀ z, AEStronglyMeasurable (f z) μ)
    (hd : ∀ᵐ x ∂μ, Differentiable ℂ (fun z ↦ f z x))
    (hb : ∀ z, ∃ r > 0, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖f w x‖ ≤ bound x)
    {γ : ℂ → E} (hγ : Differentiable ℂ γ) (n : ℕ) (t : ℂ) :
    Integrable (fun x ↦ iteratedDeriv n (fun z ↦ f (γ z) x) t) μ ∧
      iteratedDeriv n (fun z ↦ ∫ x, f (γ z) x ∂μ) t =
        ∫ x, iteratedDeriv n (fun z ↦ f (γ z) x) t ∂μ := by
  refine Complex.integrable_iteratedDeriv_and_iteratedDeriv_integral_of_locally_dominated
    (fun z ↦ hm (γ z)) (hd.mono fun x hx ↦ hx.comp hγ) ?_ n t
  intro z
  obtain ⟨r, hr, bound, hi, hb⟩ := hb (γ z)
  have hO : IsOpen (γ ⁻¹' ball (γ z) r) := isOpen_ball.preimage hγ.continuous
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO z (mem_ball_self hr)
  exact ⟨ε, hε, bound, hi, hb.mono fun x hx w hw ↦ hx _ (hεO hw)⟩

end MeasureTheory
