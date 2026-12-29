/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphy of parametric integrals

A parametric integral `t ↦ ∫ F t x ∂μ` of integrands holomorphic in `t` on an open set `U`, with
a single integrable majorant `‖F t x‖ ≤ bound x` for all `t ∈ U`, is holomorphic on `U`
(`differentiableOn_integral_of_dominated`). No bound on the derivatives is assumed: Cauchy's
estimate on a circle of radius `ε` inside `U` bounds `‖∂_t F t x‖` by `bound x / ε`
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`), the derivative in `t` is an a.e. limit of
difference quotients, hence measurable in `x`, and dominated differentiation applies
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).

Searched (pin `d13f23b7`): Mathlib has dominated differentiation with a derivative majorant
(`hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
`hasFDerivAt_integral_of_dominated_of_fderiv_le`) and Cauchy's estimate, and no statement that a
dominated integral of holomorphic functions is holomorphic.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Topology

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **Differentiation under a dominated holomorphic integral**: if `F t` is a.e. strongly
measurable for `t ∈ U`, `F · x` is holomorphic on the open set `U` for a.e. `x`, and
`‖F t x‖ ≤ bound x` for `t ∈ U` with `bound` integrable, the derivative is integrable and may be
passed under the integral. -/
theorem integrable_deriv_and_hasDerivAt_integral_of_dominated
    {F : ℂ → α → E} {U : Set ℂ} (hU : IsOpen U)
    {bound : α → ℝ} (hF_meas : ∀ t ∈ U, AEStronglyMeasurable (F t) μ)
    (hF_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (F · x) U)
    (h_bound : ∀ᵐ x ∂μ, ∀ t ∈ U, ‖F t x‖ ≤ bound x) (hbound : Integrable bound μ)
    {t₀ : ℂ} (ht₀ : t₀ ∈ U) :
    Integrable (fun x ↦ deriv (F · x) t₀) μ ∧
      HasDerivAt (fun t ↦ ∫ x, F t x ∂μ) (∫ x, deriv (F · x) t₀ ∂μ) t₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU t₀ ht₀
  set ε := r / 3 with hεdef
  have hε : 0 < ε := by positivity
  -- the closed disc of radius `2 ε` lies in `U`
  have hball : ∀ t ∈ ball t₀ ε, closedBall t ε ⊆ U := fun t ht z hz ↦ hrU (by
    rw [mem_ball] at ht ⊢
    rw [mem_closedBall] at hz
    linarith [dist_triangle z t t₀])
  have hF_int : Integrable (F t₀) μ :=
    hbound.mono' (hF_meas t₀ ht₀) (h_bound.mono fun x hx ↦ hx t₀ ht₀)
  -- the derivative in `t` is measurable in `x`
  have hF'_meas : AEStronglyMeasurable (fun x ↦ deriv (F · x) t₀) μ := by
    have hseq : Tendsto (fun k : ℕ ↦ ((ε / (k + 2) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · rw [← Complex.ofReal_zero]
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_div_atTop_nhds_zero_nat ε |>.comp (tendsto_add_atTop_nat 2) |>.congr
            fun k ↦ by simp [Function.comp_apply])
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (k : ℕ) x ↦
      (((ε / (k + 2) : ℝ) : ℂ))⁻¹ • (F (t₀ + ((ε / (k + 2) : ℝ) : ℂ)) x - F t₀ x))
      (fun k ↦ ?_) ?_
    · refine ((hF_meas _ (hrU ?_)).sub (hF_meas t₀ ht₀)).const_smul _
      rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ε / (k + 2) ≤ ε / 1 := div_le_div_of_nonneg_left hε.le one_pos (by linarith)
        _ < r := by rw [div_one, hεdef]; linarith
    · filter_upwards [hF_diff] with x hx
      exact ((hx.differentiableAt (hU.mem_nhds ht₀)).hasDerivAt.tendsto_slope_zero).comp hseq
  -- Cauchy's estimate bounds the derivative on the disc of radius `ε`
  have h_bound' : ∀ᵐ x ∂μ, ∀ t ∈ ball t₀ ε, ‖deriv (F · x) t‖ ≤ bound x / ε := by
    filter_upwards [hF_diff, h_bound] with x hx hxb t ht
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε ?_ fun z hz ↦
      hxb z (hball t ht (sphere_subset_closedBall hz))
    exact (hx.mono (hball t ht)).diffContOnCl_ball subset_rfl
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ ball t₀ ε, HasDerivAt (F · x) (deriv (F · x) t) t := by
    filter_upwards [hF_diff] with x hx t ht
    exact (hx.differentiableAt (hU.mem_nhds (hball t ht (mem_closedBall_self hε.le)))).hasDerivAt
  have hmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ :=
    Filter.mem_of_superset (hU.mem_nhds ht₀) fun t ht ↦ hF_meas t ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ hε) hmeas hF_int
    hF'_meas h_bound' (hbound.div_const ε) h_diff)

/-- A dominated integral of holomorphic functions is holomorphic. Cauchy's estimate supplies
an integrable derivative bound on each smaller disc. -/
theorem differentiableOn_integral_of_dominated {F : ℂ → α → E} {U : Set ℂ} (hU : IsOpen U)
    {bound : α → ℝ} (hF_meas : ∀ t ∈ U, AEStronglyMeasurable (F t) μ)
    (hF_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (F · x) U)
    (h_bound : ∀ᵐ x ∂μ, ∀ t ∈ U, ‖F t x‖ ≤ bound x) (hbound : Integrable bound μ) :
    DifferentiableOn ℂ (fun t ↦ ∫ x, F t x ∂μ) U := fun _ ht ↦
  (integrable_deriv_and_hasDerivAt_integral_of_dominated hU hF_meas hF_diff
    h_bound hbound ht).2.differentiableAt.differentiableWithinAt

/-- Every derivative can be passed under a locally dominated entire integral. Cauchy's
estimate on the larger disc supplies local integrable bounds for the derivative family,
so the first-derivative theorem can be iterated without assuming derivative bounds. -/
theorem Complex.integrable_iteratedDeriv_and_iteratedDeriv_integral_of_locally_dominated
    [CompleteSpace E] {F : ℂ → α → E}
    (hm : ∀ z, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ x ∂μ, Differentiable ℂ (F · x))
    (hb : ∀ z, ∃ r > 0, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖F w x‖ ≤ bound x) (n : ℕ) (z : ℂ) :
    Integrable (fun x ↦ iteratedDeriv n (F · x) z) μ ∧
      iteratedDeriv n (fun w ↦ ∫ x, F w x ∂μ) z =
        ∫ x, iteratedDeriv n (F · x) z ∂μ := by
  induction n generalizing F z with
  | zero =>
    obtain ⟨r, hr, bound, hi, hb⟩ := hb z
    exact ⟨hi.mono' (hm z) (hb.mono fun x hx ↦ hx z (mem_ball_self hr)), rfl⟩
  | succ n ih =>
    have hfirst (w : ℂ) : Integrable (fun x ↦ deriv (F · x) w) μ ∧
        HasDerivAt (fun w ↦ ∫ x, F w x ∂μ) (∫ x, deriv (F · x) w ∂μ) w := by
      obtain ⟨r, hr, bound, hi, hb⟩ := hb w
      exact integrable_deriv_and_hasDerivAt_integral_of_dominated isOpen_ball
        (fun t _ ↦ hm t) (hd.mono fun x hx ↦ hx.differentiableOn) hb hi (mem_ball_self hr)
    have hgd : ∀ᵐ x ∂μ, Differentiable ℂ (fun w ↦ deriv (F · x) w) :=
      hd.mono fun x hx ↦ hx.deriv
    have hgb (w : ℂ) : ∃ r > 0, ∃ bound : α → ℝ, Integrable bound μ ∧
        ∀ᵐ x ∂μ, ∀ t ∈ ball w r, ‖deriv (F · x) t‖ ≤ bound x := by
      obtain ⟨r, hr, bound, hi, hb⟩ := hb w
      refine ⟨r / 2, by positivity, fun x ↦ bound x / (r / 2), hi.div_const _, ?_⟩
      filter_upwards [hd, hb] with x hx hxb t ht
      refine norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        (hx.differentiableOn.diffContOnCl_ball (Set.subset_univ _)) fun u hu ↦ hxb u ?_
      rw [mem_ball] at ht ⊢
      rw [mem_sphere] at hu
      linarith [dist_triangle u t w]
    have h := ih (fun w ↦ (hfirst w).1.aestronglyMeasurable) hgd hgb z
    refine ⟨by simpa only [iteratedDeriv_succ'] using h.1, ?_⟩
    have heq : deriv (fun w ↦ ∫ x, F w x ∂μ) = fun w ↦ ∫ x, deriv (F · x) w ∂μ :=
      funext fun w ↦ (hfirst w).2.deriv
    rw [iteratedDeriv_succ', heq, h.2]
    simp only [iteratedDeriv_succ']
