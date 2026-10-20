/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina

# Smoothness of Exponential Families

For a finite measure `ν` on `Ω`, a bounded measurable family `φ : Ω → E →L[ℝ] ℝ` of linear forms
and a bounded measurable `G : Ω → V`, the exponential family
`w ↦ ∫ e^{φ(a) w} G(a) dν(a)` is differentiable with derivative
`∫ e^{φ(a) w} φ(a).smulRight (G a) dν(a)` (`hasFDerivAt_integral_exp_smul`), again an exponential
family, and hence `C^∞` (`contDiff_integral_exp_smul`). These are the Laplace transforms of
compactly supported finite measures, in particular the sourced partition functions and sourced
moments of a finite lattice theory.

Staged for Mathlib (`Mathlib.Analysis.Calculus.ParametricIntegral`). Searched at the pin
`d13f23b7`: `hasFDerivAt_integral_of_dominated_of_fderiv_le` gives one derivative; smoothness of
moment generating functions is known in one real variable only
(`ProbabilityTheory.analyticOn_mgf`).
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Ω → E →L[ℝ] ℝ}

/-- `(c • L).smulRight v = c • L.smulRight v`. -/
theorem ContinuousLinearMap.smul_smulRight (c : ℝ) (L : E →L[ℝ] ℝ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) : (c • L).smulRight v = c • L.smulRight v := by
  ext h
  simp [smul_smul]

/-- **The derivative of an exponential family**: for a finite measure `ν`, a bounded family `φ` of
linear forms and a bounded `G`, `w ↦ ∫ e^{φ(a) w} G(a) dν(a)` has derivative
`h ↦ ∫ e^{φ(a) w} φ(a) h G(a) dν(a)`, by dominated differentiation on the unit ball. -/
theorem hasFDerivAt_integral_exp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (hφm : AEStronglyMeasurable φ ν) {C : ℝ} (hφ : ∀ a, ‖φ a‖ ≤ C)
    {G : Ω → V} (hGm : AEStronglyMeasurable G ν) {K : ℝ} (hG : ∀ a, ‖G a‖ ≤ K) (w : E) :
    HasFDerivAt (fun w ↦ ∫ a, Real.exp (φ a w) • G a ∂ν)
      (∫ a, Real.exp (φ a w) • (φ a).smulRight (G a) ∂ν) w := by
  have hexp (x : E) : AEStronglyMeasurable (fun a ↦ Real.exp (φ a x)) ν :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_aestronglyMeasurable hφm)
  have hbd (a : Ω) (x : E) : Real.exp (φ a x) ≤ Real.exp (C * ‖x‖) := by
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [← Real.norm_eq_abs]
    exact ((φ a).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hφ a) (norm_nonneg _))
  have hsr : AEStronglyMeasurable (fun a ↦ (φ a).smulRight (G a)) ν :=
    (ContinuousLinearMap.smulRightL ℝ E V).aestronglyMeasurable_comp₂ hφm hGm
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x a ↦ Real.exp (φ a x) • G a)
    (F' := fun x a ↦ Real.exp (φ a x) • (φ a).smulRight (G a)) (Metric.ball_mem_nhds w one_pos)
    (bound := fun _ ↦ Real.exp (C * (‖w‖ + 1)) * (C * K))
    (Filter.Eventually.of_forall fun x ↦ (hexp x).smul hGm) ?_ ((hexp w).smul hsr)
    (Filter.Eventually.of_forall fun a x hx ↦ ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun a x _ ↦ ?_)
  · refine Integrable.of_bound ((hexp w).smul hGm) (Real.exp (C * ‖w‖) * K)
      (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hbd a w) (hG a) (norm_nonneg _) (Real.exp_pos _).le
  · have hC : 0 ≤ C := (norm_nonneg _).trans (hφ a)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ContinuousLinearMap.norm_smulRight_apply]
    refine mul_le_mul ((hbd a x).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC)))
      (mul_le_mul (hφ a) (hG a) (norm_nonneg _) hC) (by positivity) (Real.exp_pos _).le
    have := mem_ball_iff_norm.1 hx
    linarith [norm_le_insert' x w]
  · rw [← ContinuousLinearMap.smul_smulRight]
    exact ((φ a).hasFDerivAt.exp).smul_const (G a)

/-- The exponential family is `C^k` for every `k`, for every bounded `G` (in the universe of `E`,
so that the induction may pass to `G' = φ.smulRight G`). -/
theorem contDiff_integral_exp_smul_nat (hφm : AEStronglyMeasurable φ ν) {C : ℝ}
    (hφ : ∀ a, ‖φ a‖ ≤ C) (k : ℕ) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {G : Ω → V},
      AEStronglyMeasurable G ν → ∀ {K : ℝ}, (∀ a, ‖G a‖ ≤ K) →
        ContDiff ℝ k (fun w ↦ ∫ a, Real.exp (φ a w) • G a ∂ν) := by
  induction k with
  | zero =>
    intro V _ _ _ G hGm K hG
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun w ↦
      (hasFDerivAt_integral_exp_smul hφm hφ hGm hG w).differentiableAt.continuousAt)
  | succ k ih =>
    intro V _ _ _ G hGm K hG
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, ih (G := fun a ↦ (φ a).smulRight (G a))
      ((ContinuousLinearMap.smulRightL ℝ E V).aestronglyMeasurable_comp₂ hφm hGm)
      (K := C * K) fun a ↦ ?_, hasFDerivAt_integral_exp_smul hφm hφ hGm hG⟩
    have hC : 0 ≤ C := (norm_nonneg _).trans (hφ a)
    refine (ContinuousLinearMap.norm_smulRight_apply _ _).trans_le ?_
    exact mul_le_mul (hφ a) (hG a) (norm_nonneg _) hC

/-- **An exponential family of a finite measure with bounded exponents is smooth.** -/
theorem contDiff_integral_exp_smul {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (hφm : AEStronglyMeasurable φ ν) {C : ℝ} (hφ : ∀ a, ‖φ a‖ ≤ C)
    {G : Ω → V} (hGm : AEStronglyMeasurable G ν) {K : ℝ} (hG : ∀ a, ‖G a‖ ≤ K) :
    ContDiff ℝ ∞ (fun w ↦ ∫ a, Real.exp (φ a w) • G a ∂ν) :=
  contDiff_infty.2 fun k ↦ contDiff_integral_exp_smul_nat hφm hφ k hGm hG

/-- The derivative of an exponential family along `h`: `∫ e^{φ(a) w} φ(a) h G(a) dν(a)`. -/
theorem fderiv_integral_exp_smul_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (hφm : AEStronglyMeasurable φ ν) {C : ℝ} (hφ : ∀ a, ‖φ a‖ ≤ C)
    {G : Ω → V} (hGm : AEStronglyMeasurable G ν) {K : ℝ} (hG : ∀ a, ‖G a‖ ≤ K) (w h : E) :
    fderiv ℝ (fun w ↦ ∫ a, Real.exp (φ a w) • G a ∂ν) w h =
      ∫ a, Real.exp (φ a w) • (φ a h • G a) ∂ν := by
  rw [(hasFDerivAt_integral_exp_smul hφm hφ hGm hG w).fderiv]
  have hexp : AEStronglyMeasurable (fun a ↦ Real.exp (φ a w)) ν :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_aestronglyMeasurable hφm)
  have hint : Integrable (fun a ↦ Real.exp (φ a w) • (φ a).smulRight (G a)) ν := by
    refine Integrable.of_bound (hexp.smul
      ((ContinuousLinearMap.smulRightL ℝ E V).aestronglyMeasurable_comp₂ hφm hGm))
      (Real.exp (C * ‖w‖) * (C * K)) (Filter.Eventually.of_forall fun a ↦ ?_)
    have hC : 0 ≤ C := (norm_nonneg _).trans (hφ a)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ContinuousLinearMap.norm_smulRight_apply]
    refine mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans ?_))
      (mul_le_mul (hφ a) (hG a) (norm_nonneg _) hC) (by positivity) (Real.exp_pos _).le
    rw [← Real.norm_eq_abs]
    exact ((φ a).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hφ a) (norm_nonneg _))
  rw [ContinuousLinearMap.integral_apply hint h]
  rfl
