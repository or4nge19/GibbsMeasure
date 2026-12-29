/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# Cauchy bounds for a partial derivative

The derivative in the second variable of a bounded holomorphic map is Lipschitz
in the first variable on a quarter ball, with the dimension independent Cauchy constant.
-/

@[expose] public section

open Metric

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [CompleteSpace G]
  {f : E × F → G} {R M : ℝ}

/-- The partial derivative in the second variable is Lipschitz in the
first variable on the quarter ball, in operator norm. -/
theorem norm_fderiv_snd_sub_le_of_ball_zero (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E × F) R, ‖f z‖ ≤ M)
    {x y : E} (hx : ‖x‖ ≤ R / 4) (hy : ‖y‖ ≤ R / 4) :
    ‖fderiv ℂ (fun w : F ↦ f (x, w)) 0 - fderiv ℂ (fun w : F ↦ f (y, w)) 0‖ ≤
      8 * M / R ^ 2 * ‖x - y‖ := by
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hR hM
  have hpair (z : E) (hz : ‖z‖ ≤ R / 4) : ‖((z, 0) : E × F)‖ ≤ R / 4 := by
    rw [Prod.norm_def, norm_zero, max_le_iff]
    exact ⟨hz, by positivity⟩
  have hpart (z : E) (hz : ‖z‖ ≤ R / 4) :
      fderiv ℂ (fun w : F ↦ f (z, w)) 0 =
        (fderiv ℂ f (z, 0)).comp (ContinuousLinearMap.inr ℂ E F) := by
    have hdz := (hf (z, 0) (mem_ball_zero_iff.2
      ((hpair z hz).trans_lt (by linarith)))).differentiableAt.hasFDerivAt
    have hinc : HasFDerivAt (fun w : F ↦ ((z, w) : E × F))
        (ContinuousLinearMap.inr ℂ E F) 0 :=
      (hasFDerivAt_const z 0).prodMk (hasFDerivAt_id 0)
    exact (hdz.comp (0 : F) hinc).fderiv
  have hLip := norm_fderiv_sub_fderiv_le_of_ball_zero hR hf hM (hpair x hx) (hpair y hy)
  have hxy : ‖((x, 0) : E × F) - (y, 0)‖ = ‖x - y‖ := by
    rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  rw [hxy] at hLip
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [sub_apply, hpart x hx, hpart y hy,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  have hv : ‖((0, v) : E × F)‖ = ‖v‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  calc ‖fderiv ℂ f (x, 0) (0, v) - fderiv ℂ f (y, 0) (0, v)‖
      = ‖(fderiv ℂ f (x, 0) - fderiv ℂ f (y, 0)) (0, v)‖ := rfl
    _ ≤ ‖fderiv ℂ f (x, 0) - fderiv ℂ f (y, 0)‖ * ‖((0, v) : E × F)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (8 * M / R ^ 2 * ‖x - y‖) * ‖v‖ := by
      rw [hv]
      exact mul_le_mul_of_nonneg_right hLip (norm_nonneg v)
