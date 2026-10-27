/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# Cauchy estimates along a complex line

For `g : E → F` analytic at every point `x + t v`, `‖t‖ < R`, of a complex line, bounded by `M`
there:

* `norm_sub_sub_fderiv_line_le`: `‖g (x + t v) - g x - g′(x) (t v)‖ ≤ 8 M / R² ‖t‖²` for
  `‖t‖ ≤ R / 4`;
* `norm_fderiv_line_le`: `‖g′(x) v‖ ≤ 2 M / R`.

No norm on `E` enters: these are the estimates of the one-variable function `t ↦ g (x + t v)`
(`norm_sub_sub_fderiv_zero_le`, `norm_fderiv_le_of_ball_zero` on `ℂ`, chain rule
`hasFDerivAt_comp_line`). They bound a map on the ball of any norm on `E` (a weighted or a
curl-aware norm, say) by its supremum on that ball.
-/

@[expose] public section

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {g : E → F} {x v : E} {R M : ℝ}

/-- The derivative of `g` along the complex line `t ↦ x + t v` at `t = 0`. -/
theorem hasFDerivAt_comp_line (hg : DifferentiableAt ℂ g x) :
    HasFDerivAt (fun t : ℂ ↦ g (x + t • v))
      ((fderiv ℂ g x).comp ((ContinuousLinearMap.id ℂ ℂ).smulRight v)) 0 := by
  have hl : HasFDerivAt (fun t : ℂ ↦ x + t • v) ((ContinuousLinearMap.id ℂ ℂ).smulRight v) 0 :=
    ((hasFDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hg' : HasFDerivAt g (fderiv ℂ g x) ((fun t : ℂ ↦ x + t • v) 0) := by
    simpa using hg.hasFDerivAt
  exact HasFDerivAt.comp (hg := hg') (hf := hl)

theorem analyticOnNhd_comp_line (han : ∀ t : ℂ, ‖t‖ < R → AnalyticAt ℂ g (x + t • v)) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦ g (x + t • v)) (ball 0 R) := fun t ht ↦ by
  have hline : AnalyticAt ℂ (fun s : ℂ ↦ x + (ContinuousLinearMap.id ℂ ℂ).smulRight v s) t :=
    analyticAt_const.add (ContinuousLinearMap.analyticAt _ t)
  have h := (han t (mem_ball_zero_iff.1 ht)).comp_of_eq hline (by simp)
  convert h using 2
  simp

theorem fderiv_comp_line_zero (hR : 0 < R)
    (han : ∀ t : ℂ, ‖t‖ < R → AnalyticAt ℂ g (x + t • v)) (t : ℂ) :
    fderiv ℂ (fun t : ℂ ↦ g (x + t • v)) 0 t = fderiv ℂ g x (t • v) := by
  have hg : DifferentiableAt ℂ g x := by
    have h := (han 0 (by simpa using hR)).differentiableAt
    rwa [zero_smul, add_zero] at h
  rw [(hasFDerivAt_comp_line hg).fderiv]
  simp

/-- **The derivative along a line**: `‖g′(x) v‖ ≤ 2 M / R`. -/
theorem norm_fderiv_line_le (hR : 0 < R)
    (han : ∀ t : ℂ, ‖t‖ < R → AnalyticAt ℂ g (x + t • v))
    (hM : ∀ t : ℂ, ‖t‖ < R → ‖g (x + t • v)‖ ≤ M) :
    ‖fderiv ℂ g x v‖ ≤ 2 * M / R := by
  have h := norm_fderiv_le_of_ball_zero hR (analyticOnNhd_comp_line han).differentiableOn
    (fun z hz ↦ hM z (mem_ball_zero_iff.1 hz)) (w := 0) (by rw [norm_zero]; linarith)
  have h1 := (fderiv ℂ (fun t : ℂ ↦ g (x + t • v)) 0).le_opNorm 1
  rw [fderiv_comp_line_zero hR han, one_smul, norm_one, mul_one] at h1
  exact h1.trans h

variable [CompleteSpace F]

/-- **The second-order remainder along a line**: `‖g (x + t v) - g x - g′(x) (t v)‖ ≤
8 M / R² ‖t‖²` for `‖t‖ ≤ R / 4`. -/
theorem norm_sub_sub_fderiv_line_le (hR : 0 < R)
    (han : ∀ t : ℂ, ‖t‖ < R → AnalyticAt ℂ g (x + t • v))
    (hM : ∀ t : ℂ, ‖t‖ < R → ‖g (x + t • v)‖ ≤ M) {t : ℂ} (ht : ‖t‖ ≤ R / 4) :
    ‖g (x + t • v) - g x - fderiv ℂ g x (t • v)‖ ≤ 8 * M / R ^ 2 * ‖t‖ ^ 2 := by
  have h := norm_sub_sub_fderiv_zero_le hR (analyticOnNhd_comp_line han)
    (fun z hz ↦ hM z (mem_ball_zero_iff.1 hz)) (ρ := ‖t‖) ht le_rfl
    (by rw [norm_zero]; exact norm_nonneg t) (x := t) (y := 0)
  rw [sub_zero, fderiv_comp_line_zero hR han, zero_smul, add_zero] at h
  calc _ ≤ 8 * M / R ^ 2 * ‖t‖ * ‖t‖ := h
    _ = 8 * M / R ^ 2 * ‖t‖ ^ 2 := by ring

end
