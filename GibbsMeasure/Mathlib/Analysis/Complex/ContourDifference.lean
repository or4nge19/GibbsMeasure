/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The contour difference `C_r f = f 1 - f 0`

For `f` holomorphic on the disc `|t| < r`, `r > 1`, and continuous on its closure, the contour
integral

  `C_r f = (2πi)⁻¹ ∮_{|t| = r} f(t) / (t (t - 1)) dt`

of [NL1, §5.2] is the difference `f 1 - f 0`
(`DiffContOnCl.two_pi_I_inv_smul_circleIntegral_inv_mul_sub_one_smul`: Cauchy's integral formula
at `1` and at `0` after the partial fractions `1 / (t (t - 1)) = 1 / (t - 1) - 1 / t`), and it obeys
`‖f 1 - f 0‖ ≤ (r - 1)⁻¹ sup_{|t| = r} ‖f t‖` (`DiffContOnCl.norm_apply_one_sub_apply_zero_le`).

So the contour integral is not a separate object: the localization uses the difference itself,
which is the mixed difference with unit steps of `Analysis/Complex/Polydisc` in one parameter, and
this file identifies [NL1]'s contour formula and its bound with it.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §5.2
  (`subsec:rgnl-finite-localizations`): the contours `C_{r₁}`, `C_{r₂}`, `C_{r₄}` of
  eq:rgnl-G1 through eq:rgnl-finite-activity.
-/

@[expose] public section

open Complex Metric Set Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The contour difference** ([NL1, §5.2]): for `f` holomorphic on `|t| < r`, `r > 1`, and
continuous on `|t| ≤ r`, `(2πi)⁻¹ ∮_{|t| = r} f(t) / (t (t - 1)) dt = f 1 - f 0`. -/
theorem DiffContOnCl.two_pi_I_inv_smul_circleIntegral_inv_mul_sub_one_smul {f : ℂ → E} {r : ℝ}
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hr : 1 < r) :
    (2 * π * I : ℂ)⁻¹ • (∮ t in C(0, r), (t * (t - 1))⁻¹ • f t) = f 1 - f 0 := by
  have hr0 : 0 < r := by linarith
  have hcont : ContinuousOn f (sphere (0 : ℂ) r) :=
    hf.continuousOn.mono (by rw [closure_ball _ hr0.ne']; exact sphere_subset_closedBall)
  have hne : ∀ w : ℂ, ‖w‖ < r → ∀ t ∈ sphere (0 : ℂ) r, t - w ≠ 0 := fun w hw t ht h ↦ by
    rw [mem_sphere_zero_iff_norm] at ht
    rw [sub_eq_zero] at h
    rw [h] at ht
    linarith
  have hint : ∀ w : ℂ, ‖w‖ < r → CircleIntegrable (fun t ↦ (t - w)⁻¹ • f t) 0 r := fun w hw ↦
    (((continuousOn_id.sub continuousOn_const).inv₀ (hne w hw)).smul hcont).circleIntegrable hr0.le
  have h1 : ‖(1 : ℂ)‖ < r := by simpa using hr
  have h0 : ‖(0 : ℂ)‖ < r := by simpa using hr0
  have heq : EqOn (fun t ↦ (t * (t - 1))⁻¹ • f t)
      (fun t ↦ (t - 1)⁻¹ • f t - (t - 0)⁻¹ • f t) (sphere 0 r) := fun t ht ↦ by
    have ht1 := hne 1 h1 t ht
    have ht0 := hne 0 h0 t ht
    rw [sub_zero] at ht0
    simp only [sub_zero]
    rw [← sub_smul]
    congr 1
    field_simp
    ring
  rw [circleIntegral.integral_congr hr0.le heq, circleIntegral.integral_sub (hint 1 h1) (hint 0 h0),
    smul_sub, hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (by simpa using hr),
    hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (by simpa using hr0)]

/-- **The bound of the contour difference** ([NL1, §5.2]): for `f` holomorphic on `|t| < r`,
`r > 1`, continuous on `|t| ≤ r` and bounded by `C` on `|t| = r`, `‖f 1 - f 0‖ ≤ (r - 1)⁻¹ C`. -/
theorem DiffContOnCl.norm_apply_one_sub_apply_zero_le {f : ℂ → E} {r C : ℝ}
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hr : 1 < r) (hC : ∀ t ∈ sphere (0 : ℂ) r, ‖f t‖ ≤ C) :
    ‖f 1 - f 0‖ ≤ (r - 1)⁻¹ * C := by
  have hr0 : 0 < r := by linarith
  have hpos : 0 < r * (r - 1) := mul_pos hr0 (by linarith)
  rw [← hf.two_pi_I_inv_smul_circleIntegral_inv_mul_sub_one_smul hr]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr0.le
    (C := (r * (r - 1))⁻¹ * C) fun t ht ↦ ?_).trans_eq ?_
  · have ht' : ‖t‖ = r := by simpa using ht
    have h1 : r - 1 ≤ ‖t - 1‖ := by
      have := norm_sub_norm_le t 1
      rwa [ht', norm_one] at this
    rw [norm_smul, norm_inv, norm_mul, ht']
    exact mul_le_mul (inv_anti₀ hpos (mul_le_mul_of_nonneg_left h1 hr0.le)) (hC t ht)
      (norm_nonneg _) (inv_nonneg.2 hpos.le)
  · field_simp
