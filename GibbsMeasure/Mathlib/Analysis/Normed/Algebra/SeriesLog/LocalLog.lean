/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogExp
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Bounds

/-!
# The series logarithm is the local logarithm near `1`, at explicit radii

A complete normed algebra `B` over `ℂ` carries two local inverses of the exponential near `1`:
`NormedSpace.localLog ℂ B`, the local inverse given by the inverse function theorem, and the
series `NormedSpace.seriesLog ℂ`, which converges on `‖a - 1‖ < 1`. The source of the first is a
choice of that theorem (`Classical.choose` of `HasStrictFDerivAt.approximates_deriv_on_open_nhds`,
an open set specified only by the approximation property, which every small ball has), so no ball
of a given radius about `1` is provably in its target, and its values off the target are those of
`Function.invFunOn`: an agreement of the two on a ball of explicit radius does not follow from the
definitions and is not stated. This file proves that they have the same germ at `1` and that the
series satisfies every clause of `NormedSpace.localLog_spec` and, at the explicit radius `1 / 2`,
the conclusion of `NormedSpace.exists_ball_localLog`:

* `NormedSpace.eventually_localLog_eq_seriesLog`: `localLog ℂ B a = seriesLog ℂ a` near `1`;
* `NormedSpace.seriesLog_spec`: the five clauses of `localLog_spec` for `seriesLog ℂ`;
* `NormedSpace.seriesLog_spec_ball_half`: `seriesLog ℂ` is analytic on the ball of radius `1 / 2`
  about `1`, a right inverse of `exp` there, and `‖log a‖ ≤ 4 ‖a - 1‖` on it.
-/

@[expose] public section

open Filter Topology Metric

namespace NormedSpace

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- **The local logarithm and the series logarithm have the same germ at `1`**: near `1`,
`localLog ℂ B a = seriesLog ℂ a`. Proof: `log a → 0` as `a → 1`, `localLog` is a left inverse of
`exp` near `0` and `exp (log a) = a` on `‖a - 1‖ < 1` (`exp_seriesLog`). -/
theorem eventually_localLog_eq_seriesLog :
    ∀ᶠ a in 𝓝 (1 : B), localLog ℂ B a = seriesLog ℂ a := by
  obtain ⟨-, -, -, hleft, -⟩ := localLog_spec ℂ B
  have ht : Tendsto (seriesLog ℂ (𝔸 := B)) (𝓝 1) (𝓝 0) := by
    have h := (analyticOnNhd_seriesLog ℂ (𝔸 := B) 1 (mem_ball_self one_pos)).continuousAt.tendsto
    rwa [seriesLog_one] at h
  have hball : ∀ᶠ a in 𝓝 (1 : B), ‖a - 1‖ < 1 := by
    filter_upwards [ball_mem_nhds (1 : B) one_pos] with a ha
    rwa [mem_ball, dist_eq_norm] at ha
  filter_upwards [ht.eventually hleft, hball] with a h1 h2
  rw [exp_seriesLog h2] at h1
  exact h1

/-- **The series logarithm satisfies every clause of `localLog_spec`**: it is analytic at `1`,
vanishes there with derivative `id`, is a left inverse of `exp` near `0` and a right inverse near
`1` (the last on the whole ball `‖a - 1‖ < 1`, `exp_seriesLog`). -/
theorem seriesLog_spec : AnalyticAt ℂ (seriesLog ℂ (𝔸 := B)) 1 ∧ seriesLog ℂ (1 : B) = 0 ∧
    HasFDerivAt (seriesLog ℂ (𝔸 := B)) (ContinuousLinearMap.id ℂ B) 1 ∧
      (∀ᶠ x in 𝓝 (0 : B), seriesLog ℂ (exp x) = x) ∧
        ∀ᶠ a in 𝓝 (1 : B), exp (seriesLog ℂ a) = a := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  obtain ⟨-, -, hd, hleft, -⟩ := localLog_spec ℂ B
  have he := eventually_localLog_eq_seriesLog (B := B)
  refine ⟨analyticOnNhd_seriesLog ℂ 1 (mem_ball_self one_pos), seriesLog_one ℂ,
    hd.congr_of_eventuallyEq (he.mono fun a ha ↦ ha.symm), ?_, ?_⟩
  · have ht : Tendsto (exp : B → B) (𝓝 0) (𝓝 1) := by
      have h := exp_continuous.tendsto (0 : B)
      rwa [exp_zero] at h
    filter_upwards [ht.eventually he, hleft] with x h1 h2
    exact h1.symm.trans h2
  · filter_upwards [ball_mem_nhds (1 : B) one_pos] with a ha
    rw [mem_ball, dist_eq_norm] at ha
    exact exp_seriesLog ha

/-- **The conclusion of `exists_ball_localLog` for the series logarithm at the radius `1 / 2`**:
`seriesLog ℂ` is analytic on the ball of radius `1 / 2` about `1`, and for `‖a - 1‖ < 1 / 2`,
`exp (log a) = a` and `‖log a‖ ≤ (2 / (1 / 2)) ‖a - 1‖ = 4 ‖a - 1‖` (from
`‖log a‖ ≤ ‖a - 1‖ / (1 - ‖a - 1‖)`, `norm_seriesLog_le`). -/
theorem seriesLog_spec_ball_half :
    AnalyticOnNhd ℂ (seriesLog ℂ (𝔸 := B)) (ball 1 (1 / 2)) ∧
      ∀ a : B, ‖a - 1‖ < 1 / 2 → exp (seriesLog ℂ a) = a ∧
        ‖seriesLog ℂ a‖ ≤ 2 / (1 / 2) * ‖a - 1‖ := by
  refine ⟨(analyticOnNhd_seriesLog ℂ).mono (ball_subset_ball (by norm_num)), fun a ha ↦
    ⟨exp_seriesLog (ha.trans (by norm_num)), ?_⟩⟩
  have h1 : ‖a - 1‖ < 1 := ha.trans (by norm_num)
  have h0 := norm_nonneg (a - 1)
  have h4 : (2 : ℝ) / (1 / 2) = 4 := by norm_num
  refine (norm_seriesLog_le (𝕂 := ℂ) h1).trans ?_
  rw [h4, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 3 - 4 * ‖a - 1‖)]

end NormedSpace
