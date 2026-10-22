/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The local logarithm under conjugation by exponentials, jointly

In a complete normed algebra over `𝕂 = ℝ` or `ℂ`, the analytic local logarithm
(`NormedSpace.localLog`) commutes with conjugation by `exp x`, jointly for `x` near `0` and `a`
near `1`: `log (exp x a exp (-x)) = exp x (log a) exp (-x)`
(`NormedSpace.eventually_localLog_exp_mul_mul_exp_neg`). For a fixed unit this is
`NormedSpace.eventually_localLog_units_conj`; the joint form is what a gauge transformation close
to `1` needs, its frames varying from site to site.
-/

@[expose] public section

open Filter Topology
open scoped Nat

namespace NormedSpace

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

variable (𝕂 A) in
/-- **The local logarithm commutes with conjugation by exponentials, jointly**: for `x` near `0`
and `a` near `1`, `log (exp x a exp (-x)) = exp x (log a) exp (-x)`. -/
theorem eventually_localLog_exp_mul_mul_exp_neg :
    ∀ᶠ p : A × A in 𝓝 (0, 1), localLog 𝕂 A (exp p.1 * p.2 * exp (-p.1)) =
      exp p.1 * localLog 𝕂 A p.2 * exp (-p.1) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨han, h0, -, hleft, hright⟩ := localLog_spec 𝕂 A
  have hexp : Continuous (exp : A → A) := exp_continuous
  have hF : Tendsto (fun p : A × A ↦ exp p.1 * localLog 𝕂 A p.2 * exp (-p.1)) (𝓝 (0, 1))
      (𝓝 0) := by
    have h₁ : Tendsto (fun p : A × A ↦ exp p.1) (𝓝 (0, 1)) (𝓝 1) := by
      simpa [Function.comp_def] using (hexp.comp continuous_fst).tendsto ((0 : A), (1 : A))
    have h₂ : Tendsto (fun p : A × A ↦ localLog 𝕂 A p.2) (𝓝 (0, 1)) (𝓝 0) := by
      have := han.continuousAt.tendsto.comp (continuous_snd.tendsto ((0 : A), (1 : A)))
      simpa [Function.comp_def, h0] using this
    have h₃ : Tendsto (fun p : A × A ↦ exp (-p.1)) (𝓝 (0, 1)) (𝓝 1) := by
      simpa [Function.comp_def] using (hexp.comp continuous_fst.neg).tendsto ((0 : A), (1 : A))
    simpa using (h₁.mul h₂).mul h₃
  have hsnd : Tendsto (fun p : A × A ↦ p.2) (𝓝 (0, 1)) (𝓝 1) := continuous_snd.tendsto _
  filter_upwards [hF.eventually hleft, hsnd.eventually hright] with p hp hr
  set u : Aˣ := ⟨exp p.1, exp (-p.1),
    by rw [← exp_add_of_commute (Commute.refl p.1).neg_right, add_neg_cancel, exp_zero],
    by rw [← exp_add_of_commute (Commute.refl p.1).neg_left, neg_add_cancel, exp_zero]⟩
  have hc : exp (exp p.1 * localLog 𝕂 A p.2 * exp (-p.1)) =
      exp p.1 * p.2 * exp (-p.1) := by
    have h := exp_units_conj u (localLog 𝕂 A p.2)
    simp only [u, Units.inv_mk] at h
    rw [h, hr]
  rw [← hc, hp]

omit [CompleteSpace A] in
/-- `‖a b - 1‖ ≤ (1 + ‖a - 1‖) (1 + ‖b - 1‖) - 1`. -/
theorem norm_mul_sub_one_le (a b : A) :
    ‖a * b - 1‖ ≤ (1 + ‖a - 1‖) * (1 + ‖b - 1‖) - 1 := by
  have h : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
  rw [h]
  calc ‖(a - 1) * (b - 1) + (a - 1) + (b - 1)‖
      ≤ ‖a - 1‖ * ‖b - 1‖ + ‖a - 1‖ + ‖b - 1‖ :=
        (norm_add₃_le).trans (by gcongr; exact norm_mul_le _ _)
    _ = (1 + ‖a - 1‖) * (1 + ‖b - 1‖) - 1 := by ring

end NormedSpace

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **The exponential is within `e^{‖x‖} - 1` of `1`.** -/
theorem norm_exp_sub_one_le (x : A) : ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have hs : Summable fun n : ℕ ↦ ((n ! : ℂ)⁻¹) • x ^ n := expSeries_summable' (𝕂 := ℂ) x
  have hns : Summable fun n : ℕ ↦ ‖((n ! : ℂ)⁻¹) • x ^ n‖ := norm_expSeries_summable' (𝕂 := ℂ) x
  have he : exp x - 1 = ∑' n : ℕ, (((n + 1) ! : ℂ)⁻¹) • x ^ (n + 1) := by
    rw [congrFun (exp_eq_tsum ℂ) x, hs.tsum_eq_zero_add]
    simp
  have hr : Real.exp ‖x‖ - 1 = ∑' n : ℕ, ‖x‖ ^ (n + 1) / ((n + 1) ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, congrFun (exp_eq_tsum_div (𝔸 := ℝ)) ‖x‖,
      (Real.summable_pow_div_factorial ‖x‖).tsum_eq_zero_add]
    simp
  rw [he, hr]
  have hns' : Summable fun n : ℕ ↦ ‖(((n + 1) ! : ℂ)⁻¹) • x ^ (n + 1)‖ :=
    (summable_nat_add_iff 1).2 hns
  refine (norm_tsum_le_tsum_norm hns').trans (hns'.tsum_le_tsum (fun n ↦ ?_)
    ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial ‖x‖)))
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  gcongr
  exact norm_pow_le' x (Nat.succ_pos n)

variable (A) in
/-- **The local logarithm is Lipschitz near `1`**: for some `ρ > 0` it is analytic on the ball of
radius `ρ` about `1`, and `‖log a‖ ≤ (2 / ρ) ‖a - 1‖` for `‖a - 1‖ ≤ ρ / 2`. -/
theorem exists_norm_localLog_le : ∃ ρ > 0, AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ) ∧
    ∀ a : A, ‖a - 1‖ ≤ ρ / 2 → ‖localLog ℂ A a‖ ≤ 2 / ρ * ‖a - 1‖ := by
  obtain ⟨han, h0, -⟩ := localLog_spec ℂ A
  obtain ⟨r, hr, hanr⟩ := han.exists_ball_analyticOnNhd
  have hc : ∀ᶠ a in 𝓝 (1 : A), ‖localLog ℂ A a‖ < 1 := by
    have := han.continuousAt.norm.eventually (gt_mem_nhds (show ‖localLog ℂ A 1‖ < 1 by simp [h0]))
    exact this
  obtain ⟨r', hr', hr'c⟩ := Metric.eventually_nhds_iff_ball.1 hc
  set ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  refine ⟨ρ, hρ, hanr.mono (Metric.ball_subset_ball (min_le_left _ _)), fun a ha ↦ ?_⟩
  set f : A → A := fun z ↦ localLog ℂ A (1 + z)
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ) := fun z hz ↦ by
    have hz' : 1 + z ∈ Metric.ball (1 : A) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _)
    exact AnalyticAt.comp (g := localLog ℂ A) (hanr _ hz') (analyticAt_const.add analyticAt_id)
  have hM : ∀ z ∈ Metric.ball (0 : A) ρ, ‖f z‖ ≤ 1 := fun z hz ↦ by
    have hz' : 1 + z ∈ Metric.ball (1 : A) r' := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _)
    exact (hr'c _ hz').le
  have h := norm_sub_le_of_ball_zero hρ hf hM (x := a - 1) (y := 0) ha
    (by rw [norm_zero]; positivity)
  have e1 : f (a - 1) = localLog ℂ A a := by simp only [f, add_sub_cancel]
  have e2 : f 0 = 0 := by simp only [f, add_zero, h0]
  rw [e1, e2, sub_zero, sub_zero, mul_one] at h
  exact h

end NormedSpace
