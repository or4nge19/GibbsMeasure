/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The local logarithm under conjugation by exponentials, jointly

In a complete normed algebra over `𝕂 = ℝ` or `ℂ`, the analytic local logarithm
(`NormedSpace.localLog`) commutes with conjugation by `exp x`, jointly for `x` near `0` and `a`
near `1`: `log (exp x a exp (-x)) = exp x (log a) exp (-x)`
(`NormedSpace.eventually_localLog_exp_mul_mul_exp_neg`). For a fixed unit this is
`NormedSpace.eventually_localLog_units_conj`; the joint form is what a gauge transformation close
to `1` needs, its frames varying from site to site.

Over `ℝ` (so also over `ℂ`): `‖exp a exp b - 1‖ ≤ e^{‖a‖ + ‖b‖} - 1`
(`NormedSpace.norm_exp_mul_exp_sub_one_le`). Over `ℂ`: the local logarithm is Lipschitz near `1`
(`NormedSpace.exists_norm_localLog_le`) and inverts `exp` on a ball
(`NormedSpace.exists_ball_localLog`).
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

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- `‖exp a exp b - 1‖ ≤ e^{‖a‖ + ‖b‖} - 1`, in a complete normed algebra over `ℝ` (over `ℂ`
through `NormedAlgebra.complexToReal`). The statement is QuantumlibCore's (HEAD `6a7a0222`,
`QuantumlibCore/ToMathlib/Analysis/Normed/Algebra/LogOnePlus.lean`, Axiomatic AI), more general
than the carrier's earlier one over `ℂ`; the proof is the carrier's. -/
theorem norm_exp_mul_exp_sub_one_le (a b : A) :
    ‖exp a * exp b - 1‖ ≤ Real.exp (‖a‖ + ‖b‖) - 1 := by
  refine (norm_mul_sub_one_le _ _).trans ?_
  have h₁ := norm_exp_sub_one_le a
  have h₂ := norm_exp_sub_one_le b
  have := mul_le_mul (show 1 + ‖exp a - 1‖ ≤ Real.exp ‖a‖ by linarith)
    (show 1 + ‖exp b - 1‖ ≤ Real.exp ‖b‖ by linarith) (by positivity) (by positivity)
  rw [Real.exp_add]
  linarith

end NormedSpace

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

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

variable (A) in
/-- **The local logarithm on a ball about `1`**: for some `ρ > 0` it is analytic on the ball of
radius `ρ`, inverse to `exp` there, and `‖log a‖ ≤ (2 / ρ) ‖a - 1‖`. -/
theorem exists_ball_localLog : ∃ ρ > 0, AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ) ∧
    ∀ a : A, ‖a - 1‖ < ρ → exp (localLog ℂ A a) = a ∧
      ‖localLog ℂ A a‖ ≤ 2 / ρ * ‖a - 1‖ := by
  obtain ⟨ρ₁, hρ₁, han, hle⟩ := exists_norm_localLog_le A
  obtain ⟨δ, hδ, hδexp⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.2
  have hm : 0 < min (ρ₁ / 2) δ := lt_min (by positivity) hδ
  have hm₁ : min (ρ₁ / 2) δ ≤ ρ₁ / 2 := min_le_left _ _
  refine ⟨min (ρ₁ / 2) δ, hm, han.mono (Metric.ball_subset_ball (by linarith)),
    fun a ha ↦ ⟨?_, ?_⟩⟩
  · exact hδexp a (by rw [Metric.mem_ball, dist_eq_norm]; exact ha.trans_le (min_le_right _ _))
  · refine (hle a (ha.le.trans hm₁)).trans ?_
    gcongr
    linarith

end NormedSpace
