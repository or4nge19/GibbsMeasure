/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog

/-!
# The local logarithm of a product of two exponentials

In a complete normed algebra over `ℂ`, `log (exp a exp b) = a + b + O(‖a‖ ‖b‖)` near `0`, with the
analytic local logarithm (`NormedSpace.localLog`): the first step of the Baker–Campbell–Hausdorff
expansion, as a bound (`NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le`). The defect
`log (exp a exp b) - a - b` is analytic and vanishes on both axes `a = 0` and `b = 0`; two Cauchy
estimates, one in each variable, give the product `‖a‖ ‖b‖`, and two more its Lipschitz bound
`‖n(a, b) - n(a′, b′)‖ ≤ C (‖b‖ ‖a - a′‖ + ‖a′‖ ‖b - b′‖)`
(`NormedSpace.exists_norm_localLog_exp_mul_exp_sub_sub_le`): a difference of `n` costs the size of
the other variable.
-/

@[expose] public section

open Filter Topology Metric

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

variable (A) in
/-- **The local logarithm of a product of exponentials, to second order, with its Lipschitz
bound**: there are `ρ > 0` and `C`, depending on `A` only, such that for `‖a‖, ‖b‖, ‖a′‖, ‖b′‖ ≤ ρ`
the defect `n(a, b) = log (exp a exp b) - a - b` obeys `‖n(a, b)‖ ≤ C ‖a‖ ‖b‖` and
`‖n(a, b) - n(a′, b′)‖ ≤ C (‖b‖ ‖a - a′‖ + ‖a′‖ ‖b - b′‖)`; moreover `exp a exp b` lies in a ball
about `1` on which `log` is analytic and inverse to `exp` (`exists_ball_localLog`). The Lipschitz
bound is a Cauchy estimate in each variable of `n`, which is `O(‖b‖)` at fixed `a` and `O(‖a‖)` at
fixed `b`. -/
theorem exists_norm_localLog_exp_mul_exp_sub_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∃ ρ₁ > 0,
    AnalyticOnNhd ℂ (localLog ℂ A) (ball 1 ρ₁) ∧
    ∀ a b : A, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      ‖exp a * exp b - 1‖ < ρ₁ ∧ exp (localLog ℂ A (exp a * exp b)) = exp a * exp b ∧
      ‖localLog ℂ A (exp a * exp b) - a - b‖ ≤ C * ‖a‖ * ‖b‖ ∧
      ∀ a' b' : A, ‖a'‖ ≤ ρ → ‖b'‖ ≤ ρ →
        ‖(localLog ℂ A (exp a * exp b) - a - b) -
            (localLog ℂ A (exp a' * exp b') - a' - b')‖ ≤
          C * (‖b‖ * ‖a - a'‖ + ‖a'‖ * ‖b - b'‖) := by
  obtain ⟨ρ₁, hρ₁, han, hlog⟩ := exists_ball_localLog A
  obtain ⟨δ, hδ, hδlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  have hl0 : 0 < Real.log (1 + ρ₁ / 2) := Real.log_pos (by linarith)
  set ρ : ℝ := min (δ / 8) (Real.log (1 + ρ₁ / 2) / 8) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρδ : 4 * ρ < δ := by
    have := min_le_left (δ / 8) (Real.log (1 + ρ₁ / 2) / 8)
    linarith
  -- products of exponentials of the polydisk of radius `4 ρ` stay in the ball of the logarithm
  have hexp (a b : A) (ha : ‖a‖ < 4 * ρ) (hb : ‖b‖ < 4 * ρ) : ‖exp a * exp b - 1‖ ≤ ρ₁ / 2 := by
    refine (norm_exp_mul_exp_sub_one_le a b).trans ?_
    have h8 : ‖a‖ + ‖b‖ ≤ Real.log (1 + ρ₁ / 2) := by
      have := min_le_right (δ / 8) (Real.log (1 + ρ₁ / 2) / 8)
      linarith
    have := Real.exp_le_exp.2 h8
    rw [Real.exp_log (by linarith)] at this
    linarith
  have hexp' (a b : A) (ha : ‖a‖ < 4 * ρ) (hb : ‖b‖ < 4 * ρ) : ‖exp a * exp b - 1‖ < ρ₁ :=
    (hexp a b ha hb).trans_lt (by linarith)
  -- the logarithm of an exponential of the polydisk
  have hlogexp (x : A) (hx : ‖x‖ < 4 * ρ) : localLog ℂ A (exp x) = x :=
    hδlog x (mem_ball_zero_iff.2 (hx.trans hρδ))
  -- the defect, analytic in each variable on the ball of radius `4 ρ`
  set M : ℝ := 1 + 8 * ρ with hM
  have hanG (a b : A) (ha : ‖a‖ < 4 * ρ) (hb : ‖b‖ < 4 * ρ) :
      AnalyticAt ℂ (fun p : A × A ↦ localLog ℂ A (exp p.1 * exp p.2) - p.1 - p.2) (a, b) := by
    have hl : AnalyticAt ℂ (localLog ℂ A) (exp a * exp b) :=
      han _ (by rw [mem_ball, dist_eq_norm]; exact hexp' a b ha hb)
    have he : AnalyticAt ℂ (fun p : A × A ↦ exp p.1 * exp p.2) (a, b) :=
      ((exp_analytic a).comp analyticAt_fst).mul ((exp_analytic b).comp analyticAt_snd)
    exact ((AnalyticAt.comp (g := localLog ℂ A) (f := fun p : A × A ↦ exp p.1 * exp p.2) hl
      he).sub analyticAt_fst).sub analyticAt_snd
  have hboundG (a b : A) (ha : ‖a‖ < 4 * ρ) (hb : ‖b‖ < 4 * ρ) :
      ‖localLog ℂ A (exp a * exp b) - a - b‖ ≤ M := by
    have h1 := (hlog _ (hexp' a b ha hb)).2
    have h2 : 2 / ρ₁ * ‖exp a * exp b - 1‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hρ₁]
      linarith [hexp a b ha hb]
    calc ‖localLog ℂ A (exp a * exp b) - a - b‖
        ≤ ‖localLog ℂ A (exp a * exp b)‖ + ‖a‖ + ‖b‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ M := by rw [hM]; linarith
  -- first estimate: in `b`, at every `a` of the polydisk
  have hstep₁ (a b : A) (ha : ‖a‖ < 4 * ρ) (hb : ‖b‖ ≤ 2 * ρ) :
      ‖localLog ℂ A (exp a * exp b) - a - b‖ ≤ M / (2 * ρ) * ‖b‖ := by
    set f : A → A := fun b ↦ localLog ℂ A (exp a * exp b) - a - b with hf
    have hfan : AnalyticOnNhd ℂ f (ball 0 (4 * ρ)) := fun b' hb' ↦ by
      have h := hanG a b' ha (mem_ball_zero_iff.1 hb')
      exact AnalyticAt.comp (f := fun b : A ↦ (a, b)) h
        (AnalyticAt.prod analyticAt_const analyticAt_id)
    have hfM : ∀ z ∈ ball (0 : A) (4 * ρ), ‖f z‖ ≤ M := fun z hz ↦
      hboundG a z ha (mem_ball_zero_iff.1 hz)
    have h := norm_sub_le_of_ball_zero (by positivity) hfan hfM (x := b) (y := 0)
      (by linarith) (by rw [norm_zero]; positivity)
    have hf0 : f 0 = 0 := by
      simp only [hf, exp_zero, mul_one, sub_zero, hlogexp a ha, sub_self]
    rw [hf0, sub_zero, sub_zero] at h
    calc ‖f b‖ ≤ 2 * M / (4 * ρ) * ‖b‖ := h
      _ = M / (2 * ρ) * ‖b‖ := by field_simp; ring
  -- the same estimate in `a`, at every `b` of the polydisk
  have hstep₂ (a b : A) (ha : ‖a‖ ≤ 2 * ρ) (hb : ‖b‖ < 4 * ρ) :
      ‖localLog ℂ A (exp a * exp b) - a - b‖ ≤ M / (2 * ρ) * ‖a‖ := by
    set f : A → A := fun a ↦ localLog ℂ A (exp a * exp b) - a - b with hf
    have hfan : AnalyticOnNhd ℂ f (ball 0 (4 * ρ)) := fun a' ha' ↦ by
      have h := hanG a' b (mem_ball_zero_iff.1 ha') hb
      exact AnalyticAt.comp (f := fun a : A ↦ (a, b)) h
        (AnalyticAt.prod analyticAt_id analyticAt_const)
    have hfM : ∀ z ∈ ball (0 : A) (4 * ρ), ‖f z‖ ≤ M := fun z hz ↦
      hboundG z b (mem_ball_zero_iff.1 hz) hb
    have h := norm_sub_le_of_ball_zero (by positivity) hfan hfM (x := a) (y := 0)
      (by linarith) (by rw [norm_zero]; positivity)
    have hf0 : f 0 = 0 := by
      simp only [hf, exp_zero, one_mul, hlogexp b hb, sub_zero, sub_self]
    rw [hf0, sub_zero, sub_zero] at h
    calc ‖f a‖ ≤ 2 * M / (4 * ρ) * ‖a‖ := h
      _ = M / (2 * ρ) * ‖a‖ := by field_simp; ring
  -- second estimate: in `a`, at every `b` of the smaller ball
  refine ⟨ρ, hρ0, M / (4 * ρ ^ 2), by positivity, ρ₁, hρ₁, han, fun a b ha hb ↦ ?_⟩
  have ha4 : ‖a‖ < 4 * ρ := by linarith
  have hb4 : ‖b‖ < 4 * ρ := by linarith
  refine ⟨hexp' a b ha4 hb4, (hlog _ (hexp' a b ha4 hb4)).1, ?_, fun a' b' ha' hb' ↦ ?_⟩
  rotate_left
  · -- the Lipschitz bound, one variable at a time
    set G : A → A → A := fun a b ↦ localLog ℂ A (exp a * exp b) - a - b with hG
    have h₁ : ‖G a b - G a' b‖ ≤ M / (4 * ρ ^ 2) * (‖b‖ * ‖a - a'‖) := by
      have hfan : AnalyticOnNhd ℂ (fun a ↦ G a b) (ball 0 (4 * ρ)) := fun a'' ha'' ↦
        AnalyticAt.comp (f := fun a : A ↦ (a, b)) (hanG a'' b (mem_ball_zero_iff.1 ha'') hb4)
          (AnalyticAt.prod analyticAt_id analyticAt_const)
      have h := norm_sub_le_of_ball_zero (by positivity) hfan (fun z hz ↦
        hstep₁ z b (mem_ball_zero_iff.1 hz) (by linarith)) (x := a) (y := a') (by linarith)
        (by linarith)
      calc ‖G a b - G a' b‖ ≤ 2 * (M / (2 * ρ) * ‖b‖) / (4 * ρ) * ‖a - a'‖ := h
        _ = M / (4 * ρ ^ 2) * (‖b‖ * ‖a - a'‖) := by field_simp
    have h₂ : ‖G a' b - G a' b'‖ ≤ M / (4 * ρ ^ 2) * (‖a'‖ * ‖b - b'‖) := by
      have hfan : AnalyticOnNhd ℂ (fun b ↦ G a' b) (ball 0 (4 * ρ)) := fun b'' hb'' ↦
        AnalyticAt.comp (f := fun b : A ↦ (a', b))
          (hanG a' b'' (by linarith) (mem_ball_zero_iff.1 hb''))
          (AnalyticAt.prod analyticAt_const analyticAt_id)
      have h := norm_sub_le_of_ball_zero (by positivity) hfan (fun z hz ↦
        hstep₂ a' z (by linarith) (mem_ball_zero_iff.1 hz)) (x := b) (y := b') (by linarith)
        (by linarith)
      calc ‖G a' b - G a' b'‖ ≤ 2 * (M / (2 * ρ) * ‖a'‖) / (4 * ρ) * ‖b - b'‖ := h
        _ = M / (4 * ρ ^ 2) * (‖a'‖ * ‖b - b'‖) := by field_simp
    calc ‖G a b - G a' b'‖ ≤ ‖G a b - G a' b‖ + ‖G a' b - G a' b'‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add h₁ h₂
  set g : A → A := fun a ↦ localLog ℂ A (exp a * exp b) - a - b with hg
  have hgan : AnalyticOnNhd ℂ g (ball 0 (4 * ρ)) := fun a' ha' ↦ by
    have h := hanG a' b (mem_ball_zero_iff.1 ha') hb4
    exact AnalyticAt.comp (f := fun a : A ↦ (a, b)) h
      (AnalyticAt.prod analyticAt_id analyticAt_const)
  have hgM : ∀ z ∈ ball (0 : A) (4 * ρ), ‖g z‖ ≤ M / (2 * ρ) * ‖b‖ := fun z hz ↦
    hstep₁ z b (mem_ball_zero_iff.1 hz) (by linarith)
  have h := norm_sub_le_of_ball_zero (by positivity) hgan hgM (x := a) (y := 0)
    (by linarith) (by rw [norm_zero]; positivity)
  have hg0 : g 0 = 0 := by
    simp only [hg, exp_zero, one_mul, hlogexp b hb4, sub_zero, sub_self]
  rw [hg0, sub_zero, sub_zero] at h
  calc ‖g a‖ ≤ 2 * (M / (2 * ρ) * ‖b‖) / (4 * ρ) * ‖a‖ := h
    _ = M / (4 * ρ ^ 2) * ‖a‖ * ‖b‖ := by field_simp

variable (A) in
/-- **The local logarithm of a product of exponentials, to second order**: there are `ρ > 0` and
`C`, depending on `A` only, such that `‖log (exp a exp b) - a - b‖ ≤ C ‖a‖ ‖b‖` for
`‖a‖, ‖b‖ ≤ ρ`; moreover `exp a exp b` lies in a ball about `1` on which `log` is analytic and
inverse to `exp` (`exists_ball_localLog`). The Lipschitz form is
`exists_norm_localLog_exp_mul_exp_sub_sub_le`. -/
theorem exists_norm_localLog_exp_mul_exp_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∃ ρ₁ > 0,
    AnalyticOnNhd ℂ (localLog ℂ A) (ball 1 ρ₁) ∧
    ∀ a b : A, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      ‖exp a * exp b - 1‖ < ρ₁ ∧ exp (localLog ℂ A (exp a * exp b)) = exp a * exp b ∧
      ‖localLog ℂ A (exp a * exp b) - a - b‖ ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨ρ, hρ, C, hC, ρ₁, hρ₁, han, h⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  exact ⟨ρ, hρ, C, hC, ρ₁, hρ₁, han, fun a b ha hb ↦
    ⟨(h a b ha hb).1, (h a b ha hb).2.1, (h a b ha hb).2.2.1⟩⟩

end NormedSpace
