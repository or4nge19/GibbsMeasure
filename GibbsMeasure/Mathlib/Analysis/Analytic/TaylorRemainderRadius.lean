/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.TaylorRemainder

/-!
# Cauchy remainders at the open-ball radius

Passing to the limit in the interior-radius estimate gives the bound at the original
radius, without boundary regularity. On the closed half-ball its geometric denominator
is at most two. Both estimates hold at every order on complex normed spaces.
-/

@[expose] public section

open Metric Nat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The Cauchy remainder bound at the radius of the open ball itself. No continuity
on the boundary is required: take the limit of the interior-radius estimates. -/
theorem norm_sub_sum_iteratedFDeriv_le_of_ball_radius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → F} {R M : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) {x : E} (hx : ‖x‖ < R) (N : ℕ) :
    ‖f x - ∑ n ∈ Finset.range N, (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ ↦ x)‖ ≤
      M * (‖x‖ / R) ^ N / (1 - ‖x‖ / R) := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  have hR0 : R ≠ 0 := hR.ne'
  have hden : 1 - ‖x‖ / R ≠ 0 := by
    have := (div_lt_one hR).2 hx
    linarith
  have hc : ContinuousAt (fun ρ : ℝ ↦ M * (‖x‖ / ρ) ^ N / (1 - ‖x‖ / ρ)) R := by
    fun_prop
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio R)))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hx] with ρ hρ hρx
  exact norm_sub_sum_iteratedFDeriv_le_of_ball hf hM hρ hρx.1 N

/-- On the closed half-ball the Taylor tail is bounded by twice its first geometric
term, including points of norm exactly `R / 2`. -/
theorem norm_sub_sum_iteratedFDeriv_le_of_half_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → F} {R M : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) (hR : 0 < R)
    {x : E} (hx : ‖x‖ ≤ R / 2) (N : ℕ) :
    ‖f x - ∑ n ∈ Finset.range N, (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f 0 (fun _ ↦ x)‖ ≤
      2 * M * (‖x‖ / R) ^ N := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (mem_ball_self hR))
  have hq : ‖x‖ / R ≤ 1 / 2 := (div_le_iff₀ hR).2 (by linarith)
  have hq0 : 0 ≤ ‖x‖ / R := div_nonneg (norm_nonneg _) hR.le
  have hden : 0 < 1 - ‖x‖ / R := by linarith
  apply (norm_sub_sum_iteratedFDeriv_le_of_ball_radius hf hM (by linarith) N).trans
  apply (div_le_iff₀ hden).2
  nlinarith [mul_nonneg (show 0 ≤ M * (‖x‖ / R) ^ N by positivity)
    (show 0 ≤ 1 / 2 - ‖x‖ / R by linarith)]
