/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The third-order Taylor bound of a function of one real variable analytic at a point

`AnalyticAt.exists_norm_sub_taylor_two_le_cube`: a function `f : ℝ → F` analytic at `0` satisfies
`‖f s - f 0 - s f′(0) - (s² / 2) f″(0)‖ ≤ C |s|³` on an interval about `0`, with `C ≥ 0`. From the
power series of `f` at `0` (`HasFPowerSeriesAt.isBigO_sub_partialSum_pow` at order `3`): its
partial sum of order `3` is `f 0 + s f′(0) + (s² / 2) f″(0)` (`HasFPowerSeriesAt.coeff_zero`,
`HasFPowerSeriesAt.deriv`, and `HasFPowerSeriesOnBall.factorial_smul` for the second derivative).
No bound of `f` on a ball is assumed. The order-two companion on a normed space is
`AnalyticAt.exists_norm_sub_sub_fderiv_le_sq`.
-/

@[expose] public section

open Filter Topology Asymptotics

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F}

/-- **The third-order Taylor bound at a point of analyticity**: if `f : ℝ → F` is analytic at
`0`, there are `C ≥ 0` and `r > 0` with
`‖f s - f 0 - s f′(0) - (s² / 2) f″(0)‖ ≤ C |s|³` for `|s| < r`. -/
theorem AnalyticAt.exists_norm_sub_taylor_two_le_cube (hf : AnalyticAt ℝ f 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ s : ℝ, |s| < r →
      ‖f s - f 0 - s • deriv f 0 - (s ^ 2 / 2) • iteratedDeriv 2 f 0‖ ≤ C * |s| ^ 3 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨C, hC, hCb⟩ := (hp.isBigO_sub_partialSum_pow 3).exists_pos
  obtain ⟨ρ, hρ⟩ := id hp
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hCb.bound
  refine ⟨C, r, hC.le, hr, fun s hs ↦ ?_⟩
  have h := hrb (by rwa [dist_zero_right, Real.norm_eq_abs] : dist s 0 < r)
  have h2 : iteratedDeriv 2 f 0 = (2 : ℝ) • p.coeff 2 := by
    have e := hρ.factorial_smul 1 2
    rw [iteratedDeriv_eq_iteratedFDeriv, ← e, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      one_pow, one_smul, Nat.factorial_two]
    rw [two_nsmul, two_smul]
  have hs3 : p.partialSum 3 s = f 0 + s • deriv f 0 + (s ^ 2 / 2) • iteratedDeriv 2 f 0 := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [hp.coeff_zero, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, hp.deriv, h2, smul_smul, pow_one]
    congr 2
    ring
  simp only [zero_add, hs3, Real.norm_eq_abs, abs_pow, abs_abs] at h
  rwa [← sub_sub, ← sub_sub] at h

/-- info:
'AnalyticAt.exists_norm_sub_taylor_two_le_cube' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticAt.exists_norm_sub_taylor_two_le_cube
