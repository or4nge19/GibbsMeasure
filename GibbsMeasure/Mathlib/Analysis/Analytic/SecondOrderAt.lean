/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The second-order Taylor bound of a map analytic at a point

`AnalyticAt.exists_norm_sub_sub_fderiv_le_sq`: a map `f` analytic at `0` satisfies
`‖f y - f 0 - f′(0) y‖ ≤ C ‖y‖²` on a ball about `0`, with `C ≥ 0`. From the power series of `f`
at `0` (`HasFPowerSeriesAt.isBigO_sub_partialSum_pow` at order `2`): its partial sum of order `2`
is `f 0 + f′(0) y` (`HasFPowerSeriesAt.coeff_zero`, `HasFPowerSeriesAt.fderiv_eq`). No bound of
`f` on a ball is assumed (compare `norm_sub_sub_fderiv_zero_le`, which takes one and gives the
constant `8 M / R²`).
-/

@[expose] public section

open Filter Topology Asymptotics

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}

/-- **The second-order Taylor bound at a point of analyticity**: if `f` is analytic at `0`, there
are `C ≥ 0` and `r > 0` with `‖f y - f 0 - f′(0) y‖ ≤ C ‖y‖²` for `‖y‖ < r`. -/
theorem AnalyticAt.exists_norm_sub_sub_fderiv_le_sq (hf : AnalyticAt 𝕜 f 0) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧
      ∀ y : E, ‖y‖ < r → ‖f y - f 0 - fderiv 𝕜 f 0 y‖ ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨C, hC, hCb⟩ := (hp.isBigO_sub_partialSum_pow 2).exists_pos
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hCb.bound
  refine ⟨C, r, hC.le, hr, fun y hy ↦ ?_⟩
  have h := hrb (by rwa [dist_zero_right] : dist y 0 < r)
  have hs : p.partialSum 2 y = f 0 + fderiv 𝕜 f 0 y := by
    rw [hp.fderiv_eq, continuousMultilinearCurryFin1_apply, Fin.snoc_zero]
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    rw [hp.coeff_zero]
  simp only [zero_add, hs, norm_pow, norm_norm] at h
  rwa [← sub_sub] at h
