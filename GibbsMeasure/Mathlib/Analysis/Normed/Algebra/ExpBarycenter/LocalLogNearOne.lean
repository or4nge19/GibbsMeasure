/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter

/-!
# The local logarithm is `(1 + ε)`-Lipschitz at `1`

In a complete normed algebra over `𝕂 = ℝ` or `ℂ`, for every `ε > 0` there is `δ > 0` such that
the analytic local logarithm (`NormedSpace.localLog`) inverts `exp` on the ball of radius `δ`
about `1` and `‖log a‖ ≤ (1 + ε) ‖a - 1‖` there
(`NormedSpace.exists_ball_norm_localLog_le_one_add`). This is the derivative `log′(1) = id` of
`NormedSpace.localLog_spec`: the constant `1 + ε` needs no identification of `localLog` with the
logarithm series (the radius `δ` is not explicit either way, `localLog` being the local inverse
of the inverse function theorem).

It gives the explicit constants of T. Bałaban, CMP 99 (1985), 75, (1.37), `|B| < 2 d L α₁`
(`LatticeGauge.LargeField.exists_norm_chartCoarseData_le`).
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

variable (𝕂 A) in
/-- **The local logarithm is `(1 + ε)`-Lipschitz at `1`, for every `ε > 0`**: there is `δ > 0`
with `exp (log a) = a` and `‖log a‖ ≤ (1 + ε) ‖a - 1‖` for `‖a - 1‖ < δ`. -/
theorem exists_ball_norm_localLog_le_one_add {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : A, ‖a - 1‖ < δ →
      exp (localLog 𝕂 A a) = a ∧ ‖localLog 𝕂 A a‖ ≤ (1 + ε) * ‖a - 1‖ := by
  obtain ⟨-, h0, hd, -, hexp⟩ := localLog_spec 𝕂 A
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hd.isLittleO.def hε).and hexp)
  refine ⟨δ, hδ, fun a ha ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hball a (by rwa [Metric.mem_ball, dist_eq_norm])
  refine ⟨h2, ?_⟩
  rw [h0, sub_zero, ContinuousLinearMap.id_apply] at h1
  calc ‖localLog 𝕂 A a‖ = ‖(localLog 𝕂 A a - (a - 1)) + (a - 1)‖ := by rw [sub_add_cancel]
    _ ≤ ε * ‖a - 1‖ + ‖a - 1‖ := (norm_add_le _ _).trans (add_le_add_left h1 _)
    _ = (1 + ε) * ‖a - 1‖ := by ring

end NormedSpace
