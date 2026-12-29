/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Schwarz

/-!
# The Schwarz bounds of a holomorphic map vanishing at the centre

YM3/YM3_main.tex @5d883a6, proof of Lemma I-10-97 (L6141–6155): for `Φ_⋆` holomorphic on the
complex ball of radius `r_*`, bounded by one there, with `Φ_⋆(0) = 0`: "The one-variable Schwarz
bound on each complex line, followed by the supremum over norm-one linear functionals, gives
`|Φ_⋆(a)(c)| ≤ s_a/r_*`. [...] summing from `q = 2` gives
`|φ(c) - (𝐐^lin_⋆ a)(c)| ≤ s_a²/(r_*(r_* - s_a)) ≤ 2 s_a² r_*^{-2}`."

* `Complex.norm_le_div_and_norm_sub_fderiv_le_of_mapsTo_ball`: for `Φ : V → E` complex
  differentiable on the ball of radius `r` about `0` of a complex normed space, with `‖Φ‖ ≤ 1`
  there and `Φ 0 = 0`: `‖Φ v‖ ≤ ‖v‖/r` and `‖Φ v - DΦ(0) v‖ ≤ 2 (‖v‖/r)²` on the ball. The first
  is Mathlib's Schwarz lemma between normed spaces (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`,
  which itself restricts to complex lines and takes norm-one functionals); the second is its
  second-order form (`Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO` at `n = 1`) applied
  to `Φ - DΦ(0)`, which is bounded by `1 + ‖DΦ(0)‖ r ≤ 2` and vanishes to second order. This gives
  the source's final bound `2 s_a² r_*^{-2}` on the whole ball (the one-variable coefficient bound
  with the intermediate `s²/(r(r - s))` is `Complex.norm_sub_sub_smul_deriv_le`).
-/

@[expose] public section

open Metric Set Filter Asymptotics
open scoped Topology

namespace Complex

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **The Schwarz bounds of I-10-97's proof** (YM3 L6141–6155): for `Φ` complex differentiable on
`ball 0 r`, `‖Φ‖ ≤ 1` there and `Φ 0 = 0`: `‖Φ v‖ ≤ ‖v‖/r` and
`‖Φ v - DΦ(0) v‖ ≤ 2 (‖v‖/r)²` for `‖v‖ < r`. -/
theorem norm_le_div_and_norm_sub_fderiv_le_of_mapsTo_ball {Φ : V → E} {r : ℝ}
    (hΦ : DifferentiableOn ℂ Φ (ball 0 r)) (hb : ∀ v ∈ ball (0 : V) r, ‖Φ v‖ ≤ 1)
    (h0 : Φ 0 = 0) {v : V} (hv : v ∈ ball (0 : V) r) :
    ‖Φ v‖ ≤ ‖v‖ / r ∧ ‖Φ v - fderiv ℂ Φ 0 v‖ ≤ 2 * (‖v‖ / r) ^ 2 := by
  have hr : 0 < r := nonempty_ball.mp ⟨_, hv⟩
  have hmaps : MapsTo Φ (ball 0 r) (closedBall (Φ 0) 1) := fun w hw ↦ by
    rw [h0, mem_closedBall_zero_iff]
    exact hb w hw
  -- the first-order Schwarz bound
  have h1 := dist_le_div_mul_dist_of_mapsTo_ball hΦ hmaps hv
  rw [h0, dist_zero_right, dist_zero_right, one_div, ← div_eq_inv_mul] at h1
  refine ⟨h1, ?_⟩
  -- the second-order bound for `g = Φ - DΦ(0)`
  have hD : ‖fderiv ℂ Φ 0‖ ≤ 1 / r := norm_fderiv_le_div_of_mapsTo_ball hΦ hmaps hr
  have hdiff0 : DifferentiableAt ℂ Φ 0 := hΦ.differentiableAt (ball_mem_nhds 0 hr)
  set g : V → E := fun w ↦ Φ w - fderiv ℂ Φ 0 w with hg
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hgd : DifferentiableOn ℂ g (ball 0 r) :=
    hΦ.sub (fderiv ℂ Φ 0).differentiable.differentiableOn
  have hgmaps : MapsTo g (ball 0 r) (closedBall (g 0) 2) := fun w hw ↦ by
    rw [hg0, mem_closedBall_zero_iff]
    have hw' : ‖w‖ < r := mem_ball_zero_iff.1 hw
    have hDw : ‖fderiv ℂ Φ 0 w‖ ≤ 1 := by
      refine ((fderiv ℂ Φ 0).le_opNorm w).trans ?_
      calc ‖fderiv ℂ Φ 0‖ * ‖w‖ ≤ 1 / r * r :=
            mul_le_mul hD hw'.le (norm_nonneg _) (by positivity)
        _ = 1 := by field_simp
    calc ‖Φ w - fderiv ℂ Φ 0 w‖ ≤ ‖Φ w‖ + ‖fderiv ℂ Φ 0 w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hb w hw) hDw
      _ = 2 := by norm_num
  have hlo : (g · - g 0) =o[𝓝 0] (fun w ↦ ‖w - 0‖ ^ 1) := by
    have h := hdiff0.hasFDerivAt.isLittleO
    simp only [pow_one]
    refine (h.congr_left fun w ↦ ?_).norm_right
    simp [hg, h0]
  have h2 := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) hgd hgmaps hlo hv
  rw [hg0, dist_zero_right, dist_zero_right] at h2
  exact h2
end Complex
