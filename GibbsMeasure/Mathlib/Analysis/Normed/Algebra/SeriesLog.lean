/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The logarithmic series in a normed algebra

The logarithm near the identity of a normed algebra `𝔸` over `𝕂 = ℝ` or `ℂ`, by its power series
`log a = ∑_{r ≥ 1} (-1)^{r-1} / r • (a - 1)^r` (the series used near the identity in
`YM3/YM3_main.tex` @5d883a6, L882–886, `|X - 1| < 1`):

* `NormedSpace.seriesLog 𝕂 a`: the sum of the scalar power series
  `FormalMultilinearSeries.ofScalars 𝔸 (fun n ↦ (-1)^(n+1) / n)` at `a - 1`
  (`FormalMultilinearSeries.ofScalarsSum`; the value `0` where the series does not converge, a
  value no statement on the ball reads);
* `NormedSpace.one_le_radius_seriesLog`: the radius of the series is at least `1`, so it
  converges on the ball `‖a - 1‖ < 1` (`NormedSpace.hasSum_seriesLog`);
* `NormedSpace.analyticOnNhd_seriesLog`: in a complete algebra the logarithm is analytic on the
  ball `‖a - 1‖ < 1`;
* `NormedSpace.seriesLog_one`: `log 1 = 0`;
* `NormedSpace.seriesLog_units_conj`: `log (u a u⁻¹) = u (log a) u⁻¹` for every unit `u`.

The inverse identities are proved in the files built on this one: `exp (log a) = a` on the ball
`‖a - 1‖ < 1` of every complex Banach algebra is `NormedSpace.exp_seriesLog`
(`GibbsMeasure/Mathlib/Analysis/Normed/Algebra/SeriesLogExp.lean`; over `ℝ`,
`NormedSpace.exp_seriesLog_real` in `…/Normed/Algebra/SeriesLog/Exp.lean`); `log (exp x) = x` for
`‖x‖ < log 2` is `NormedSpace.seriesLog_exp` (`…/Normed/Algebra/SeriesLog/Exp.lean`); the agreement
with the argument of a unitary near `1` (YM3 L889–890, "These logarithms agree on their common
domain") is `Unitary.seriesLog_coe_eq_I_smul_argSelfAdjoint`, `log u = i arg u` for
`‖u - 1‖ ≤ 2/5` (`…/Normed/Algebra/ExpBarycenter/SeriesMeanSL.lean`).
-/

@[expose] public section

open Filter Topology FormalMultilinearSeries

namespace NormedSpace

variable (𝕂 : Type*) {𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- **The logarithmic series** `log a = ∑_{r ≥ 1} (-1)^{r-1} / r • (a - 1)^r` (YM3 L882–886): the
sum of the scalar power series with coefficients `(-1)^(n+1) / n` (`0` at `n = 0`) at `a - 1`. It
converges on the ball `‖a - 1‖ < 1` (`hasSum_seriesLog`). -/
noncomputable def seriesLog (a : 𝔸) : 𝔸 :=
  ofScalarsSum (E := 𝔸) (fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂)) (a - 1)

theorem seriesLog_eq_tsum (a : 𝔸) :
    seriesLog 𝕂 a = ∑' n : ℕ, ((-1) ^ (n + 1) / n : 𝕂) • (a - 1) ^ n :=
  ofScalars_sum_eq _ _

/-- `log 1 = 0`. -/
@[simp]
theorem seriesLog_one : seriesLog 𝕂 (1 : 𝔸) = 0 := by
  simp [seriesLog]

/-- The ratio of consecutive coefficients of the logarithmic series is `n / (n + 1)`. -/
theorem norm_logCoeff_succ_div (n : ℕ) :
    ‖((-1) ^ (n.succ + 1) / (n.succ : ℕ) : 𝕂)‖ / ‖((-1) ^ (n + 1) / n : 𝕂)‖ =
      (n : ℝ) / (n + 1) := by
  simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast]
  rw [Nat.cast_succ, div_div_eq_mul_div]
  ring

/-- **The radius of the logarithmic series is at least `1`** (ratio test: the consecutive
coefficients have ratio `n / (n + 1) → 1`). -/
theorem one_le_radius_seriesLog :
    1 ≤ (ofScalars 𝔸 fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂)).radius := by
  have h := inv_le_ofScalars_radius_of_tendsto 𝔸 (fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂))
    (r := 1) (by
      simp only [norm_logCoeff_succ_div, NNReal.coe_one]
      exact tendsto_natCast_div_add_atTop (1 : ℝ))
  simpa using h

/-- **The logarithmic series converges on the ball** `‖a - 1‖ < 1`. -/
theorem hasSum_seriesLog [CompleteSpace 𝔸] {a : 𝔸} (ha : ‖a - 1‖ < 1) :
    HasSum (fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂) • (a - 1) ^ n) (seriesLog 𝕂 a) := by
  set p := ofScalars 𝔸 fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂)
  have hr : 0 < p.radius := zero_lt_one.trans_le (one_le_radius_seriesLog 𝕂)
  have h1 : edist (a - 1) (0 : 𝔸) < 1 := by
    rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ha
  have hmem : a - 1 ∈ Metric.eball (0 : 𝔸) p.radius :=
    Metric.mem_eball.2 (h1.trans_le (one_le_radius_seriesLog 𝕂))
  have h := (p.hasFPowerSeriesOnBall hr).hasSum (y := a - 1) hmem
  simp only [zero_add] at h
  have hp : ∀ n, p n (fun _ ↦ a - 1) = ((-1) ^ (n + 1) / n : 𝕂) • (a - 1) ^ n :=
    fun n ↦ ofScalars_apply_eq _ _ n
  simp only [hp] at h
  exact h

/-- **The logarithmic series is analytic on the ball** `‖a - 1‖ < 1` of a complete algebra. -/
theorem analyticOnNhd_seriesLog [CompleteSpace 𝔸] :
    AnalyticOnNhd 𝕂 (seriesLog 𝕂 (𝔸 := 𝔸)) (Metric.ball 1 1) := by
  intro a ha
  set p := ofScalars 𝔸 fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂)
  have hr : 0 < p.radius := zero_lt_one.trans_le (one_le_radius_seriesLog 𝕂)
  have h1 : edist (a - 1) (0 : 𝔸) < 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at ha
    rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ha
  have hmem : a - 1 ∈ Metric.eball (0 : 𝔸) p.radius :=
    Metric.mem_eball.2 (h1.trans_le (one_le_radius_seriesLog 𝕂))
  have h₁ : AnalyticAt 𝕂 p.sum (a - 1) := (p.hasFPowerSeriesOnBall hr).analyticAt_of_mem hmem
  have h₂ : AnalyticAt 𝕂 (fun b : 𝔸 ↦ b - 1) a := analyticAt_id.sub analyticAt_const
  exact AnalyticAt.comp (g := p.sum) (f := fun b : 𝔸 ↦ b - 1) h₁ h₂

/-- **The logarithm is covariant under conjugation by units**: `log (u a u⁻¹) = u (log a) u⁻¹`
(on and off the ball: the conjugated series converges iff the series does). -/
theorem seriesLog_units_conj (u : 𝔸ˣ) (a : 𝔸) :
    seriesLog 𝕂 ((u : 𝔸) * a * ↑u⁻¹) = u * seriesLog 𝕂 a * ↑u⁻¹ := by
  have hsub : (u : 𝔸) * a * ↑u⁻¹ - 1 = u * (a - 1) * ↑u⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  have hpow (n : ℕ) : ((u : 𝔸) * (a - 1) * ↑u⁻¹) ^ n = u * (a - 1) ^ n * ↑u⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → 𝔸, f = fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂) • (a - 1) ^ n :=
    ⟨_, rfl⟩
  have hf : (fun n : ℕ ↦ ((-1) ^ (n + 1) / n : 𝕂) • ((u : 𝔸) * a * ↑u⁻¹ - 1) ^ n) =
      fun n ↦ u * f n * ↑u⁻¹ := by
    funext n
    simp only [hfdef]
    rw [hsub, hpow, mul_smul_comm, smul_mul_assoc]
  rw [seriesLog_eq_tsum, seriesLog_eq_tsum, hf, ← hfdef]
  by_cases hs : Summable f
  · rw [(hs.mul_left (u : 𝔸)).tsum_mul_right, hs.tsum_mul_left]
  · have hs' : ¬ Summable fun n ↦ (u : 𝔸) * f n * ↑u⁻¹ := fun h ↦ hs <| by
      have h' := (h.mul_left (↑u⁻¹ : 𝔸)).mul_right (u : 𝔸)
      simpa only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using h'
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', mul_zero, zero_mul]

end NormedSpace
