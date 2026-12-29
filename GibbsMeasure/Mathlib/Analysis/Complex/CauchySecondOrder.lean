/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The second-order Cauchy estimate on a disc

YM3/YM3_main.tex @5d883a6, proof of Lemma I-10-97 (L6145–6155): "The Cauchy coefficient formula
on the same lines bounds the terms of degree `q` by `(s_a/r_*)^q` [...] summing from `q = 2`
gives `|φ(c) - (𝐐^lin_⋆ a)(c)| ≤ s_a²/(r_*(r_* - s_a))`." For a vector-valued map on a complex
disc:

* `Complex.norm_sub_sub_smul_deriv_le`: if `f : ℂ → E` is complex differentiable on the closed
  disc of radius `r > 0` about `0` and `‖f‖ ≤ M` on its boundary circle, then for `‖z‖ < r`,
  `‖f z - f 0 - z • f′(0)‖ ≤ M (‖z‖/r)² / (1 - ‖z‖/r)`: the Cauchy coefficients
  (`cauchyPowerSeries`) are bounded by `M r^{-n}` (`norm_cauchyPowerSeries_le`), the terms of
  degree `0` and `1` are `f 0` and `z • f′(0)`, and the remaining terms sum to at most
  `M ∑_{n ≥ 2} (‖z‖/r)^n`.
-/

@[expose] public section

open Metric

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **The second-order Cauchy estimate** (YM3 proof of I-10-97, L6145–6155): for `f` complex
differentiable on the closed disc of radius `r > 0` about `0`, bounded by `M` on its boundary,
and `‖z‖ < r`: `‖f z - f 0 - z • f′(0)‖ ≤ M (‖z‖/r)² / (1 - ‖z‖/r)`. -/
theorem norm_sub_sub_smul_deriv_le {f : ℂ → E} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ < r) :
    ‖f z - f 0 - z • deriv f 0‖ ≤ M * (‖z‖ / r) ^ 2 / (1 - ‖z‖ / r) := by
  set R : NNReal := ⟨r, hr.le⟩ with hR
  have hRr : (R : ℝ) = r := rfl
  have hp := hf.hasFPowerSeriesOnBall (R := R) (by rw [← NNReal.coe_pos, hRr]; exact hr)
  set p := cauchyPowerSeries f 0 R with hp_def
  have hzR : z ∈ Metric.eball (0 : ℂ) R := by
    rw [mem_eball_zero_iff]
    have h : (‖z‖₊ : NNReal) < R := by
      rw [← NNReal.coe_lt_coe, coe_nnNorm, hRr]
      exact hz
    simpa [eNorm] using h
  have hsum := hp.hasSum hzR
  simp only [zero_add] at hsum
  have hterm (n : ℕ) : (p n fun _ ↦ z) = z ^ n • p.coeff n :=
    p.apply_eq_pow_smul_coeff
  have hc0 : p.coeff 0 = f 0 := by
    rw [FormalMultilinearSeries.coeff]
    exact hp.hasFPowerSeriesAt.coeff_zero _
  have hc1 : p.coeff 1 = deriv f 0 := (hp.hasFPowerSeriesAt.deriv).symm
  -- the Cauchy coefficients are bounded by `M r^{-n}`
  have hM0 : 0 ≤ M := by
    have h := hM (r : ℂ) (by simp [abs_of_pos hr])
    exact (norm_nonneg _).trans h
  have hint : ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 r θ)‖ ≤ 2 * Real.pi * M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * Real.pi) (C := M) (f := fun θ ↦ ‖f (circleMap 0 r θ)‖)
      (fun θ _ ↦ by
        rw [norm_norm]
        exact hM _ (circleMap_mem_sphere 0 hr.le θ))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at h
    linarith [le_abs_self (∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 r θ)‖)]
  have hcoeff (n : ℕ) : ‖p.coeff n‖ ≤ M * r⁻¹ ^ n := by
    rw [← p.norm_apply_eq_norm_coef]
    refine (norm_cauchyPowerSeries_le f 0 R n).trans ?_
    rw [hRr, abs_of_pos hr]
    have h2 : (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 r θ)‖ ≤ M := by
      rw [inv_mul_le_iff₀ Real.two_pi_pos]
      exact hint
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  -- the tail of the series
  have htail := (hasSum_nat_add_iff' 2).2 hsum
  have hfirst : ∑ i ∈ Finset.range 2, (p i fun _ ↦ z) = f 0 + z • deriv f 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hterm, pow_zero,
      one_smul, pow_one, hc0, hc1]
  rw [hfirst, ← sub_sub] at htail
  set q : ℝ := ‖z‖ / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hr).2 hz
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * q ^ 2)
  rw [div_eq_mul_inv]
  refine htail.norm_le_of_bounded hg fun n ↦ ?_
  rw [hterm, norm_smul, norm_pow]
  calc ‖z‖ ^ (n + 2) * ‖p.coeff (n + 2)‖ ≤ ‖z‖ ^ (n + 2) * (M * r⁻¹ ^ (n + 2)) :=
        mul_le_mul_of_nonneg_left (hcoeff _) (by positivity)
    _ = M * q ^ 2 * q ^ n := by
        rw [hq, div_eq_mul_inv]
        ring

end Complex
