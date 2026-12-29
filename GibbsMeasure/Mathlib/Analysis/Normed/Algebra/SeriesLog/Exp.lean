/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Bounds
public import Mathlib.Analysis.Analytic.Uniqueness
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.DuhamelFormula
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The exponential of the logarithmic series

The logarithmic series inverts the exponential on its full convergence ball.
This supplies the inverse identity used in YM3/YM3_main.tex @5d883a6,
I-3-15 (L1407–1413, proof L1454–1470), on the existing Banach algebra.
-/

@[expose] public section

open Finset Metric Set Filter Topology

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Differentiating the logarithmic series along a single element gives the
resolvent times that element, on the full convergence disc. -/
theorem hasDerivAt_seriesLog_one_add_smul (E : A) {R t : ℝ}
    (hR : 0 < R) (hRE : R * ‖E‖ < 1) (ht : ‖t‖ < R) :
    HasDerivAt (fun u : ℝ ↦ seriesLog ℝ (1 + u • E))
      (Ring.inverse (1 + t • E) * E) t := by
  let g : ℕ → ℝ → A := fun n u ↦ ((-1) ^ n / (n + 1) : ℝ) • (u ^ (n + 1) • E ^ (n + 1))
  let g' : ℕ → ℝ → A := fun n u ↦ ((-1) ^ n * u ^ n : ℝ) • E ^ (n + 1)
  have hg (n : ℕ) (u : ℝ) : HasDerivAt (g n) (g' n u) u := by
    have h := ((hasDerivAt_pow (n + 1) u).const_mul
      ((-1) ^ n / (n + 1) : ℝ)).smul_const
      (E ^ (n + 1))
    convert h using 1
    · funext v
      simp only [g, smul_smul]
    · simp only [g', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp
  have hu : Summable (fun n : ℕ ↦ ‖E‖ * (R * ‖E‖) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hRE).mul_left ‖E‖
  have hg' (n : ℕ) (u : ℝ) (hu : u ∈ ball 0 R) :
      ‖g' n u‖ ≤ ‖E‖ * (R * ‖E‖) ^ n := by
    have huR : ‖u‖ ≤ R := (mem_ball_zero_iff.1 hu).le
    simp only [g', norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖u‖ ^ n * ‖E ^ (n + 1)‖ ≤ R ^ n * ‖E‖ ^ (n + 1) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) huR n)
          (norm_pow_le' E (by omega)) (norm_nonneg _) (by positivity)
      _ = ‖E‖ * (R * ‖E‖) ^ n := by rw [mul_pow, pow_succ]; ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball _ _).isPreconnected
    (fun n u _ ↦ hg n u) hg' (y₀ := 0) (mem_ball_self hR)
    (by simp [g])
    (mem_ball_zero_iff.2 ht)
  have hsum (u : ℝ) (hu : ‖u‖ < R) : (∑' n, g n u) = seriesLog ℝ (1 + u • E) := by
    have hnorm : ‖u • E‖ < 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)).trans_lt hRE
    have hs := (hasSum_nat_add_iff' 1).2 (hasSum_seriesLog ℝ
      (a := 1 + u • E) (by simpa using hnorm))
    simp only [sum_range_one, pow_zero, Nat.cast_zero, div_zero, zero_smul, sub_zero,
      add_sub_cancel_left] at hs
    apply HasSum.tsum_eq
    convert hs using 1
    funext n
    simp only [g, smul_pow, smul_smul]
    congr 1
    have hp : (-1 : ℝ) ^ (n + 1 + 1) = (-1) ^ n := by rw [pow_succ, pow_succ]; ring
    rw [hp]
    push_cast
    rfl
  have hnorm : ‖-(t • E)‖ < 1 := by
    rw [norm_neg, norm_smul]
    exact (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)).trans_lt hRE
  have hs := (hasSum_geom_series_inverse (-(t • E)) hnorm).mul_right E
  simp only [sub_neg_eq_add] at hs
  have hder : (∑' n, g' n t) = Ring.inverse (1 + t • E) * E := by
    rw [← hs.tsum_eq]
    apply tsum_congr
    intro n
    rw [← neg_smul, smul_pow, smul_mul_assoc, ← pow_succ]
    change ((-1 : ℝ) ^ n * t ^ n) • E ^ (n + 1) = (-t) ^ n • E ^ (n + 1)
    rw [neg_pow t n]
  rw [hder] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ht)] with u hu
  exact (hsum u (mem_ball_zero_iff.1 hu)).symm

/-- The exponential of the real logarithmic series is its argument throughout the
convergence ball (YM3 I-3-15). -/
theorem exp_seriesLog_real [NormOneClass A] {a : A} (ha : ‖a - 1‖ < 1) :
    exp (seriesLog ℝ a) = a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let E := a - 1
  let R := 2 / (1 + ‖E‖)
  have hden : 0 < 1 + ‖E‖ := by positivity
  have hR₁ : 1 < R := (lt_div_iff₀ hden).2 (by dsimp [E]; linarith)
  have hRE : R * ‖E‖ < 1 := by
    rw [show R * ‖E‖ = 2 * ‖E‖ / (1 + ‖E‖) by dsimp [R]; ring]
    exact (div_lt_one hden).2 (by dsimp [E]; linarith)
  let g : ℝ → A := fun t ↦ seriesLog ℝ (1 + t • E)
  let f : ℝ → A := fun t ↦ exp (-(g t)) * (1 + t • E)
  have hf (t : ℝ) (ht : t ∈ ball 0 R) : HasDerivAt f 0 t := by
    have htR := mem_ball_zero_iff.1 ht
    have hd := hasDerivAt_seriesLog_one_add_smul E (zero_lt_one.trans hR₁) hRE htR
    have hnorm : ‖-(t • E)‖ < 1 := by
      rw [norm_neg, norm_smul]
      exact (mul_le_mul_of_nonneg_right htR.le (norm_nonneg _)).trans_lt hRE
    let u : Aˣ := Units.oneSub (-(t • E)) hnorm
    have hu : (u : A) = 1 + t • E := by simp [u, Units.oneSub]
    have hCu : Commute (g t) E := by
      dsimp [g]
      rw [seriesLog_eq_tsum]
      apply Commute.tsum_left
      intro n
      simp only [add_sub_cancel_left]
      exact (((Commute.refl E).smul_left t).pow_left n).smul_left _
    have hCr : Commute (g t) (u : A) := by
      rw [hu]
      exact (Commute.one_right _).add_right (hCu.smul_right t)
    have hC : Commute (g t) (Ring.inverse (1 + t • E) * E) := by
      rw [← hu, Ring.inverse_unit]
      exact hCr.units_inv_right.mul_right hCu
    have hde := (hasFDerivAt_exp_expDeriv (-(g t))).comp_hasDerivAt t hd.neg
    rw [expDeriv_apply_of_commute hC.neg_left.neg_right] at hde
    have hdr : HasDerivAt (fun v : ℝ ↦ 1 + v • E) E t :=
      by simpa using ((hasDerivAt_id t).smul_const E).const_add 1
    have hc : (Ring.inverse (1 + t • E) * E) * (1 + t • E) = E := by
      have hEr : Commute E (u : A) := by
        rw [hu]
        exact (Commute.one_right _).add_right ((Commute.refl E).smul_right t)
      rw [← hu, Ring.inverse_unit, mul_assoc, hEr.eq, ← mul_assoc, Units.inv_mul, one_mul]
    have hh := hde.mul hdr
    convert hh using 1
    · rfl
    · change 0 = exp (-(g t)) * -(Ring.inverse (1 + t • E) * E) * (1 + t • E) +
        exp (-(g t)) * E
      rw [mul_neg, neg_mul, mul_assoc, hc]
      abel
  have hconst : f 1 = f 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball _ _).isPreconnected (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hf t ht).deriv) (mem_ball_zero_iff.2 (by simpa using hR₁))
    (mem_ball_self (zero_lt_one.trans hR₁))
  have heq : exp (-(seriesLog ℝ a)) * a = 1 := by
    simpa [f, g, E] using hconst
  have hmul := congrArg (fun b ↦ exp (seriesLog ℝ a) * b) heq
  rw [← mul_assoc, ← exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel, exp_zero, one_mul, mul_one] at hmul
  exact hmul.symm

omit [CompleteSpace A] in
/-- The logarithmic series is independent of a scalar extension. -/
theorem seriesLog_restrictScalars {𝕂 : Type*} [RCLike 𝕂] [NormedAlgebra 𝕂 A]
    [IsScalarTower ℝ 𝕂 A] (a : A) : seriesLog 𝕂 a = seriesLog ℝ a := by
  rw [seriesLog_eq_tsum, seriesLog_eq_tsum]
  apply tsum_congr
  intro n
  have hc : algebraMap ℝ 𝕂 ((-1) ^ (n + 1) / n : ℝ) = (-1) ^ (n + 1) / n := by simp
  rw [← hc, IsScalarTower.algebraMap_smul]

/-- The logarithmic series inverts the exponential for `‖x‖ < log 2`
(YM3 I-3-15). -/
theorem seriesLog_exp {𝕂 : Type*} [RCLike 𝕂] [NormedAlgebra 𝕂 A]
    [IsScalarTower ℝ 𝕂 A] [NormOneClass A] {x : A} (hx : ‖x‖ < Real.log 2) :
    seriesLog 𝕂 (exp x) = x := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hnorm {a : A} (ha : ‖a‖ < Real.log 2) : ‖exp a - 1‖ < 1 := by
    apply (norm_exp_sub_one_le a).trans_lt
    have hh := Real.exp_lt_exp.2 ha
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
    linarith
  have han : AnalyticOnNhd 𝕂 (fun a : A ↦ seriesLog 𝕂 (exp a)) (ball 0 (Real.log 2)) := by
    intro a ha
    apply (analyticOnNhd_seriesLog 𝕂 (exp a) (mem_ball.2 ?_)).comp
      (exp_analytic (𝕂 := 𝕂) a)
    rw [dist_eq_norm]
    exact hnorm (mem_ball_zero_iff.1 ha)
  have heq : (fun a : A ↦ seriesLog 𝕂 (exp a)) =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0 : A) (by norm_num : (0 : ℝ) < 1 / 16)] with a ha
    have ha' : ‖a‖ ≤ 1 / 16 := (mem_ball_zero_iff.1 ha).le
    have he : ‖exp a - 1‖ ≤ 1 / 8 := by
      exact (norm_exp_sub_one_le_two_mul (ha'.trans (by norm_num))).trans (by linarith)
    have hl : ‖seriesLog 𝕂 (exp a)‖ ≤ 1 / 7 := by
      apply (norm_seriesLog_le (he.trans_lt (by norm_num))).trans
      exact (div_le_iff₀ (by linarith)).2 (by linarith)
    have hi := norm_sub_le_two_mul_norm_exp_sub_exp (a := a) (b := seriesLog 𝕂 (exp a))
      (ha'.trans (by norm_num)) (hl.trans (by norm_num))
    have hexp : exp (seriesLog 𝕂 (exp a)) = exp a := by
      rw [seriesLog_restrictScalars]
      exact exp_seriesLog_real (he.trans_lt (by norm_num))
    rw [hexp, sub_self, norm_zero, mul_zero] at hi
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hi (norm_nonneg _)))
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    (convex_ball _ _).isPreconnected (mem_ball_self (Real.log_pos (by norm_num))) heq
    (mem_ball_zero_iff.2 hx)

end NormedSpace
