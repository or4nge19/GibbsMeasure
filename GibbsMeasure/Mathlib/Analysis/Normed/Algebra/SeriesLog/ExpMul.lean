/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Bounds
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogExp
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLog
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryTrace

/-!
# The series logarithm of a product of two small exponentials

`YM3/YM3_main.tex` @5d883a6, proof of lem:regular-local-inverse (L21340–21346): "Put
`Z = e^{iξA''} e^{iξA_0}`. If `α_0 + α_1 ≤ 1/8`, then `|Z - I| ≤ e^{ξ(|A''| + |A_0|)} - 1 ≤ 1/7`.
The series logarithm defines the traceless field `𝐀_κ = (iξ)^{-1} log Z`, and
`ξ_n |𝐀_κ| ≤ 2(α_0 + α_1)`."

* `NormedSpace.norm_seriesLog_exp_mul_exp_le`: in a complete normed `ℂ`-algebra, if
  `‖a‖ + ‖b‖ ≤ 1/8` then `‖e^a e^b - 1‖ ≤ 1/7`, `exp (log (e^a e^b)) = e^a e^b` and
  `‖log (e^a e^b)‖ ≤ 2 (‖a‖ + ‖b‖)` (`log` the series logarithm; the first bound is
  `NormedSpace.norm_exp_mul_exp_sub_one_le` with `e^s ≤ 1/(1 - s)`);
* `Matrix.trace_seriesLog_exp_mul_exp`: for traceless matrices `a, b` with `‖a‖ + ‖b‖ ≤ 1/8` and
  `n · 2 (‖a‖ + ‖b‖) < 2π` (`n` the rank) the logarithm is traceless.
-/

@[expose] public section

namespace NormedSpace

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- **The series logarithm of a product of two small exponentials** (YM3 L21340–21346): if
`‖a‖ + ‖b‖ ≤ 1/8`, then `‖e^a e^b - 1‖ ≤ 1/7`, the series logarithm inverts the exponential at
`e^a e^b`, and `‖log (e^a e^b)‖ ≤ 2 (‖a‖ + ‖b‖)`. -/
theorem norm_seriesLog_exp_mul_exp_le {a b : B} (h : ‖a‖ + ‖b‖ ≤ 1 / 8) :
    ‖exp a * exp b - 1‖ ≤ 1 / 7 ∧ exp (seriesLog ℂ (exp a * exp b)) = exp a * exp b ∧
      ‖seriesLog ℂ (exp a * exp b)‖ ≤ 2 * (‖a‖ + ‖b‖) := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  have hs0 : 0 ≤ ‖a‖ + ‖b‖ := add_nonneg (norm_nonneg a) (norm_nonneg b)
  have hlt : 0 < 1 - (‖a‖ + ‖b‖) := by linarith
  have he : Real.exp (‖a‖ + ‖b‖) ≤ 1 / (1 - (‖a‖ + ‖b‖)) := by
    have h1 := Real.add_one_le_exp (-(‖a‖ + ‖b‖))
    have h3 : Real.exp (‖a‖ + ‖b‖) * Real.exp (-(‖a‖ + ‖b‖)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [le_div_iff₀ hlt]
    nlinarith [Real.exp_pos (‖a‖ + ‖b‖), Real.exp_pos (-(‖a‖ + ‖b‖))]
  have hZ := norm_exp_mul_exp_sub_one_le a b
  have hq : 1 / (1 - (‖a‖ + ‖b‖)) - 1 = (‖a‖ + ‖b‖) / (1 - (‖a‖ + ‖b‖)) := by
    field_simp
    ring
  have hδ : ‖exp a * exp b - 1‖ ≤ (‖a‖ + ‖b‖) / (1 - (‖a‖ + ‖b‖)) := by linarith
  have h17 : (‖a‖ + ‖b‖) / (1 - (‖a‖ + ‖b‖)) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ hlt (by norm_num)]
    linarith
  have hδ7 := hδ.trans h17
  have hδ1 : ‖exp a * exp b - 1‖ < 1 := hδ7.trans_lt (by norm_num)
  refine ⟨hδ7, exp_seriesLog hδ1, (norm_seriesLog_le (𝕂 := ℂ) hδ1).trans ?_⟩
  have hδ0 : 0 ≤ ‖exp a * exp b - 1‖ := norm_nonneg _
  have h1δ : 0 < 1 - ‖exp a * exp b - 1‖ := by linarith
  rw [div_le_iff₀ h1δ]
  have hm : ‖exp a * exp b - 1‖ * (1 - (‖a‖ + ‖b‖)) ≤ ‖a‖ + ‖b‖ := by
    rwa [le_div_iff₀ hlt] at hδ
  nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 / 3 - ‖exp a * exp b - 1‖)]

end NormedSpace

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The logarithm of a product of two small traceless exponentials is traceless**: for
`a, b ∈ 𝔰𝔩(n, ℂ)` with `‖a‖ + ‖b‖ ≤ 1/8` and `n · 2 (‖a‖ + ‖b‖) < 2π`,
`tr log (e^a e^b) = 0` (`det (e^a e^b) = 1` and `‖log (e^a e^b)‖ ≤ 2 (‖a‖ + ‖b‖)`). -/
theorem trace_seriesLog_exp_mul_exp {a b : Matrix n n ℂ} (ha : a.trace = 0) (hb : b.trace = 0)
    (h : ‖a‖ + ‖b‖ ≤ 1 / 8)
    (hn : (Fintype.card n : ℝ) * (2 * (‖a‖ + ‖b‖)) < 2 * Real.pi) :
    (NormedSpace.seriesLog ℂ (NormedSpace.exp a * NormedSpace.exp b)).trace = 0 := by
  obtain ⟨-, hexp, hW⟩ := NormedSpace.norm_seriesLog_exp_mul_exp_le h
  have hY : Complex.I • -(Complex.I •
      NormedSpace.seriesLog ℂ (NormedSpace.exp a * NormedSpace.exp b)) =
        NormedSpace.seriesLog ℂ (NormedSpace.exp a * NormedSpace.exp b) := by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have h1 : (NormedSpace.exp (Complex.I • -(Complex.I •
      NormedSpace.seriesLog ℂ (NormedSpace.exp a * NormedSpace.exp b)))).det = 1 := by
    rw [hY, hexp, det_mul, det_exp, det_exp, ha, hb, ← Complex.exp_eq_exp_ℂ, Complex.exp_zero,
      mul_one]
  have hnorm : ‖-(Complex.I • NormedSpace.seriesLog ℂ (NormedSpace.exp a * NormedSpace.exp b))‖ =
      ‖NormedSpace.seriesLog ℂ (NormedSpace.exp a * NormedSpace.exp b)‖ := by
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  have h2 := trace_eq_zero_of_det_exp_eq_one h1 (by
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)).trans_lt hn)
  rw [trace_neg, trace_smul, smul_eq_mul, neg_eq_zero, mul_eq_zero] at h2
  exact h2.resolve_left Complex.I_ne_zero

end Matrix
