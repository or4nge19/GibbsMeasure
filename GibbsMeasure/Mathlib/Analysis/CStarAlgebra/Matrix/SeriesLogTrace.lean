/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Exp
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Block
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SchurTriangulation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The trace of the logarithmic series of a matrix

For a complex square matrix `W` with `‖W - 1‖ < 1` in the `L²` operator norm, the logarithmic
series `log W = NormedSpace.seriesLog ℂ W` (`∑_{r ≥ 1} (-1)^{r-1} r⁻¹ (W - 1)^r`) has as trace a
logarithm of `det W`:

* `Matrix.seriesLog_one_add_apply_self_of_isUpperTriangular`: for an upper-triangular `T` with
  `‖T‖ < 1`, the diagonal entries of `log (1 + T)` are the principal logarithms `Log (1 + T i i)`;
* `Matrix.exists_trace_seriesLog_eq_sum_log`: by Schur triangulation of `W - 1`,
  `tr (log W) = ∑ Log (1 + d i)` and `det W = ∏ (1 + d i)` for some `d` with `‖d i‖ < 1`;
* `Matrix.exp_trace_seriesLog`: `exp (tr (log W)) = det W`;
* `Matrix.trace_seriesLog_eq_zero_of_det_eq_one`: if moreover `det W = 1` and `n` has at most
  three elements, `log W` is traceless (each `Log (1 + d i)` has argument in `(-π/2, π/2)`, so
  `|Im tr (log W)| < 2π`).

## Searches

Mathlib `d13f23b7` has the scalar series `Complex.hasSum_taylorSeries_log` and no logarithmic
series of matrices; the carrier has `NormedSpace.seriesLog` (no trace or determinant identity) and
the Lie trace formula `Matrix.det_exp` for the exponential.
-/

@[expose] public section

open NormedSpace Filter Topology
open Complex (log arg)
open scoped Matrix.Norms.L2Operator

namespace Matrix

section Ordered

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The diagonal of the logarithmic series of an upper-triangular matrix**: if `T` is upper
triangular with `‖T‖ < 1`, then `(log (1 + T)) i i = Log (1 + T i i)`. -/
theorem seriesLog_one_add_apply_self_of_isUpperTriangular {T : Matrix n n ℂ}
    (hT : T.IsUpperTriangular) (h : ‖T‖ < 1) (i : n) :
    seriesLog ℂ (1 + T) i i = log (1 + T i i) := by
  have hs := hasSum_seriesLog ℂ (a := 1 + T) (by simpa using h)
  simp only [add_sub_cancel_left] at hs
  have hd := Pi.hasSum.1 hs.matrix_diag i
  have hz : ‖T i i‖ < 1 := (norm_apply_le_l2_opNorm T i i).trans_lt h
  refine hd.unique ?_
  convert Complex.hasSum_taylorSeries_log hz using 1
  funext k
  simp only [diag_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← diag_apply (T ^ k), diag_pow_of_isUpperTriangular hT, Pi.pow_apply, diag_apply]
  ring

/-- **Schur form of the trace and the determinant** (ordered index): if `‖W - 1‖ < 1`, then
`tr (log W) = ∑ Log (1 + d i)` and `det W = ∏ (1 + d i)` for the diagonal `d` of a unitary
triangularisation of `W - 1`, with `‖d i‖ < 1`. -/
theorem exists_trace_seriesLog_eq_sum_log_of_linearOrder {W : Matrix n n ℂ}
    (hW : ‖W - 1‖ < 1) :
    ∃ d : n → ℂ, (∀ i, ‖d i‖ < 1) ∧ (seriesLog ℂ W).trace = ∑ i, log (1 + d i) ∧
      W.det = ∏ i, (1 + d i) := by
  obtain ⟨U, T, hT, hY⟩ := exists_unitaryGroup_blockTriangular (𝕜 := ℂ) (W - 1)
  let u : (Matrix n n ℂ)ˣ := Unitary.toUnits U
  have hu : (U : Matrix n n ℂ) * (1 + T) * star (U : Matrix n n ℂ) =
      u.val * (1 + T) * u⁻¹.val := rfl
  have hW' : (U : Matrix n n ℂ) * (1 + T) * star (U : Matrix n n ℂ) = W := by
    calc (U : Matrix n n ℂ) * (1 + T) * star (U : Matrix n n ℂ)
        = (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) +
            (U : Matrix n n ℂ) * T * star (U : Matrix n n ℂ) := by
          rw [mul_add, add_mul, mul_one]
      _ = 1 + (W - 1) := by rw [Unitary.mul_star_self_of_mem U.2, ← hY]
      _ = W := add_sub_cancel _ _
  have hTW : star (U : Matrix n n ℂ) * (W - 1) * (U : Matrix n n ℂ) = T := by
    rw [hY, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem U.2, one_mul, mul_assoc,
      Unitary.star_mul_self_of_mem U.2, mul_one]
  have hTn : ‖T‖ < 1 := by
    rw [← hTW, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star,
      CStarRing.norm_coe_unitary_mul]
    exact hW
  have hT1 : (1 + T).IsUpperTriangular := blockTriangular_one.add hT
  refine ⟨fun i ↦ T i i, fun i ↦ (norm_apply_le_l2_opNorm T i i).trans_lt hTn, ?_, ?_⟩
  · rw [← hW', hu, seriesLog_units_conj, trace_units_conj, trace]
    exact Finset.sum_congr rfl fun i _ ↦
      seriesLog_one_add_apply_self_of_isUpperTriangular hT hTn i
  · rw [← hW', hu, det_units_conj, det_of_isUpperTriangular hT1]
    simp

end Ordered

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Schur form of the trace and the determinant**: if `‖W - 1‖ < 1`, then
`tr (log W) = ∑ Log (1 + d i)` and `det W = ∏ (1 + d i)` for some `d` with `‖d i‖ < 1`. -/
theorem exists_trace_seriesLog_eq_sum_log {W : Matrix n n ℂ} (hW : ‖W - 1‖ < 1) :
    ∃ d : n → ℂ, (∀ i, ‖d i‖ < 1) ∧ (seriesLog ℂ W).trace = ∑ i, log (1 + d i) ∧
      W.det = ∏ i, (1 + d i) := by
  let _ : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  convert exists_trace_seriesLog_eq_sum_log_of_linearOrder (W := W) ?_
  convert hW

/-- **The trace of the logarithm is a logarithm of the determinant**: if `‖W - 1‖ < 1`, then
`exp (tr (log W)) = det W`. -/
theorem exp_trace_seriesLog {W : Matrix n n ℂ} (hW : ‖W - 1‖ < 1) :
    Complex.exp (seriesLog ℂ W).trace = W.det := by
  obtain ⟨d, hd, htr, hdet⟩ := exists_trace_seriesLog_eq_sum_log hW
  rw [htr, hdet, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ Complex.exp_log fun h0 ↦ (hd i).ne ?_
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]

/-- On a continuous germ in the logarithm ball, a fixed determinant fixes the trace of
its series logarithm locally, at every matrix size. -/
theorem eventually_trace_seriesLog_eq_of_det
    {P : Type*} [TopologicalSpace P] {p : P} (W : P → Matrix n n ℂ)
    (hW : ContinuousAt W p) (hball : ‖W p - 1‖ < 1)
    (hdet : ∀ᶠ q in nhds p, (W q).det = (W p).det) :
    ∀ᶠ q in nhds p, (seriesLog ℂ (W q)).trace = (seriesLog ℂ (W p)).trace := by
  let g := fun q ↦ (seriesLog ℂ (W q)).trace
  have hg : ContinuousAt g p := continuous_id.matrix_trace.continuousAt.comp
    ((analyticOnNhd_seriesLog ℂ (W p) (by simpa [dist_eq_norm] using hball)).continuousAt.comp hW)
  have hsmall : ∀ᶠ q in nhds p, ‖g q - g p‖ < Real.log 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hg.tendsto.eventually (Metric.ball_mem_nhds (g p) (Real.log_pos (by norm_num)))
  have hnear : ∀ᶠ q in nhds p, ‖W q - 1‖ < 1 :=
    hW.tendsto.eventually
      ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hball)
  filter_upwards [hsmall, hnear, hdet] with q hq hqb hqd
  have he : Complex.exp (g q - g p) = 1 :=
    Complex.exp_eq_exp_iff_exp_sub_eq_one.mp
      ((exp_trace_seriesLog hqb).trans (hqd.trans (exp_trace_seriesLog hball).symm))
  have hl := seriesLog_exp (𝕂 := ℂ) hq
  rw [← Complex.exp_eq_exp_ℂ, he, seriesLog_one] at hl
  exact sub_eq_zero.mp hl.symm

/-- **The logarithm of a special matrix near `1` is traceless** (at most three colours): if
`‖W - 1‖ < 1`, `det W = 1` and `#n ≤ 3`, then `tr (log W) = 0`. -/
theorem trace_seriesLog_eq_zero_of_det_eq_one {W : Matrix n n ℂ} (hW : ‖W - 1‖ < 1)
    (hdet : W.det = 1) (hn : Fintype.card n < 4) : (seriesLog ℂ W).trace = 0 := by
  obtain ⟨d, hd, htr, -⟩ := exists_trace_seriesLog_eq_sum_log hW
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 ((exp_trace_seriesLog hW).trans hdet)
  have harg (i : n) : |arg (1 + d i)| ≤ Real.pi / 2 := by
    refine (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)).le
    have h1 := Complex.abs_re_le_norm (d i)
    simp only [Complex.add_re, Complex.one_re]
    linarith [(abs_le.1 h1).1, hd i]
  have hcard : (Fintype.card n : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 hn
  have him : |(seriesLog ℂ W).trace.im| < 2 * Real.pi := by
    rw [htr, Complex.im_sum]
    calc |∑ i, (log (1 + d i)).im| ≤ ∑ i, |(log (1 + d i)).im| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : n, Real.pi / 2 :=
          Finset.sum_le_sum fun i _ ↦ by rw [Complex.log_im]; exact harg i
      _ = Fintype.card n * (Real.pi / 2) := by simp
      _ < 2 * Real.pi := by nlinarith [Real.pi_pos]
  have hmim : (seriesLog ℂ W).trace.im = m * (2 * Real.pi) := by
    rw [hm]
    simp
  rw [hmim, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at him
  have hm1 : |(m : ℝ)| < 1 := by
    by_contra h
    exact absurd him (not_lt.2 (le_mul_of_one_le_left (by positivity) (not_lt.1 h)))
  have hm0 : m = 0 := by
    have h2 : ((|m| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; exact hm1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hm, hm0]
  simp

end Matrix
