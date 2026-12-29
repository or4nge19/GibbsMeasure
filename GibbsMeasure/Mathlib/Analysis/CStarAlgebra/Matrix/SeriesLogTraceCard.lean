/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SeriesLogTrace

/-!
# The logarithm of a special matrix near `1` is traceless, in every rank

* `Matrix.exists_trace_seriesLog_eq_sum_log_of_norm_le`: the Schur form of
  `Matrix.exists_trace_seriesLog_eq_sum_log` with `‖d i‖ ≤ ‖W - 1‖`;
* `Matrix.trace_seriesLog_eq_zero_of_det_eq_one_of_card_mul_le`: if `‖W - 1‖ ≤ 1 / 2`,
  `#n ‖W - 1‖ ≤ 1` and `det W = 1`, then `tr (log W) = 0`, with no bound on the rank.
-/

@[expose] public section

open NormedSpace
open Complex (log)
open scoped Matrix.Norms.L2Operator

namespace Matrix

section Ordered

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The Schur form of the trace and the determinant with the diagonal bounded by `‖W - 1‖`
(ordered index). -/
theorem exists_trace_seriesLog_eq_sum_log_of_linearOrder_of_norm_le {W : Matrix n n ℂ}
    (hW : ‖W - 1‖ < 1) :
    ∃ d : n → ℂ, (∀ i, ‖d i‖ ≤ ‖W - 1‖) ∧ (seriesLog ℂ W).trace = ∑ i, log (1 + d i) ∧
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
  have hTe : ‖T‖ = ‖W - 1‖ := by
    rw [← hTW, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star,
      CStarRing.norm_coe_unitary_mul]
  have hTn : ‖T‖ < 1 := hTe ▸ hW
  have hT1 : (1 + T).IsUpperTriangular := blockTriangular_one.add hT
  refine ⟨fun i ↦ T i i, fun i ↦ (norm_apply_le_l2_opNorm T i i).trans hTe.le, ?_, ?_⟩
  · rw [← hW', hu, seriesLog_units_conj, trace_units_conj, trace]
    exact Finset.sum_congr rfl fun i _ ↦
      seriesLog_one_add_apply_self_of_isUpperTriangular hT hTn i
  · rw [← hW', hu, det_units_conj, det_of_isUpperTriangular hT1]
    simp

end Ordered

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Schur form of the trace and the determinant, with the diagonal bounded**: if
`‖W - 1‖ < 1`, then `tr (log W) = ∑ Log (1 + d i)` and `det W = ∏ (1 + d i)` for some `d` with
`‖d i‖ ≤ ‖W - 1‖`. -/
theorem exists_trace_seriesLog_eq_sum_log_of_norm_le {W : Matrix n n ℂ} (hW : ‖W - 1‖ < 1) :
    ∃ d : n → ℂ, (∀ i, ‖d i‖ ≤ ‖W - 1‖) ∧ (seriesLog ℂ W).trace = ∑ i, log (1 + d i) ∧
      W.det = ∏ i, (1 + d i) := by
  let _ : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  convert exists_trace_seriesLog_eq_sum_log_of_linearOrder_of_norm_le (W := W) ?_
  convert hW

/-- **The logarithm of a special matrix near `1` is traceless, in every rank**: if
`‖W - 1‖ ≤ 1 / 2`, `#n ‖W - 1‖ ≤ 1` and `det W = 1`, then `tr (log W) = 0` (the trace is in
`2 π i ℤ` and has norm at most `3 / 2`). -/
theorem trace_seriesLog_eq_zero_of_det_eq_one_of_card_mul_le {W : Matrix n n ℂ}
    (hW : ‖W - 1‖ ≤ 1 / 2) (hcard : (Fintype.card n : ℝ) * ‖W - 1‖ ≤ 1) (hdet : W.det = 1) :
    (seriesLog ℂ W).trace = 0 := by
  have hW1 : ‖W - 1‖ < 1 := hW.trans_lt (by norm_num)
  obtain ⟨d, hd, htr, -⟩ := exists_trace_seriesLog_eq_sum_log_of_norm_le hW1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 ((exp_trace_seriesLog hW1).trans hdet)
  have hle : ‖(seriesLog ℂ W).trace‖ ≤ 3 / 2 := by
    rw [htr]
    calc ‖∑ i, log (1 + d i)‖ ≤ ∑ i, ‖log (1 + d i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : n, 3 / 2 * ‖W - 1‖ := Finset.sum_le_sum fun i _ ↦
          (Complex.norm_log_one_add_half_le_self ((hd i).trans hW)).trans
            (mul_le_mul_of_nonneg_left (hd i) (by norm_num))
      _ = 3 / 2 * ((Fintype.card n : ℝ) * ‖W - 1‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ 3 / 2 := by linarith
  have hnorm : ‖(seriesLog ℂ W).trace‖ = |(m : ℝ)| * (2 * Real.pi) := by
    rw [hm, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two]
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have h2 : 2 * Real.pi ≤ |(m : ℝ)| * (2 * Real.pi) :=
      le_mul_of_one_le_left (by positivity) h1
    linarith [Real.two_le_pi]
  rw [hm, hm0]
  simp

end Matrix

/-- info:
'Matrix.exists_trace_seriesLog_eq_sum_log_of_linearOrder_of_norm_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_trace_seriesLog_eq_sum_log_of_linearOrder_of_norm_le

/-- info:
'Matrix.exists_trace_seriesLog_eq_sum_log_of_norm_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_trace_seriesLog_eq_sum_log_of_norm_le

/-- info:
'Matrix.trace_seriesLog_eq_zero_of_det_eq_one_of_card_mul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.trace_seriesLog_eq_zero_of_det_eq_one_of_card_mul_le
