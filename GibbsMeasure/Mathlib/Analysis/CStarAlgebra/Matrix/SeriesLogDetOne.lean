/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SeriesLogTrace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The logarithmic series of a matrix of determinant one, on its whole domain

For a complex square matrix `W` the logarithmic series `log W = NormedSpace.seriesLog ℂ W`
(`∑_{r ≥ 1} (-1)^{r-1} r⁻¹ (W - 1)^r`, `0` where the series does not converge) is studied
without the norm condition `‖W - 1‖ < 1` of `SeriesLogTrace`:

* `Matrix.seriesLog_one_add_apply_self_of_isUpperTriangular_of_summable`: if the series converges
  at an upper-triangular `T`, the diagonal entries satisfy `‖T i i‖ < 1` and the diagonal of
  `log (1 + T)` is `Log (1 + T i i)`;
* `Matrix.exists_trace_seriesLog_eq_sum_log_of_summable`: where the series converges,
  `tr (log W) = ∑ Log (1 + d i)` and `det W = ∏ (1 + d i)` with `‖d i‖ < 1` (Schur);
* `Matrix.trace_seriesLog_eq_zero`: **for `det W = 1` and at most three rows, `log W` is
  traceless**, with no condition on `W` (off the domain of convergence `log W = 0`);
* `Matrix.seriesLog_transpose`: `log Wᵀ = (log W)ᵀ`;
* `Matrix.seriesLog_inv_of_det_eq_one`: **for a `2 × 2` matrix of determinant one,
  `log W⁻¹ = -log W`**, with no condition on `W`: `W⁻¹ = adj W = J Wᵀ J⁻¹`, so
  `log W⁻¹ = J (log W)ᵀ J⁻¹ = adj (log W) = tr (log W) - log W`.

`Matrix.trace_seriesLog_eq_zero` is the statement of `SeriesLogTrace`'s
`Matrix.trace_seriesLog_eq_zero_of_det_eq_one` without its hypothesis `‖W - 1‖ < 1`.

Searched (pin `d13f23b7`): Mathlib has no logarithmic series of matrices; the carrier's
`NormedSpace.seriesLog_units_inv` needs `‖N - 1‖ < 1` and `‖log N‖ < log 2`.
-/

@[expose] public section

open NormedSpace
open Complex (log arg)
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- The coefficients of the logarithmic series have modulus `1 / k`. -/
theorem norm_logCoeff (k : ℕ) : ‖((-1) ^ (k + 1) / k : ℂ)‖ = 1 / k := by
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]

/-- **The scalar logarithmic series converges only inside the unit disc.** -/
theorem norm_lt_one_of_summable_logCoeff_mul_pow {z : ℂ}
    (hs : Summable fun k : ℕ ↦ ((-1) ^ (k + 1) / k : ℂ) * z ^ k) : ‖z‖ < 1 := by
  by_contra h
  push Not at h
  refine Real.not_summable_one_div_natCast (Summable.of_nonneg_of_le (fun k ↦ by positivity)
    (fun k ↦ ?_) (summable_norm_iff.2 hs))
  rw [norm_mul, norm_logCoeff, norm_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)

section Ordered

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The diagonal of a convergent logarithmic series of an upper-triangular matrix**: if the
series converges at `1 + T`, `T` upper triangular, then `‖T i i‖ < 1` and
`(log (1 + T)) i i = Log (1 + T i i)`. -/
theorem seriesLog_one_add_apply_self_of_isUpperTriangular_of_summable {T : Matrix n n ℂ}
    (hT : T.IsUpperTriangular)
    (hs : Summable fun k : ℕ ↦ ((-1) ^ (k + 1) / k : ℂ) • T ^ k) (i : n) :
    ‖T i i‖ < 1 ∧ seriesLog ℂ (1 + T) i i = log (1 + T i i) := by
  have h0 : HasSum (fun k : ℕ ↦ ((-1) ^ (k + 1) / k : ℂ) • T ^ k) (seriesLog ℂ (1 + T)) := by
    rw [seriesLog_eq_tsum, add_sub_cancel_left]
    exact hs.hasSum
  have hd := Pi.hasSum.1 h0.matrix_diag i
  have he (k : ℕ) : diag (((-1) ^ (k + 1) / k : ℂ) • T ^ k) i =
      ((-1) ^ (k + 1) / k : ℂ) * T i i ^ k := by
    simp only [diag_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← diag_apply (T ^ k), diag_pow_of_isUpperTriangular hT, Pi.pow_apply, diag_apply]
  simp only [he] at hd
  have hz : ‖T i i‖ < 1 := norm_lt_one_of_summable_logCoeff_mul_pow hd.summable
  refine ⟨hz, hd.unique ?_⟩
  convert Complex.hasSum_taylorSeries_log hz using 1
  funext k
  ring

/-- **Schur form of the trace and the determinant where the series converges** (ordered index):
`tr (log W) = ∑ Log (1 + d i)` and `det W = ∏ (1 + d i)` for the diagonal `d` of a unitary
triangularisation of `W - 1`, with `‖d i‖ < 1`. -/
theorem exists_trace_seriesLog_eq_sum_log_of_summable_of_linearOrder {W : Matrix n n ℂ}
    (hs : Summable fun k : ℕ ↦ ((-1) ^ (k + 1) / k : ℂ) • (W - 1) ^ k) :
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
  have hpow (k : ℕ) : T ^ k = u⁻¹.val * (W - 1) ^ k * u.val := by
    have h1 : u⁻¹.val * (W - 1) * u.val = T := by
      rw [hY]
      change star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * T * star (U : Matrix n n ℂ)) *
        (U : Matrix n n ℂ) = T
      rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem U.2, one_mul, mul_assoc,
        Unitary.star_mul_self_of_mem U.2, mul_one]
    rw [← h1]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, Units.mul_inv_cancel_left]
  have hsT : Summable fun k : ℕ ↦ ((-1) ^ (k + 1) / k : ℂ) • T ^ k := by
    refine (hs.mapL (ContinuousLinearMap.mulLeftRight ℂ (Matrix n n ℂ) u⁻¹.val u.val)).congr
      fun k ↦ ?_
    rw [ContinuousLinearMap.mulLeftRight_apply, hpow, Matrix.mul_smul, Matrix.smul_mul]
  have hT1 : (1 + T).IsUpperTriangular := blockTriangular_one.add hT
  refine ⟨fun i ↦ T i i, fun i ↦
    (seriesLog_one_add_apply_self_of_isUpperTriangular_of_summable hT hsT i).1, ?_, ?_⟩
  · rw [← hW', hu, seriesLog_units_conj, trace_units_conj, trace]
    exact Finset.sum_congr rfl fun i _ ↦
      (seriesLog_one_add_apply_self_of_isUpperTriangular_of_summable hT hsT i).2
  · rw [← hW', hu, det_units_conj, det_of_isUpperTriangular hT1]
    simp

end Ordered

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Schur form of the trace and the determinant where the series converges**:
`tr (log W) = ∑ Log (1 + d i)` and `det W = ∏ (1 + d i)` for some `d` with `‖d i‖ < 1`. -/
theorem exists_trace_seriesLog_eq_sum_log_of_summable {W : Matrix n n ℂ}
    (hs : Summable fun k : ℕ ↦ ((-1) ^ (k + 1) / k : ℂ) • (W - 1) ^ k) :
    ∃ d : n → ℂ, (∀ i, ‖d i‖ < 1) ∧ (seriesLog ℂ W).trace = ∑ i, log (1 + d i) ∧
      W.det = ∏ i, (1 + d i) := by
  let _ : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  convert exists_trace_seriesLog_eq_sum_log_of_summable_of_linearOrder (W := W) ?_
  convert hs

/-- **The logarithmic series of a matrix of determinant one is traceless** (at most three rows),
with no condition on the matrix: where the series converges its trace is `∑ Log (1 + d i)` with
`∏ (1 + d i) = 1` and `|arg (1 + d i)| < π/2`; elsewhere it is `0`. -/
theorem trace_seriesLog_eq_zero {W : Matrix n n ℂ} (hdet : W.det = 1)
    (hn : Fintype.card n < 4) : (seriesLog ℂ W).trace = 0 := by
  by_cases hs : Summable fun k : ℕ ↦ ((-1) ^ (k + 1) / k : ℂ) • (W - 1) ^ k
  · obtain ⟨d, hd, htr, hdW⟩ := exists_trace_seriesLog_eq_sum_log_of_summable hs
    have hne (i : n) : 1 + d i ≠ 0 := fun h0 ↦ (hd i).ne (by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one])
    have hexp : Complex.exp (seriesLog ℂ W).trace = 1 := by
      rw [htr, Complex.exp_sum, Finset.prod_congr rfl fun i _ ↦ Complex.exp_log (hne i), ← hdW,
        hdet]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp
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
    have hm0 : m = 0 := by
      have him' : (seriesLog ℂ W).trace.im = m * (2 * Real.pi) := by
        rw [hm]
        simp
      rw [him', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at him
      have h1 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      exact_mod_cast abs_lt.1 h1 |>.elim fun h2 h3 ↦ by
        have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
        omega
    rw [hm, hm0]
    simp
  · rw [seriesLog_eq_tsum, tsum_eq_zero_of_not_summable hs, trace_zero]

/-- **The logarithmic series commutes with the transpose.** -/
theorem seriesLog_transpose (W : Matrix n n ℂ) : seriesLog ℂ Wᵀ = (seriesLog ℂ W)ᵀ := by
  rw [seriesLog_eq_tsum, seriesLog_eq_tsum, Matrix.transpose_tsum]
  congr 1
  funext k
  rw [transpose_smul, transpose_pow, transpose_sub, transpose_one]

/-- **The adjugate of a `2 × 2` matrix is the symplectic conjugate of its transpose**:
`adj X = J Xᵀ J⁻¹`, `J = !![0, 1; -1, 0]`, `J⁻¹ = !![0, -1; 1, 0]`. -/
theorem adjugate_fin_two_eq_symplectic_conj (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjugate X = !![0, 1; -1, 0] * Xᵀ * !![0, -1; 1, 0] := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- The symplectic matrix `J = !![0, 1; -1, 0]` as a unit, `J⁻¹ = !![0, -1; 1, 0]`. -/
def symplecticUnitFinTwo : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := !![0, 1; -1, 0]
  inv := !![0, -1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The logarithm of the inverse of a `2 × 2` matrix of determinant one is `-log`**, with no
condition on the matrix: `W⁻¹ = adj W = J Wᵀ J⁻¹`, `log (J Wᵀ J⁻¹) = J (log W)ᵀ J⁻¹ = adj (log W)`
and `adj X = tr X - X`, `tr (log W) = 0` (`trace_seriesLog_eq_zero`). -/
theorem seriesLog_inv_of_det_eq_one {W : Matrix (Fin 2) (Fin 2) ℂ} (hdet : W.det = 1) :
    seriesLog ℂ W⁻¹ = -seriesLog ℂ W := by
  have hinv : W⁻¹ = (symplecticUnitFinTwo : Matrix (Fin 2) (Fin 2) ℂ) * Wᵀ *
      ((symplecticUnitFinTwo⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [inv_def, hdet, Ring.inverse_one, one_smul, adjugate_fin_two_eq_symplectic_conj]
    rfl
  have hadj : (symplecticUnitFinTwo : Matrix (Fin 2) (Fin 2) ℂ) * (seriesLog ℂ W)ᵀ *
      ((symplecticUnitFinTwo⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      adjugate (seriesLog ℂ W) := by
    rw [adjugate_fin_two_eq_symplectic_conj]
    rfl
  have htr := trace_seriesLog_eq_zero hdet (by simp)
  rw [hinv, seriesLog_units_conj, seriesLog_transpose, hadj, adjugate_fin_two]
  rw [trace_fin_two] at htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.neg_apply]
  · linear_combination htr
  · linear_combination htr

end Matrix
