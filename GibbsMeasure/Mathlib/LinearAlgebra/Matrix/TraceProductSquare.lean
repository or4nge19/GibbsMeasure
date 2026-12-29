/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.SchattenFour
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# `tr ((U V)²) ≤ tr (U² V²)` for Hermitian matrices

For Hermitian matrices `U`, `V`, the commutator `X = U V - V U` is skew-Hermitian and
`0 ≤ tr (X† X) = 2 tr (U² V²) - 2 tr (U V U V)` (`Matrix.re_trace_mul_mul_mul_mul_le`): the
case `k = 2` of the Araki–Lieb–Thirring inequality. With `U = A† A`, `W = |v|²` and
`‖T‖₄⁴ = tr ((T† T)²)` (`Matrix.re_trace_mul_self_eq_sum_sum_norm_sq`,
`Matrix.schattenNorm_four_pow_eq_sum`) it bounds the Schatten-four norm of an operator times a
multiplication: `‖A diag(v)‖₄⁴ ≤ ∑_x |v_x|⁴ ((A† A)²)_{xx}`
(`Matrix.schattenNorm_four_pow_mul_diagonal_le`). For a Bloch multiplier `A = M_h` on a discrete
torus of `N` sites, `((A† A)²)_{xx} = N⁻¹ ∑_p tr ((h† h)²(p))`, which is [PR1]
eq:response-four-ideal-lattice.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §4, eq:response-four-ideal-lattice.

## Searches

Mathlib `d13f23b7` has `Matrix.posSemidef_conjTranspose_mul_self`, `Matrix.PosSemidef.trace_nonneg`
and the trace cyclicity `Matrix.trace_mul_comm`, but no trace inequality for products of Hermitian
matrices.
-/

@[expose] public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n]

/-- **`tr ((U V)²) ≤ tr (U² V²)`** for Hermitian `U`, `V`: from `0 ≤ tr (X† X)`,
`X = U V - V U`. -/
theorem re_trace_mul_mul_mul_mul_le {U V : Matrix n n ℂ} (hU : U.IsHermitian)
    (hV : V.IsHermitian) : (U * V * U * V).trace.re ≤ (U * U * (V * V)).trace.re := by
  set X := U * V - V * U
  have hXH : Xᴴ = V * U - U * V := by
    simp only [X, conjTranspose_sub, conjTranspose_mul, hU.eq, hV.eq]
  have h0 : 0 ≤ (Xᴴ * X).trace := (posSemidef_conjTranspose_mul_self X).trace_nonneg
  have h0re : 0 ≤ (Xᴴ * X).trace.re := (Complex.nonneg_iff.1 h0).1
  have hexp : (Xᴴ * X).trace = 2 * (U * U * (V * V)).trace - 2 * (U * V * U * V).trace := by
    rw [hXH]
    simp only [X, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
    have e1 : (V * U * (U * V)).trace = (U * U * (V * V)).trace :=
      calc (V * U * (U * V)).trace = ((V * U * U) * V).trace := by simp only [Matrix.mul_assoc]
        _ = (V * (V * U * U)).trace := trace_mul_comm _ _
        _ = ((V * V) * (U * U)).trace := by simp only [Matrix.mul_assoc]
        _ = (U * U * (V * V)).trace := trace_mul_comm _ _
    have e2 : (U * V * (V * U)).trace = (U * U * (V * V)).trace :=
      calc (U * V * (V * U)).trace = ((U * V * V) * U).trace := by simp only [Matrix.mul_assoc]
        _ = (U * (U * V * V)).trace := trace_mul_comm _ _
        _ = (U * U * (V * V)).trace := by simp only [Matrix.mul_assoc]
    have e3 : (V * U * (V * U)).trace = (U * V * U * V).trace :=
      calc (V * U * (V * U)).trace = ((V * U * V) * U).trace := by simp only [Matrix.mul_assoc]
        _ = (U * (V * U * V)).trace := trace_mul_comm _ _
        _ = (U * V * U * V).trace := by simp only [Matrix.mul_assoc]
    have e4 : (U * V * (U * V)).trace = (U * V * U * V).trace := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, e3, e4]
    ring
  rw [hexp] at h0re
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at h0re
  linarith

omit [Fintype n] in
theorem re_trace_mul_self_eq_sum_sum_norm_sq [Fintype n] {K : Matrix n n ℂ}
    (hK : K.IsHermitian) : (K * K).trace.re = ∑ j, ∑ i, ‖K i j‖ ^ 2 := by
  simp only [trace, diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hK.apply j i, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- **The Schatten-four norm of `A` times a multiplication**:
`‖A diag(v)‖₄⁴ ≤ ∑_x |v_x|⁴ ((A† A)²)_{xx}`. -/
theorem schattenNorm_four_pow_mul_diagonal_le {m : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℂ) (v : n → ℂ) :
    (toEuclideanLin (A * diagonal v)).schattenNorm 4 ^ 4 ≤
      ∑ x, ‖v x‖ ^ 4 * ((Aᴴ * A * (Aᴴ * A)) x x).re := by
  set U := Aᴴ * A
  set W : Matrix n n ℂ := diagonal fun x ↦ ((‖v x‖ ^ 2 : ℝ) : ℂ)
  have hU : U.IsHermitian := isHermitian_conjTranspose_mul_self A
  have hW : W.IsHermitian := by
    simp only [W, IsHermitian, diagonal_conjTranspose]
    congr 1
    funext x
    simp
  set T := A * diagonal v
  have hTT : Tᴴ * T = diagonal (star v) * U * diagonal v := by
    simp only [T, conjTranspose_mul, diagonal_conjTranspose, U, Matrix.mul_assoc]
  have hvv : diagonal v * diagonal (star v) = W := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [schattenNorm_four_pow_eq_sum, ← re_trace_mul_self_eq_sum_sum_norm_sq
    (isHermitian_conjTranspose_mul_self T)]
  have htr : (Tᴴ * T * (Tᴴ * T)).trace = (U * W * U * W).trace := by
    rw [hTT]
    calc (diagonal (star v) * U * diagonal v * (diagonal (star v) * U * diagonal v)).trace
        = (diagonal (star v) * (U * (diagonal v * diagonal (star v)) * U * diagonal v)).trace :=
          by simp only [Matrix.mul_assoc]
      _ = (U * (diagonal v * diagonal (star v)) * U * diagonal v * diagonal (star v)).trace := by
          rw [trace_mul_comm]
      _ = (U * W * U * W).trace := by rw [hvv]; simp only [Matrix.mul_assoc, hvv]
  rw [htr]
  refine (re_trace_mul_mul_mul_mul_le hU hW).trans_eq ?_
  have hWW : W * W = diagonal fun x ↦ ((‖v x‖ ^ 4 : ℝ) : ℂ) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    push_cast
    ring_nf
  rw [hWW]
  simp only [trace, diag, mul_diagonal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

open scoped Matrix.Norms.L2Operator in
/-- `‖X‖₄⁴ ≤ dim · ‖X‖⁴` for a square matrix. -/
theorem schattenNorm_four_pow_le_card_mul {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) :
    (toEuclideanLin X).schattenNorm 4 ^ 4 ≤ Fintype.card m * ‖X‖ ^ 4 := by
  rw [schattenNorm_four_pow_eq_sum]
  refine (sum_sum_norm_sq_le_card_mul _).trans_eq ?_
  rw [l2_opNorm_conjTranspose_mul_self]
  ring

end Matrix
