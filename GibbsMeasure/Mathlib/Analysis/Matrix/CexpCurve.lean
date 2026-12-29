/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Exponential conjugation curves of matrices and their derivatives

For `a : m → ℂ`, `b : n → ℂ` and `C : Matrix m n ℂ`, the curve
`z ↦ diag(e^{a z}) C diag(e^{b z})` has entries `e^{(aᵢ + b_l) z} C_{il}`, so its `j`-th
derivative is the matrix `((aᵢ + b_l)^j e^{(aᵢ + b_l) z} C_{il})` (`Matrix.cexpCurve a b C j z`;
`Matrix.cexpCurve_zero`, `Matrix.hasDerivAt_cexpCurve`). By the binomial theorem it is
`∑_k (j choose k) diag(a)^{j-k} T(z) diag(b)^k` (`Matrix.cexpCurve_eq_sum`), hence, in the `L²`
operator norm,

* `Matrix.l2_opNorm_cexpCurve_le`: `‖T_j(z)‖ ≤ (‖a‖ + ‖b‖)^j ‖T(z)‖`.

These are the derivatives of the terminal Bloch operators along a complex momentum ([TP1]
eq:term-Bloch-derivatives): a hop phase `e^{i σ τ p_ν}` is the case `b = 0`, a block kernel
`e^{-i p (c - c')}` the case `b = -a`.

Searched: Mathlib `d13f23b7` differentiates `Matrix.diagonal` entrywise
(`hasDerivAt_pi`) but has no closed form for the iterated derivatives of such curves.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Proposition 4.2, eq:term-Bloch-derivatives.
-/

@[expose] public section

open Finset Complex

namespace Matrix

variable {m n : Type*}

/-- **The `j`-th derivative of the curve `z ↦ diag(e^{a z}) C diag(e^{b z})`**: the matrix
`((aᵢ + b_l)^j e^{(aᵢ + b_l) z} C_{il})`. -/
noncomputable def cexpCurve (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ) (j : ℕ) (z : ℂ) :
    Matrix m n ℂ :=
  of fun i l ↦ (a i + b l) ^ j * cexp ((a i + b l) * z) * C i l

theorem cexpCurve_apply (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ) (j : ℕ) (z : ℂ) (i : m)
    (l : n) : cexpCurve a b C j z i l = (a i + b l) ^ j * cexp ((a i + b l) * z) * C i l :=
  rfl

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The curve itself: `T(z) = diag(e^{a z}) C diag(e^{b z})`. -/
theorem cexpCurve_zero (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ) (z : ℂ) :
    cexpCurve a b C 0 z =
      diagonal (fun i ↦ cexp (a i * z)) * C * diagonal fun l ↦ cexp (b l * z) := by
  ext i l
  simp only [cexpCurve_apply, pow_zero, one_mul, mul_diagonal, diagonal_mul, add_mul, exp_add]
  ring

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- **The derivatives of the curve**: `T_j' = T_{j+1}`. -/
theorem hasDerivAt_cexpCurve [Finite m] [Finite n] (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ)
    (j : ℕ) (z : ℂ) : HasDerivAt (cexpCurve a b C j) (cexpCurve a b C (j + 1) z) z := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun l ↦ ?_
  simp only [cexpCurve_apply]
  exact ((((hasDerivAt_id' z).const_mul (a i + b l)).cexp).const_mul ((a i + b l) ^ j)).mul_const
    (C i l) |>.congr_deriv (by ring)

/-- **The binomial form of the derivatives**:
`T_j(z) = ∑_k (j choose k) diag(a)^{j-k} T(z) diag(b)^k`. -/
theorem cexpCurve_eq_sum (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ) (j : ℕ) (z : ℂ) :
    cexpCurve a b C j z = ∑ k ∈ range (j + 1), ((j.choose k : ℕ) : ℂ) •
      (diagonal (fun i ↦ a i ^ (j - k)) * cexpCurve a b C 0 z * diagonal fun l ↦ b l ^ k) := by
  ext i l
  rw [Matrix.sum_apply]
  simp only [cexpCurve_apply, Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul, pow_zero,
    one_mul]
  rw [add_comm (a i) (b l), add_pow, sum_mul, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- The next derivative is obtained by multiplying by the two diagonal rate matrices. -/
theorem cexpCurve_succ (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ) (j : ℕ) (z : ℂ) :
    cexpCurve a b C (j + 1) z =
      diagonal a * cexpCurve a b C j z + cexpCurve a b C j z * diagonal b := by
  ext i l
  simp only [cexpCurve_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, pow_succ]
  ring

open scoped Matrix.Norms.L2Operator

omit [DecidableEq m] in
/-- **The norm of the derivatives**: `‖T_j(z)‖ ≤ (‖a‖ + ‖b‖)^j ‖T(z)‖` in the `L²` operator norm
(`‖a‖` the sup norm). -/
theorem l2_opNorm_cexpCurve_le (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ) (j : ℕ) (z : ℂ) :
    ‖cexpCurve a b C j z‖ ≤ (‖a‖ + ‖b‖) ^ j * ‖cexpCurve a b C 0 z‖ := by
  classical
  rw [cexpCurve_eq_sum, add_comm ‖a‖ ‖b‖, add_pow, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
  have hkj : k ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [norm_smul, Complex.norm_natCast]
  have hA : ‖(diagonal fun i ↦ a i ^ (j - k) : Matrix m m ℂ)‖ ≤ ‖a‖ ^ (j - k) := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a i) _
  have hB : ‖(diagonal fun l ↦ b l ^ k : Matrix n n ℂ)‖ ≤ ‖b‖ ^ k := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm b l) _
  calc (j.choose k : ℝ) * ‖diagonal (fun i ↦ a i ^ (j - k)) * cexpCurve a b C 0 z *
        diagonal fun l ↦ b l ^ k‖
      ≤ (j.choose k : ℝ) * (‖a‖ ^ (j - k) * ‖cexpCurve a b C 0 z‖ * ‖b‖ ^ k) := by
        gcongr
        refine (l2_opNorm_mul _ _).trans ?_
        refine mul_le_mul ((l2_opNorm_mul _ _).trans ?_) hB (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ = ‖b‖ ^ k * ‖a‖ ^ (j - k) * (j.choose k : ℝ) * ‖cexpCurve a b C 0 z‖ := by ring

/-- `|e^{c z}| ≤ e^{|c| |Im z|}` for a purely imaginary rate `c`. -/
theorem _root_.Complex.norm_cexp_mul_le_of_re_eq_zero {c : ℂ} (hc : c.re = 0) (z : ℂ) :
    ‖cexp (c * z)‖ ≤ Real.exp (‖c‖ * |z.im|) := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.mul_re, hc, zero_mul, zero_sub]
  have hc' : ‖c‖ = |c.im| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hc]
    simp [Real.sqrt_sq_eq_abs]
  rw [hc']
  calc -(c.im * z.im) ≤ |c.im * z.im| := neg_le_abs _
    _ = |c.im| * |z.im| := abs_mul _ _

omit [Fintype n] [DecidableEq n] in
/-- **A diagonal of purely imaginary exponentials** has `‖diag(e^{a z})‖ ≤ e^{‖a‖ |Im z|}`. -/
theorem l2_opNorm_diagonal_cexp_le (a : m → ℂ) (ha : ∀ i, (a i).re = 0) (z : ℂ) :
    ‖(diagonal fun i ↦ cexp (a i * z) : Matrix m m ℂ)‖ ≤ Real.exp (‖a‖ * |z.im|) := by
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun i ↦ ?_
  refine (Complex.norm_cexp_mul_le_of_re_eq_zero (ha i) z).trans (Real.exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (abs_nonneg _)

omit [DecidableEq m] in
/-- **The curve at purely imaginary rates**: `‖T(z)‖ ≤ e^{(‖a‖ + ‖b‖) |Im z|} ‖C‖`. -/
theorem l2_opNorm_cexpCurve_zero_le (a : m → ℂ) (b : n → ℂ) (ha : ∀ i, (a i).re = 0)
    (hb : ∀ l, (b l).re = 0) (C : Matrix m n ℂ) (z : ℂ) :
    ‖cexpCurve a b C 0 z‖ ≤ Real.exp ((‖a‖ + ‖b‖) * |z.im|) * ‖C‖ := by
  classical
  rw [cexpCurve_zero, add_mul, Real.exp_add]
  refine (l2_opNorm_mul _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
  have h1 := l2_opNorm_diagonal_cexp_le a ha z
  have h2 := l2_opNorm_diagonal_cexp_le b hb z
  calc ‖(diagonal fun i ↦ cexp (a i * z) : Matrix m m ℂ)‖ * ‖C‖ *
        ‖(diagonal fun l ↦ cexp (b l * z) : Matrix n n ℂ)‖
      ≤ Real.exp (‖a‖ * |z.im|) * ‖C‖ * Real.exp (‖b‖ * |z.im|) := by gcongr
    _ = _ := by ring

/-- **The curve is a flow**: `T(x + y) = diag(e^{a y}) T(x) diag(e^{b y})`. -/
theorem cexpCurve_zero_add (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ) (x y : ℂ) :
    cexpCurve a b C 0 (x + y) =
      diagonal (fun i ↦ cexp (a i * y)) * cexpCurve a b C 0 x *
        diagonal fun l ↦ cexp (b l * y) := by
  ext i l
  simp only [cexpCurve_apply, pow_zero, one_mul, mul_diagonal, diagonal_mul, mul_add, add_mul,
    exp_add]
  ring

omit [Fintype n] [DecidableEq n] in
/-- A diagonal exponential differs from the identity by at most twice the size of its exponent
when that size is at most one. -/
theorem l2_opNorm_diagonal_cexp_sub_one_le (a : m → ℂ) (z : ℂ)
    (ha : ‖a‖ * ‖z‖ ≤ 1) :
    ‖(diagonal fun i ↦ cexp (a i * z)) - 1‖ ≤ 2 * ‖a‖ * ‖z‖ := by
  rw [← diagonal_one, diagonal_sub, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hi : ‖a i * z‖ ≤ ‖a‖ * ‖z‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _)
  exact (Complex.norm_exp_sub_one_le (hi.trans ha)).trans (by linarith)

omit [DecidableEq m] in
/-- **The increment of the curve**: for `‖a‖ ‖y‖, ‖b‖ ‖y‖ ≤ 1`,
`‖T(x + y) - T(x)‖ ≤ 2 (‖a‖ + ‖b‖) ‖y‖ e^{‖b‖ ‖y‖} ‖T(x)‖`. -/
theorem l2_opNorm_cexpCurve_zero_add_sub_le (a : m → ℂ) (b : n → ℂ) (C : Matrix m n ℂ)
    (x y : ℂ) (ha : ‖a‖ * ‖y‖ ≤ 1) (hb : ‖b‖ * ‖y‖ ≤ 1) :
    ‖cexpCurve a b C 0 (x + y) - cexpCurve a b C 0 x‖ ≤
      2 * (‖a‖ + ‖b‖) * ‖y‖ * Real.exp (‖b‖ * ‖y‖) * ‖cexpCurve a b C 0 x‖ := by
  classical
  set T := cexpCurve a b C 0 x
  set Da : Matrix m m ℂ := diagonal fun i ↦ cexp (a i * y)
  set Db : Matrix n n ℂ := diagonal fun l ↦ cexp (b l * y)
  have hDb : ‖Db‖ ≤ Real.exp (‖b‖ * ‖y‖) := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun l ↦ ?_
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm b l) (norm_nonneg _)
  have hsplit : cexpCurve a b C 0 (x + y) - T = (Da - 1) * T * Db + T * (Db - 1) := by
    rw [cexpCurve_zero_add]
    change Da * T * Db - T = (Da - 1) * T * Db + T * (Db - 1)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hsplit]
  have h1 := l2_opNorm_diagonal_cexp_sub_one_le a y ha
  have h2 := l2_opNorm_diagonal_cexp_sub_one_le b y hb
  have he : 1 ≤ Real.exp (‖b‖ * ‖y‖) := Real.one_le_exp (by positivity)
  calc ‖(Da - 1) * T * Db + T * (Db - 1)‖ ≤ ‖Da - 1‖ * ‖T‖ * ‖Db‖ + ‖T‖ * ‖Db - 1‖ :=
        (norm_add_le _ _).trans (add_le_add ((l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)))
          (l2_opNorm_mul _ _))
    _ ≤ 2 * ‖a‖ * ‖y‖ * ‖T‖ * Real.exp (‖b‖ * ‖y‖) + ‖T‖ * (2 * ‖b‖ * ‖y‖) := by
        gcongr
    _ ≤ _ := by
        have hT := norm_nonneg T
        have : ‖T‖ * (2 * ‖b‖ * ‖y‖) ≤ ‖T‖ * (2 * ‖b‖ * ‖y‖) * Real.exp (‖b‖ * ‖y‖) :=
          le_mul_of_one_le_right (by positivity) he
        nlinarith

end Matrix
