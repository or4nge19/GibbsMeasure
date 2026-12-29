/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Absorbing a polylogarithmic error into a waiting depth

The scalar lemma of the research note RS18 (round 2, §4.2, (4.2)–(4.3)), the repair of the
quantifier gap of the companion account [CA] I:23128 (harvest D1): an error of the widened-support
transfer of the large-field step of T. Bałaban, CMP 122 (1989) 355, (1.31)/`g²` and (1.47), carries
a factor `L^{-mN}` of the waiting depth `N`, not a power of the coupling. With `t = log g⁻²`, if the
waiting depth is long enough that `L^{-N} ≤ t^{-ν}`, then the error is a negative power of `t`.

* `pow_neg_le_rpow_neg_of_le` : `ν log t / log L ≤ N` gives `L^{-N} ≤ t^{-ν}` (`L > 1`, `t ≥ 1`);
  so `N = ⌈ν log t / log L⌉` (a power of `log g⁻²` up to the logarithm) is long enough.
* `le_mul_rpow_neg_of_pow_neg_le` ((4.2)): for `1 ≤ N ≤ R ≤ C_R t^r`, `L^{-N} ≤ t^{-ν}`,
  an error `E ≤ C L^{-mN} N^b R^c t^{d}` (`m > 0`, `b, c, d ≥ 0`) obeys
  `E ≤ C C_R^{b+c} t^{-s}`, `s = m ν - r (b + c) - d`.
* `le_of_le_mul_rpow_neg` ((4.3)): for `s > 0` this is at most `ε` once
  `t ≥ (C C_R^{b+c} / ε)^{1/s}`.
* The two scalar bounds of the threshold window (RS18 (10.4)): `Real.log_one_add_le_sqrt`,
  `log (1 + z) ≤ √z`, and `Real.log_le_rpow_div_exp_mul`, `log t ≤ t^r / (e r)` (sharper than
  Mathlib's `Real.log_le_rpow_div` by the factor `e`).

For (1.31): `m = 4`, `b = 4 β₀`, `c = 4`, `d = 2 p₀` (and `+ 4 r` with a top-level volume
factor), so `ν > r (β₀ + 1) + p₀ / 2`; for (1.47): `m = 1`, `b = 0`, `c = 7` (`8` after the
graded repair), `d = p₀ + deg q₁`, so `ν > 8 r + p₀ + deg q₁` (harvest R7).
-/

@[expose] public section

open Real

/-- **A long enough waiting depth**: for `L > 1`, `t ≥ 1` and `ν log t / log L ≤ N`,
`L^{-N} ≤ t^{-ν}`. -/
theorem pow_neg_le_rpow_neg_of_le {L t ν N : ℝ} (hL : 1 < L) (ht : 1 ≤ t)
    (hN : ν * Real.log t / Real.log L ≤ N) : L ^ (-N) ≤ t ^ (-ν) := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL
  rw [Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos ht0, Real.exp_le_exp]
  rw [div_le_iff₀ hlogL] at hN
  nlinarith

/-- **The error is a negative power of `t`** (RS18 (4.2)): for `L > 1`, `t ≥ 1`, `C_R ≥ 1`,
`1 ≤ N ≤ R ≤ C_R t^r`, `L^{-N} ≤ t^{-ν}`, `m > 0`, `b, c, d ≥ 0`, an error
`E ≤ C L^{-mN} N^b R^c t^d` obeys `E ≤ C C_R^{b+c} t^{-(m ν - r (b + c) - d)}`. -/
theorem le_mul_rpow_neg_of_pow_neg_le {L t ν N R CR r m b c d C E : ℝ} (hL : 1 < L)
    (ht : 1 ≤ t) (hCR : 1 ≤ CR) (hN : 1 ≤ N) (hNR : N ≤ R) (hR : R ≤ CR * t ^ r)
    (hwait : L ^ (-N) ≤ t ^ (-ν)) (hm : 0 < m) (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hE : E ≤ C * L ^ (-(m * N)) * N ^ b * R ^ c * t ^ d) :
    E ≤ C * CR ^ (b + c) * t ^ (-(m * ν - r * (b + c) - d)) := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by linarith
  have hN0 : 0 < N := by linarith
  have hR0 : 0 < R := by linarith
  have h1 : L ^ (-(m * N)) ≤ t ^ (-(m * ν)) := by
    rw [show -(m * N) = (-N) * m by ring, show -(m * ν) = (-ν) * m by ring,
      Real.rpow_mul hL0.le, Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hL0.le _) hwait hm.le
  have hRt : R ^ (b + c) ≤ (CR * t ^ r) ^ (b + c) :=
    Real.rpow_le_rpow hR0.le hR (by linarith)
  have h2 : N ^ b * R ^ c ≤ R ^ (b + c) := by
    rw [Real.rpow_add hR0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hN0.le hNR hb)
      (Real.rpow_nonneg hR0.le _)
  have h3 : (CR * t ^ r) ^ (b + c) = CR ^ (b + c) * t ^ (r * (b + c)) := by
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
  have hpos := Real.rpow_nonneg ht0.le d
  calc E ≤ C * L ^ (-(m * N)) * N ^ b * R ^ c * t ^ d := hE
    _ = C * L ^ (-(m * N)) * (N ^ b * R ^ c) * t ^ d := by ring
    _ ≤ C * t ^ (-(m * ν)) * (CR ^ (b + c) * t ^ (r * (b + c))) * t ^ d := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC)
          (h2.trans (hRt.trans_eq h3)) (by positivity) (by positivity)) hpos
    _ = C * CR ^ (b + c) * (t ^ (-(m * ν)) * t ^ (r * (b + c)) * t ^ d) := by ring
    _ = C * CR ^ (b + c) * t ^ (-(m * ν - r * (b + c) - d)) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
        ring_nf

/-- **The threshold** (RS18 (4.3)): for `s > 0`, `A ≥ 0`, `ε > 0` and
`t ≥ (A / ε)^{1/s}`, `t ≥ 1`, `A t^{-s} ≤ ε`. -/
theorem le_of_le_mul_rpow_neg {A s t ε : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (hε : 0 < ε)
    (ht : 1 ≤ t) (htA : (A / ε) ^ (1 / s) ≤ t) : A * t ^ (-s) ≤ ε := by
  have ht0 : 0 < t := by linarith
  have hts : A / ε ≤ t ^ s := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hA hε.le) _) htA hs.le
    rwa [← Real.rpow_mul (div_nonneg hA hε.le), one_div_mul_cancel hs.ne', Real.rpow_one] at h
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ht0 s)]
  rw [div_le_iff₀ hε] at hts
  linarith

/-- `log (1 + z) ≤ √z` for `z ≥ 0` (from `e^w ≥ 1 + w + w²/2 + w³/6 ≥ 1 + w²`). -/
theorem Real.log_one_add_le_sqrt {z : ℝ} (hz : 0 ≤ z) : Real.log (1 + z) ≤ √z := by
  set w := √z with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg z
  have hzw : z = w ^ 2 := (Real.sq_sqrt hz).symm
  have hexp := Real.sum_le_exp_of_nonneg hw0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
    pow_one] at hexp
  norm_num at hexp
  have h1 : 1 + z ≤ Real.exp w := by
    rw [hzw]
    nlinarith [sq_nonneg (w - 3 / 2), mul_nonneg hw0 (sq_nonneg (w - 3 / 2))]
  calc Real.log (1 + z) ≤ Real.log (Real.exp w) := Real.log_le_log (by linarith) h1
    _ = w := Real.log_exp w

/-- `log t ≤ t^r / (e r)` for `t > 0`, `r > 0` (from `log y ≤ y / e`). -/
theorem Real.log_le_rpow_div_exp_mul {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Real.log t ≤ t ^ r / (Real.exp 1 * r) := by
  have hy : 0 < t ^ r / Real.exp 1 := by positivity
  have h := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div (Real.rpow_pos_of_pos ht r).ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow ht] at h
  have h2 : r * Real.log t * Real.exp 1 ≤ t ^ r := by
    have := mul_le_mul_of_nonneg_right (show r * Real.log t ≤ t ^ r / Real.exp 1 by linarith)
      (Real.exp_pos 1).le
    rwa [div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at this
  rw [le_div_iff₀ (by positivity)]
  linarith [show Real.log t * (Real.exp 1 * r) = r * Real.log t * Real.exp 1 by ring]

/-- **AM–GM in the threshold window**: `r √(b n) ≤ (n / 2) a + r² b / (2 a)` for `a > 0`. -/
theorem Real.mul_sqrt_mul_le {a b n r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 ≤ n) :
    r * √(b * n) ≤ n / 2 * a + r ^ 2 * b / (2 * a) := by
  have hbn : √(b * n) = √b * √n := Real.sqrt_mul hb n
  have hb2 := Real.sq_sqrt hb
  have hn2 := Real.sq_sqrt hn
  have h := sq_nonneg (r * √b - a * √n)
  have e : (r * √b - a * √n) ^ 2 =
      r ^ 2 * √b ^ 2 - r * (√b * √n) * (2 * a) + a ^ 2 * √n ^ 2 := by ring
  rw [e, hb2, hn2] at h
  have e2 : n / 2 * a + r ^ 2 * b / (2 * a) = (a ^ 2 * n + r ^ 2 * b) / (2 * a) := by
    field_simp
  rw [hbn, e2, le_div_iff₀ (by positivity)]
  linarith

/-- **The threshold window from the failure of the threshold** (RS18 (10.4), the scalar step):
if `(n - 2) a < log C_R + r log t + r b u + r log (1 + b n)` with `r log t ≤ R / e`, `n ≥ 2`,
`R ≥ 1`, then `n ≤ 2 (r/a) b u + (4 + 2 log C_R / a + (r/a)² b + 2 / (e a)) R`. -/
theorem le_of_waiting_fail {n u LT CR r b a Rk : ℝ} (ha : 0 < a) (hr : 0 < r) (hb : 0 ≤ b)
    (hn : 2 ≤ n) (hCR : 1 ≤ CR) (hRk : 1 ≤ Rk) (hLT : r * LT ≤ Rk / Real.exp 1)
    (hfail : (n - 2) * a < Real.log CR + r * LT + r * (b * u) + r * Real.log (1 + b * n)) :
    n ≤ 2 * (r / a) * b * u +
      (4 + 2 * Real.log CR / a + (r / a) ^ 2 * b + 2 / (Real.exp 1 * a)) * Rk := by
  have hln : r * Real.log (1 + b * n) ≤ n / 2 * a + r ^ 2 * b / (2 * a) :=
    (mul_le_mul_of_nonneg_left (Real.log_one_add_le_sqrt (by positivity)) hr.le).trans
      (Real.mul_sqrt_mul_le ha hb (by linarith))
  set S := Real.log CR + Rk / Real.exp 1 + r * b * u + r ^ 2 * b / (2 * a) with hS
  have h1 : (n / 2 - 2) * a < S := by
    rw [hS]
    nlinarith
  have h2 : n / 2 - 2 < S / a := (lt_div_iff₀ ha).2 h1
  have e1 : 2 * (r / a) * b * u + (4 + 2 * Real.log CR / a + (r / a) ^ 2 * b +
      2 / (Real.exp 1 * a)) * Rk - (4 + 2 * (S / a)) =
      (Rk - 1) * (4 + 2 * Real.log CR / a + (r / a) ^ 2 * b) := by
    rw [hS]
    field_simp
    ring
  have h3 : 0 ≤ (Rk - 1) * (4 + 2 * Real.log CR / a + (r / a) ^ 2 * b) := by
    have := Real.log_nonneg hCR
    apply mul_nonneg (by linarith)
    positivity
  linarith
