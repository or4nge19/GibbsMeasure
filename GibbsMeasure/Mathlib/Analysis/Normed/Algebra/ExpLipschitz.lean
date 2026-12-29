/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The exponential of a Banach algebra is locally Lipschitz

In a Banach algebra `𝔸`:

* `NormedSpace.norm_exp_sub_exp_le` (real algebras; complex ones through
  `NormedAlgebra.complexToReal`): `‖exp b - exp a‖ ≤ e^{max ‖a‖ ‖b‖} ‖b - a‖`, from
  `b^{n+1} - a^{n+1} = b (b^n - a^n) + (b - a) a^n`;
  no condition on `‖1‖`, since the powers are only ever multiplied by `b - a`
  (`norm_pow_mul_le`, `norm_mul_pow_le`, `norm_pow_succ_sub_pow_succ_le`);
* `NormedSpace.norm_exp_le_exp_norm`: `‖exp x‖ ≤ e^{‖x‖}` in a complete normed `ℚ`-algebra with
  `‖1‖ ≤ 1` (in particular for `NormOneClass`, `NormedSpace.norm_exp_le_exp_norm'`), by
  comparing the exponential series term by term; real and complex algebras through
  `NormedAlgebra.restrictScalars ℚ`.

Intended home: `Mathlib/Analysis/Normed/Algebra/Exponential.lean`.

## Searches

Mathlib `d13f23b7` has `Complex.norm_exp_le_exp_norm` (on `ℂ`) and the derivative of `exp`
(`hasFDerivAt_exp_zero`, `hasStrictFDerivAt_exp`), but no Lipschitz bound and no norm bound for
`NormedSpace.exp` in a Banach algebra.
-/

@[expose] public section

open Finset

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- `‖b^k y‖ ≤ ‖b‖^k ‖y‖`, with no condition on `‖1‖`. -/
theorem norm_pow_mul_le (b y : 𝔸) (k : ℕ) : ‖b ^ k * y‖ ≤ ‖b‖ ^ k * ‖y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- `‖y a^m‖ ≤ ‖y‖ ‖a‖^m`, with no condition on `‖1‖`. -/
theorem norm_mul_pow_le (y a : 𝔸) (m : ℕ) : ‖y * a ^ m‖ ≤ ‖y‖ * ‖a‖ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- `‖b^{n+1} - a^{n+1}‖ ≤ (n + 1) max(‖a‖, ‖b‖)^n ‖b - a‖`. -/
theorem norm_pow_succ_sub_pow_succ_le (a b : 𝔸) (n : ℕ) :
    ‖b ^ (n + 1) - a ^ (n + 1)‖ ≤ (n + 1) * max ‖a‖ ‖b‖ ^ n * ‖b - a‖ := by
  set M := max ‖a‖ ‖b‖ with hM
  have hM0 : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  have hd0 : 0 ≤ ‖b - a‖ := norm_nonneg _
  induction n with
  | zero => simp
  | succ n ih =>
    have e : b ^ (n + 2) - a ^ (n + 2) =
        b * (b ^ (n + 1) - a ^ (n + 1)) + (b - a) * a ^ (n + 1) := by
      rw [pow_succ' b (n + 1), pow_succ' a (n + 1), mul_sub, sub_mul]
      abel
    rw [e]
    have h₁ : ‖b * (b ^ (n + 1) - a ^ (n + 1))‖ ≤ M * ((n + 1) * M ^ n * ‖b - a‖) :=
      (norm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) ih (norm_nonneg _) hM0)
    have h₂ : ‖(b - a) * a ^ (n + 1)‖ ≤ ‖b - a‖ * M ^ (n + 1) :=
      (norm_mul_pow_le _ _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) _) hd0)
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    push_cast
    ring

namespace NormedSpace

section Real

variable [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The exponential is locally Lipschitz**: `‖exp b - exp a‖ ≤ e^{max ‖a‖ ‖b‖} ‖b - a‖`. -/
theorem norm_exp_sub_exp_le (a b : 𝔸) :
    ‖exp b - exp a‖ ≤ Real.exp (max ‖a‖ ‖b‖) * ‖b - a‖ := by
  set M := max ‖a‖ ‖b‖ with hM
  have hs := (hasSum_nat_add_iff' 1).2
    ((exp_series_hasSum_exp' (𝕂 := ℝ) b).sub (exp_series_hasSum_exp' (𝕂 := ℝ) a))
  have h0 : ∑ i ∈ range 1, ((i.factorial : ℝ)⁻¹ • b ^ i - (i.factorial : ℝ)⁻¹ • a ^ i) = 0 := by
    simp
  rw [h0, sub_zero] at hs
  have hr := (exp_series_hasSum_exp' (𝕂 := ℝ) M).mul_right ‖b - a‖
  rw [← congrFun Real.exp_eq_exp_ℝ M] at hr
  refine hs.norm_le_of_bounded hr fun n ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  have h := norm_pow_succ_sub_pow_succ_le a b n
  have hfac : ((n + 1).factorial : ℝ)⁻¹ * (n + 1) = (n.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  calc ((n + 1).factorial : ℝ)⁻¹ * ‖b ^ (n + 1) - a ^ (n + 1)‖
      ≤ ((n + 1).factorial : ℝ)⁻¹ * ((n + 1) * M ^ n * ‖b - a‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (n.factorial : ℝ)⁻¹ * M ^ n * ‖b - a‖ := by rw [← hfac]; ring

end Real

section Rat

variable [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

open scoped Nat in
/-- **The exponential is bounded by the exponential of the norm** when `‖1‖ ≤ 1`:
`‖exp x‖ ≤ e^{‖x‖}`, comparing the exponential series term by term (`‖x^n‖ ≤ ‖x‖^n`, the term
`n = 0` by `‖1‖ ≤ 1`). Complex and real algebras through `NormedAlgebra.restrictScalars ℚ`. -/
theorem norm_exp_le_exp_norm (h1 : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  refine (exp_series_hasSum_exp' (𝕂 := ℚ) x).norm_le_of_bounded
    (g := fun n ↦ (n !⁻¹ : ℝ) • ‖x‖ ^ n) ?_ fun n ↦ ?_
  · rw [Real.exp_eq_exp_ℝ]
    exact exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  · rw [norm_smul, smul_eq_mul]
    have hpow : ‖x ^ n‖ ≤ ‖x‖ ^ n := by
      rcases n with _ | n
      · simpa using h1
      · exact norm_pow_le' x (Nat.succ_pos n)
    refine mul_le_mul (le_of_eq ?_) hpow (norm_nonneg _) (by positivity)
    rw [← Rat.norm_cast_real]
    simp

/-- `‖exp x‖ ≤ e^{‖x‖}` in a Banach algebra with `‖1‖ = 1`. -/
theorem norm_exp_le_exp_norm' [NormOneClass 𝔸] (x : 𝔸) : ‖exp x‖ ≤ Real.exp ‖x‖ :=
  norm_exp_le_exp_norm norm_one.le x

end Rat

end NormedSpace
