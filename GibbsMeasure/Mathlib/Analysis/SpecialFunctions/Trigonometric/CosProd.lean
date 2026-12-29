/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Products of cosines over the `n`-th roots of unity

Factoring `z^n - 1 = ∏_{k<n} (z - ζ^k)`, `ζ = e^{2πi/n}`, and pairing each root with its
conjugate gives, for real `x`,

* `Real.prod_range_sq_sub_two_mul_cos_add_one`: `∏_{k<n} (x² - 2x cos(2πk/n) + 1) = (xⁿ - 1)²`;
* `Real.prod_range_two_cosh_sub_two_cos`: `∏_{k<n} (2 cosh ω - 2 cos(2πk/n)) = 4 sinh²(nω/2)`;
* `Real.prod_range_four_sin_sq`: `∏_{k=1}^{n-1} 4 sin²(πk/n) = n²` (from Mathlib's
  `IsPrimitiveRoot.prod_one_sub_pow_eq_order`, `∏_{k=1}^{n-1} (1 - ζ^k) = n`).

These factor the spectrum `2 - 2cos(2πk/n)` of the lattice Laplacian of `ℤ/n`, plain and shifted
by `2cosh ω - 2`. We also record `Real.sinh_mul_le_mul_sinh`: `sinh(τa) ≤ τ sinh a` for
`0 ≤ τ ≤ 1`, `a ≥ 0` (the odd power series has nonnegative coefficients).

## Searches

Mathlib `d13f23b7`: `X_pow_sub_C_eq_prod` (`FieldTheory/KummerExtension`),
`IsPrimitiveRoot.prod_one_sub_pow_eq_order` (`RingTheory/RootsOfUnity/Lemmas`),
`Complex.isPrimitiveRoot_exp`, `Real.hasSum_sinh`; no product formula for cosines or sines over
the roots of unity and no comparison `sinh(τa) ≤ τ sinh a` (searched `prod_sin`, `prod_cos`,
`∏.*cos`, `sinh_mul_le` in `Mathlib/Analysis/SpecialFunctions`).
-/

@[expose] public section

open Finset Polynomial

namespace Real

/-- `∏_{k<n} (z - ζ^k) = zⁿ - 1` for the primitive root `ζ = e^{2πi/n}`. -/
theorem prod_range_sub_exp_two_pi_mul_I_div_pow {n : ℕ} (hn : 0 < n) (z : ℂ) :
    ∏ k ∈ range n, (z - Complex.exp (2 * π * Complex.I / n) ^ k) = z ^ n - 1 := by
  have h := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp n hn.ne') hn
    (one_pow (M := ℂ) n)
  have h' := congrArg (Polynomial.eval z) h
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at h'
  exact h'.symm

theorem exp_two_pi_mul_I_div_pow (n k : ℕ) :
    Complex.exp (2 * π * Complex.I / n) ^ k = Complex.exp ((2 * π * k / n : ℝ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `(x - e^{iθ})(x - e^{-iθ}) = x² - 2x cos θ + 1` for real `x`, `θ`. -/
theorem sub_exp_mul_conj (x θ : ℝ) :
    ((x : ℂ) - Complex.exp (θ * Complex.I)) * (starRingEnd ℂ) ((x : ℂ) -
      Complex.exp (θ * Complex.I)) = ((x ^ 2 - 2 * x * Real.cos θ + 1 : ℝ) : ℂ) := by
  rw [map_sub, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  have hc : Complex.exp (θ * Complex.I) + Complex.exp (θ * -Complex.I) = 2 * Complex.cos θ := by
    rw [Complex.cos, neg_mul, ← mul_neg]
    ring
  have hm : Complex.exp (θ * Complex.I) * Complex.exp (θ * -Complex.I) = 1 := by
    rw [← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero]
  push_cast
  linear_combination (-(x : ℂ)) * hc + hm

/-- **The cosine product over the roots of unity**:
`∏_{k<n} (x² - 2x cos(2πk/n) + 1) = (xⁿ - 1)²` for real `x`. -/
theorem prod_range_sq_sub_two_mul_cos_add_one {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∏ k ∈ range n, (x ^ 2 - 2 * x * Real.cos (2 * π * k / n) + 1) = (x ^ n - 1) ^ 2 := by
  apply Complex.ofReal_injective
  have hp := prod_range_sub_exp_two_pi_mul_I_div_pow hn (x : ℂ)
  have key : ∀ k ∈ range n, (((x ^ 2 - 2 * x * Real.cos (2 * π * k / n) + 1 : ℝ)) : ℂ) =
      ((x : ℂ) - Complex.exp (2 * π * Complex.I / n) ^ k) *
        (starRingEnd ℂ) ((x : ℂ) - Complex.exp (2 * π * Complex.I / n) ^ k) := by
    intro k _
    rw [exp_two_pi_mul_I_div_pow, sub_exp_mul_conj]
  rw [Complex.ofReal_prod, prod_congr rfl key, prod_mul_distrib, ← map_prod, hp]
  simp only [map_sub, map_pow, Complex.conj_ofReal, map_one]
  push_cast
  ring

/-- **The shifted lattice Laplacian on `ℤ/n`**:
`∏_{k<n} (2 cosh ω - 2cos(2πk/n)) = 4 sinh²(nω/2)`. -/
theorem prod_range_two_cosh_sub_two_cos {n : ℕ} (hn : 0 < n) (ω : ℝ) :
    ∏ k ∈ range n, (2 * Real.cosh ω - 2 * Real.cos (2 * π * k / n)) =
      4 * Real.sinh (n * ω / 2) ^ 2 := by
  have hx : 0 < Real.exp ω := Real.exp_pos ω
  have h := prod_range_sq_sub_two_mul_cos_add_one hn (Real.exp ω)
  have hfac : ∀ k ∈ range n, Real.exp ω ^ 2 - 2 * Real.exp ω * Real.cos (2 * π * k / n) + 1 =
      Real.exp ω * (2 * Real.cosh ω - 2 * Real.cos (2 * π * k / n)) := by
    intro k _
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_const, card_range] at h
  have hyx : Real.exp (n * ω / 2) ^ 2 = Real.exp ω ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : Real.sinh (n * ω / 2) = (Real.exp (n * ω / 2) - (Real.exp (n * ω / 2))⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  have hxn : 0 < Real.exp ω ^ n := pow_pos hx n
  have hy : 0 < Real.exp (n * ω / 2) := Real.exp_pos _
  apply mul_left_cancel₀ hxn.ne'
  rw [h, hs, ← hyx]
  field_simp
  ring

/-- **The reduced lattice Laplacian on `ℤ/(n+1)`**: `∏_{k=1}^{n} 4 sin²(πk/(n+1)) = (n+1)²`. -/
theorem prod_range_four_sin_sq (n : ℕ) :
    ∏ k ∈ range n, 4 * Real.sin (π * (k + 1) / (n + 1)) ^ 2 = ((n : ℝ) + 1) ^ 2 := by
  have hμ := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  have h := hμ.prod_one_sub_pow_eq_order
  apply Complex.ofReal_injective
  have key : ∀ k ∈ range n, ((4 * Real.sin (π * (k + 1) / (n + 1)) ^ 2 : ℝ) : ℂ) =
      (1 - Complex.exp (2 * π * Complex.I / ((n + 1 : ℕ) : ℂ)) ^ (k + 1)) *
        (starRingEnd ℂ) (1 - Complex.exp (2 * π * Complex.I / ((n + 1 : ℕ) : ℂ)) ^ (k + 1)) := by
    intro k _
    have h1 := sub_exp_mul_conj 1 (2 * π * ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
    rw [Complex.ofReal_one] at h1
    rw [exp_two_pi_mul_I_div_pow, h1]
    congr 1
    have hθ : 2 * π * ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 2 * (π * (k + 1) / (n + 1)) := by
      push_cast
      ring
    rw [hθ, Real.cos_two_mul, Real.sin_sq]
    ring
  rw [Complex.ofReal_prod, prod_congr rfl key, prod_mul_distrib, ← map_prod, h]
  simp only [map_add, map_natCast, map_one]
  push_cast
  ring

/-- **`sinh(τa) ≤ τ sinh a`** for `0 ≤ τ ≤ 1` and `a ≥ 0`: the power series of `sinh` is odd with
nonnegative coefficients, and `τ^{2k+1} ≤ τ`. -/
theorem sinh_mul_le_mul_sinh {a τ : ℝ} (ha : 0 ≤ a) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    Real.sinh (τ * a) ≤ τ * Real.sinh a := by
  have h1 := Real.hasSum_sinh (τ * a)
  have h2 := (Real.hasSum_sinh a).mul_left τ
  refine hasSum_le (fun k ↦ ?_) h1 h2
  rw [mul_pow, mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _))
  calc τ ^ (2 * k + 1) = τ * τ ^ (2 * k) := by rw [pow_succ, mul_comm]
    _ ≤ τ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hτ0 hτ1) hτ0
    _ = τ := mul_one τ

end Real
