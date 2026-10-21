/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Moments of the Gaussian `e^{-|u|²}`

The moments `∫ xⁿ e^{-x²} dx` on `ℝ`: `Γ(k + 1/2)` for `n = 2k`
(`integral_pow_two_mul_mul_exp_neg_sq`) and `0` for odd `n` (`integral_pow_odd_mul_exp_neg_sq`); in
particular `√π`, `√π/2`, `3√π/4` for `n = 0, 2, 4`. On `ℝ^ι` the monomial moments factor:
`∫ ∏ᵢ uᵢ^{nᵢ} e^{-|u|²} du = ∏ᵢ ∫ x^{nᵢ} e^{-x²} dx` (`integral_prod_pow_mul_exp_neg_sum_sq`).

These are the Gaussian moments of the large-time asymptotics of lattice heat integrals
(`exists_abs_integral_brillouinZone_sub_le`). Searched: Mathlib at the pin (`integral_gaussian`,
`integral_rpow_mul_exp_neg_mul_rpow`, `Real.Gamma_nat_add_half`; no polynomial moments of the
Gaussian on `ℝ` or `ℝⁿ` in Lebesgue form).
-/

@[expose] public section

open MeasureTheory Real Set

/-- **The even moments of `e^{-x²}`**: `∫ x^{2k} e^{-x²} dx = Γ(k + 1/2)`. -/
theorem integral_pow_two_mul_mul_exp_neg_sq (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) * exp (-x ^ 2) = Gamma (k + 1 / 2) := by
  have hf : ∫ x : ℝ, x ^ (2 * k) * exp (-x ^ 2) =
      ∫ x : ℝ, (fun y : ℝ ↦ y ^ (2 * k) * exp (-y ^ 2)) |x| := by
    congr 1
    funext x
    simp only [pow_mul, sq_abs]
  rw [hf, integral_comp_abs (f := fun y : ℝ ↦ y ^ (2 * k) * exp (-y ^ 2))]
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2 * k) two_pos
    (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have hset : ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * exp (-x ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ ((2 * k : ℕ) : ℝ) * exp (-x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [rpow_natCast]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hset]
  push_cast at h ⊢
  rw [h]
  ring_nf

/-- **The odd moments of `e^{-x²}` vanish.** -/
theorem integral_pow_odd_mul_exp_neg_sq (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * exp (-x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ ↦ x ^ (2 * k + 1) * exp (-x ^ 2)) volume
  have hodd (x : ℝ) :
      (-x) ^ (2 * k + 1) * exp (-(-x) ^ 2) = -(x ^ (2 * k + 1) * exp (-x ^ 2)) := by
    rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq, neg_mul]
  simp only [hodd, integral_neg] at h
  linarith

theorem integral_exp_neg_sq : ∫ x : ℝ, exp (-x ^ 2) = √π := by
  simpa using integral_gaussian 1

theorem integral_sq_mul_exp_neg_sq : ∫ x : ℝ, x ^ 2 * exp (-x ^ 2) = √π / 2 := by
  have h := integral_pow_two_mul_mul_exp_neg_sq 1
  rw [Real.Gamma_nat_add_half] at h
  norm_num [Nat.doubleFactorial] at h
  rw [h]

theorem integral_pow_four_mul_exp_neg_sq : ∫ x : ℝ, x ^ 4 * exp (-x ^ 2) = 3 * √π / 4 := by
  have h := integral_pow_two_mul_mul_exp_neg_sq 2
  rw [Real.Gamma_nat_add_half] at h
  norm_num [Nat.doubleFactorial] at h
  rw [h]

/-- **Moments on `ℝ^ι` factor**: `∫ ∏ᵢ uᵢ^{nᵢ} e^{-|u|²} du = ∏ᵢ ∫ x^{nᵢ} e^{-x²} dx`. -/
theorem integral_prod_pow_mul_exp_neg_sum_sq {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    ∫ u : ι → ℝ, (∏ i, u i ^ n i) * exp (-∑ i, u i ^ 2) =
      ∏ i, ∫ x : ℝ, x ^ n i * exp (-x ^ 2) := by
  have h : (fun u : ι → ℝ ↦ (∏ i, u i ^ n i) * exp (-∑ i, u i ^ 2)) =
      fun u ↦ ∏ i, (u i ^ n i * exp (-u i ^ 2)) := by
    funext u
    rw [Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, exp_sum]
  rw [h]
  exact integral_fintype_prod_volume_eq_prod (fun i x ↦ x ^ n i * exp (-x ^ 2))
