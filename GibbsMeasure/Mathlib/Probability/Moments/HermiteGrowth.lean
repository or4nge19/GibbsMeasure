/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.Hermite
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Polynomial growth of the variance-scaled Hermite polynomials

* `abs_le_one_add_sq`, `abs_pow_le_one_add_sq_pow`: `|x|ʲ ≤ (1 + x²)ⁿ` for `j ≤ n`;
* `exists_abs_scaledHermite_le`: `|Hₙ(x; v)| ≤ B (1 + x²)ⁿ`;
* `one_add_sq_pow_le_exp`: `(1 + x²)ᵐ ≤ t⁻ᵐ e^{m t x²}` for `0 < t ≤ 1`.

Together: a polynomial of a Gaussian-dominated linear form is dominated by an arbitrarily small
Gaussian exponential of the form.
-/

@[expose] public section

open Finset

theorem abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]

theorem abs_pow_le_one_add_sq_pow {j n : ℕ} (h : j ≤ n) (x : ℝ) : |x| ^ j ≤ (1 + x ^ 2) ^ n :=
  (pow_le_pow_left₀ (abs_nonneg x) (abs_le_one_add_sq x) j).trans
    (pow_le_pow_right₀ (by nlinarith [sq_nonneg x]) h)

/-- **Polynomial growth of `Hₙ(·; v)`**: `|Hₙ(x; v)| ≤ B (1 + x²)ⁿ`. -/
theorem ProbabilityTheory.exists_abs_scaledHermite_le (n : ℕ) (v : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ x, |scaledHermite n v x| ≤ B * (1 + x ^ 2) ^ n := by
  refine ⟨∑ i ∈ range (n + 1), |(n.choose i : ℝ) *
      iteratedDeriv i (fun t : ℝ ↦ Real.exp (-v * t ^ 2 / 2)) 0|,
    sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
  rw [ProbabilityTheory.scaledHermite, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul _ (x ^ (n - i)), abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add_sq_pow (Nat.sub_le n i) x) (abs_nonneg _)

/-- `(1 + x²)ᵐ ≤ t⁻ᵐ e^{m t x²}` for `0 < t ≤ 1`, from `1 + y ≤ eʸ`. -/
theorem one_add_sq_pow_le_exp {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (m : ℕ) (x : ℝ) :
    (1 + x ^ 2) ^ m ≤ (t ^ m)⁻¹ * Real.exp (m * t * x ^ 2) := by
  have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  have h1 : 1 + x ^ 2 ≤ t⁻¹ * Real.exp (t * x ^ 2) :=
    calc 1 + x ^ 2 ≤ t⁻¹ * (t * x ^ 2 + 1) := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, mul_one]; linarith
      _ ≤ t⁻¹ * Real.exp (t * x ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  calc (1 + x ^ 2) ^ m ≤ (t⁻¹ * Real.exp (t * x ^ 2)) ^ m :=
        pow_le_pow_left₀ (by positivity) h1 m
    _ = (t ^ m)⁻¹ * Real.exp (m * t * x ^ 2) := by
        rw [mul_pow, inv_pow, ← Real.exp_nat_mul, mul_assoc]
