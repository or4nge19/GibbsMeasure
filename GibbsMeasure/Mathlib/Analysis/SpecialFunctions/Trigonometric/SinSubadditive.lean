/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The triangle inequality for `|sin|` and for `√(∑ sin²)`

We use Mathlib’s triangle inequality for the absolute sine to prove the second inequality below.

* `Real.abs_sin_add_le`: `|sin (x + y)| ≤ |sin x| + |sin y|`;
* `Real.sqrt_sum_sin_sq_add_le`: for finite families,
  `√(∑ sin² (xᵢ + yᵢ)) ≤ √(∑ sin² xᵢ) + √(∑ sin² yᵢ)` (the first inequality and Minkowski's
  inequality, through `Finset.sum_mul_sq_le_sq_mul_sq`);
* `Real.cos_two_pi_mul_mod_div`: `cos (2π (k % M) / M) = cos (2π k / M)`.

At `xᵢ = pᵢ / 2` the second one is the subadditivity `𝗌(p + p') ≤ 𝗌(p) + 𝗌(p')` of the lattice
symbol `𝗌(p) = (∑ᵢ 4 sin² (pᵢ / 2))^{1/2}` (QED3 supplement, Theorem 5.14 Step 6).
-/

@[expose] public section

open Finset

namespace Real

/-- **`√(∑ sin²)` is subadditive**: `√(∑ sin² (xᵢ + yᵢ)) ≤ √(∑ sin² xᵢ) + √(∑ sin² yᵢ)`, by
`Real.abs_sin_add_le` and Minkowski's inequality for `aᵢ = |sin xᵢ|`, `bᵢ = |sin yᵢ|`. -/
theorem sqrt_sum_sin_sq_add_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    √(∑ i ∈ s, sin (x i + y i) ^ 2) ≤ √(∑ i ∈ s, sin (x i) ^ 2) + √(∑ i ∈ s, sin (y i) ^ 2) := by
  set a : ι → ℝ := fun i ↦ |sin (x i)|
  set b : ι → ℝ := fun i ↦ |sin (y i)|
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (a i)
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg (b i)
  have hcs : ∑ i ∈ s, a i * b i ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i ^ 2) := by
    rw [← sqrt_mul hA]
    calc ∑ i ∈ s, a i * b i ≤ |∑ i ∈ s, a i * b i| := le_abs_self _
      _ = √((∑ i ∈ s, a i * b i) ^ 2) := (sqrt_sq_eq_abs _).symm
      _ ≤ √((∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2) :=
          sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq s a b)
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + ∑ i ∈ s, b i ^ 2 + 2 * ∑ i ∈ s, a i * b i := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hsq : (√(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2)) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + ∑ i ∈ s, b i ^ 2 +
        2 * (√(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i ^ 2)) := by
    rw [add_sq, sq_sqrt hA, sq_sqrt hB]
    ring
  have hle : ∑ i ∈ s, sin (x i + y i) ^ 2 ≤
      (√(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2)) ^ 2 := by
    have hpt : ∑ i ∈ s, sin (x i + y i) ^ 2 ≤ ∑ i ∈ s, (a i + b i) ^ 2 :=
      sum_le_sum fun i _ ↦ by
        rw [← sq_abs (sin (x i + y i))]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_add_le (x i) (y i)) 2
    rw [hsq]
    linarith
  have ha2 : ∑ i ∈ s, a i ^ 2 = ∑ i ∈ s, sin (x i) ^ 2 :=
    sum_congr rfl fun i _ ↦ sq_abs (sin (x i))
  have hb2 : ∑ i ∈ s, b i ^ 2 = ∑ i ∈ s, sin (y i) ^ 2 :=
    sum_congr rfl fun i _ ↦ sq_abs (sin (y i))
  calc √(∑ i ∈ s, sin (x i + y i) ^ 2) ≤
        √((√(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2)) ^ 2) := sqrt_le_sqrt hle
    _ = √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2) :=
        sqrt_sq (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    _ = √(∑ i ∈ s, sin (x i) ^ 2) + √(∑ i ∈ s, sin (y i) ^ 2) := by rw [ha2, hb2]

/-- **`cos (2π k / M)` depends on `k` modulo `M`**: `cos (2π (k % M) / M) = cos (2π k / M)`. -/
theorem cos_two_pi_mul_mod_div {M : ℕ} [NeZero M] (k : ℕ) :
    Real.cos (2 * π * ((k % M : ℕ) : ℝ) / M) = Real.cos (2 * π * (k : ℝ) / M) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hk : (k : ℝ) = ((k % M : ℕ) : ℝ) + M * ((k / M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k M).symm
  have he : 2 * π * (((k % M : ℕ) : ℝ) + M * ((k / M : ℕ) : ℝ)) / M =
      2 * π * ((k % M : ℕ) : ℝ) / M + ((k / M : ℕ) : ℝ) * (2 * π) := by
    rw [mul_add, add_div, mul_left_comm (2 * π) (M : ℝ), mul_div_cancel_left₀ _ hM]
    ring
  rw [hk, he, Real.cos_add_nat_mul_two_pi]

end Real
