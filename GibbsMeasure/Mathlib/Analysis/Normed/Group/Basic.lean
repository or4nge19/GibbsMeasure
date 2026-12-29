/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Squared triangle inequalities in seminormed groups

* `norm_sub_sq_le_two_mul_add`: `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`.
* `norm_add_add_sq_le`: `‖a + b + c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)`.
* `sum_norm_sub_sq_le_two_mul_add`: the summed form `∑ ‖aᵢ - bᵢ‖² ≤ 2 ∑ ‖aᵢ‖² + 2 ∑ ‖bᵢ‖²`.
* `sum_norm_sub_sq_le_add_sq_mul`: Minkowski in `ℓ²` with bounds, `∑ ‖aᵢ‖² ≤ α² F` and
  `∑ ‖bᵢ‖² ≤ β² F` give `∑ ‖aᵢ - bᵢ‖² ≤ (α + β)² F`.

Searched (pin `d13f23b7`): `add_sq_le` (`(a + b)² ≤ 2 (a² + b²)` in ordered rings,
`Mathlib/Algebra/Order/Ring/Basic.lean`), `rg "‖ ^ 2 ≤ 2 \*"`: no normed version. Minkowski for
finite sums is `NNReal.Lp_add_le`, `Real.Lp_add_le` (`Mathlib/Analysis/MeanInequalities`, in
`rpow` form); the squared form here uses only Cauchy–Schwarz `Finset.sum_mul_sq_le_sq_mul_sq`.
-/

@[expose] public section

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
theorem norm_sub_sq_le_two_mul_add (a b : E) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := mul_self_le_mul_self (norm_nonneg _) (norm_sub_le a b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- `‖a + b + c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)`. -/
theorem norm_add_add_sq_le (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le a b])
  have h2 := mul_self_le_mul_self (norm_nonneg _) h
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- `∑ ‖aᵢ - bᵢ‖² ≤ 2 ∑ ‖aᵢ‖² + 2 ∑ ‖bᵢ‖²`. -/
theorem sum_norm_sub_sq_le_two_mul_add {ι : Type*} (t : Finset ι) (a b : ι → E) :
    ∑ i ∈ t, ‖a i - b i‖ ^ 2 ≤ 2 * ∑ i ∈ t, ‖a i‖ ^ 2 + 2 * ∑ i ∈ t, ‖b i‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ norm_sub_sq_le_two_mul_add _ _

/-- **The squared triangle inequality in `ℓ²(t)` with bounds** (Minkowski): if
`∑ ‖aᵢ‖² ≤ α² F` and `∑ ‖bᵢ‖² ≤ β² F` with `α, β ≥ 0`, then `∑ ‖aᵢ - bᵢ‖² ≤ (α + β)² F`. -/
theorem sum_norm_sub_sq_le_add_sq_mul {ι : Type*} (t : Finset ι) {a b : ι → E} {α β F : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : ∑ i ∈ t, ‖a i‖ ^ 2 ≤ α ^ 2 * F)
    (hb : ∑ i ∈ t, ‖b i‖ ^ 2 ≤ β ^ 2 * F) :
    ∑ i ∈ t, ‖a i - b i‖ ^ 2 ≤ (α + β) ^ 2 * F := by
  set A := ∑ i ∈ t, ‖a i‖ ^ 2
  set B := ∑ i ∈ t, ‖b i‖ ^ 2
  set P := ∑ i ∈ t, ‖a i‖ * ‖b i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCS : P ^ 2 ≤ A * B := Finset.sum_mul_sq_le_sq_mul_sq t (fun i ↦ ‖a i‖) fun i ↦ ‖b i‖
  have hF : ∀ {γ : ℝ}, 0 ≤ γ → 0 ≤ γ ^ 2 * F → 0 ≤ γ * F := fun {γ} hγ h ↦ by
    rcases hγ.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · exact (mul_nonneg_iff_of_pos_left h0).1 (by nlinarith)
  have hX : 0 ≤ α * β * F := by
    rw [mul_right_comm]
    exact mul_nonneg (hF hα (hA.trans ha)) hβ
  have hPX : P ≤ α * β * F := by
    have h1 : A * B ≤ (α ^ 2 * F) * (β ^ 2 * F) := mul_le_mul ha hb hB (hA.trans ha)
    have h2 : P ^ 2 ≤ (α * β * F) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hP hX two_ne_zero).1 h2
  calc ∑ i ∈ t, ‖a i - b i‖ ^ 2 ≤ ∑ i ∈ t, (‖a i‖ + ‖b i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ = A + 2 * P + B := by
        simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, A, B, P]
    _ ≤ (α + β) ^ 2 * F := by nlinarith
