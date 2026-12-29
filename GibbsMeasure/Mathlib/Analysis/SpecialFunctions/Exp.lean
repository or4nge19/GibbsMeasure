/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Products of Neumann factors are bounded by an exponential

* `Real.inv_one_sub_le_exp_two_mul`: `(1 - t)⁻¹ ≤ exp (2 t)` for `0 ≤ t ≤ 1 / 2`
  (`(1 - t)⁻¹ = 1 + t / (1 - t) ≤ exp (t / (1 - t))`, `Real.add_one_le_exp`, and
  `t / (1 - t) ≤ 2 t`);
* `Real.prod_inv_one_sub_le_exp_two_mul`: `∏ (1 - θ_i)⁻¹ ≤ exp (2 σ)` for `0 ≤ θ_i ≤ 1 / 2` and
  `∑ θ_i ≤ σ`: a product of Neumann bounds with summable defects is bounded independently of the
  number of factors.
-/

@[expose] public section

open Finset

namespace Real

/-- **`(1 - t)⁻¹ ≤ exp (2 t)` for `0 ≤ t ≤ 1 / 2`.** -/
theorem inv_one_sub_le_exp_two_mul {t : ℝ} (h₀ : 0 ≤ t) (h : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ exp (2 * t) := by
  have hpos : 0 < 1 - t := by linarith
  have e : (1 - t)⁻¹ = t / (1 - t) + 1 := by
    field_simp
    ring
  have h₂ : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ hpos]
    nlinarith
  rw [e]
  exact (add_one_le_exp _).trans (exp_le_exp.2 h₂)

/-- **A product of Neumann factors with summable defects** is bounded by an exponential:
`∏_{i ∈ s} (1 - θ_i)⁻¹ ≤ exp (2 σ)` for `0 ≤ θ_i ≤ 1 / 2` and `∑_{i ∈ s} θ_i ≤ σ`. -/
theorem prod_inv_one_sub_le_exp_two_mul {α : Type*} (s : Finset α) {θ : α → ℝ} {σ : ℝ}
    (h₀ : ∀ i ∈ s, 0 ≤ θ i) (h : ∀ i ∈ s, θ i ≤ 1 / 2) (hσ : ∑ i ∈ s, θ i ≤ σ) :
    ∏ i ∈ s, (1 - θ i)⁻¹ ≤ exp (2 * σ) := by
  calc ∏ i ∈ s, (1 - θ i)⁻¹ ≤ ∏ i ∈ s, exp (2 * θ i) :=
        prod_le_prod₀ (fun i hi ↦ inv_nonneg.2 (by linarith [h i hi]))
          fun i hi ↦ inv_one_sub_le_exp_two_mul (h₀ i hi) (h i hi)
    _ = exp (2 * ∑ i ∈ s, θ i) := by rw [← exp_sum, mul_sum]
    _ ≤ exp (2 * σ) := exp_le_exp.2 (by linarith)

end Real
