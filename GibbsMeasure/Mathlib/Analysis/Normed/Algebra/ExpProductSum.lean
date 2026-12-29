/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# A product of exponentials against the exponential of the sum

YM3/YM3_main.tex @5d883a6, proof of Lemma I-10-97 (L6160–6170): "We use the elementary
exponential-product estimate `|e^{X_1} ⋯ e^{X_q} - e^{X_1 + ⋯ + X_q}| ≤ 2σ²`, `σ = ∑_j |X_j| ≤ 1`,
`q ≤ 4`. Indeed, multiplying the exponential series bounds the remainder after its constant and
linear terms by `e^σ - 1 - σ ≤ σ²`; the exponential of the sum has the same bound."

* `NormedSpace.norm_list_prod_exp_sub_exp_sum_le`: the estimate, in every real Banach algebra and
  for lists of every length (the source's `q ≤ 4` is not used), from
  `NormedSpace.norm_prod_exp_sub_one_sub_sum_le` and `Real.abs_exp_sub_one_sub_id_le`.
-/

@[expose] public section

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The exponential-product estimate** (YM3 proof of I-10-97, L6160–6170):
`‖exp x₁ ⋯ exp x_q - exp (x₁ + ⋯ + x_q)‖ ≤ 2σ²` for `σ = ∑ ‖xᵢ‖ ≤ 1`. -/
theorem norm_list_prod_exp_sub_exp_sum_le (l : List 𝔸) (hl : (l.map (‖·‖)).sum ≤ 1) :
    ‖(l.map exp).prod - exp l.sum‖ ≤ 2 * (l.map (‖·‖)).sum ^ 2 := by
  set σ := (l.map (‖·‖)).sum with hσ
  have hσ0 : 0 ≤ σ := List.sum_nonneg fun a ha ↦ by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact norm_nonneg b
  have hsum (l : List 𝔸) : ‖l.sum‖ ≤ (l.map (‖·‖)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
  have hS : ‖l.sum‖ ≤ σ := hsum l
  -- `t ↦ e^t - 1 - t` is monotone on `[0, ∞)`
  have hmono : Real.exp ‖l.sum‖ - 1 - ‖l.sum‖ ≤ Real.exp σ - 1 - σ := by
    have h1 := Real.add_one_le_exp (σ - ‖l.sum‖)
    have h2 : Real.exp σ = Real.exp ‖l.sum‖ * Real.exp (σ - ‖l.sum‖) := by
      rw [← Real.exp_add, add_sub_cancel]
    have h3 : 1 ≤ Real.exp ‖l.sum‖ := Real.one_le_exp (norm_nonneg _)
    have h4 : 0 ≤ σ - ‖l.sum‖ := by linarith
    nlinarith
  have hsq : Real.exp σ - 1 - σ ≤ σ ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := σ) (by rw [abs_of_nonneg hσ0]; exact hl)
    exact (le_abs_self _).trans h
  have h1 := norm_prod_exp_sub_one_sub_sum_le l
  have h2 := norm_exp_sub_one_sub_le l.sum
  have he : (l.map exp).prod - exp l.sum =
      ((l.map exp).prod - 1 - l.sum) - (exp l.sum - 1 - l.sum) := by abel
  rw [he]
  calc ‖((l.map exp).prod - 1 - l.sum) - (exp l.sum - 1 - l.sum)‖
      ≤ ‖(l.map exp).prod - 1 - l.sum‖ + ‖exp l.sum - 1 - l.sum‖ := norm_sub_le _ _
    _ ≤ (Real.exp σ - 1 - σ) + (Real.exp σ - 1 - σ) := add_le_add h1 (h2.trans hmono)
    _ ≤ 2 * σ ^ 2 := by linarith

end NormedSpace
