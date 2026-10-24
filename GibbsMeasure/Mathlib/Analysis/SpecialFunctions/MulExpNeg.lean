/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary bounds for `s e^{-κ s}`

From `Real.mul_exp_neg_le_exp_neg_one` (`y e^{-y} ≤ e^{-1}`):

* `Real.mul_exp_neg_mul_le`: `s e^{-κ s} ≤ (e κ)⁻¹` for `κ > 0`;
* `Real.add_mul_exp_neg_mul_le`: `(D + c) e^{-κ D} ≤ (c + 2 (e κ)⁻¹) e^{-κ D / 2}` for `D, c ≥ 0`;
* `Real.add_one_mul_exp_neg_mul_le`: `(1 + M) e^{-κ M} ≤ 1 + (e κ)⁻¹` for `M ≥ 0`;
* `Real.exp_neg_div_le_exp_neg_half_mul`: `e^{-q / λ} ≤ e^{-q / 2} λ` for `q ≥ 1`, `0 < λ ≤ 1`
  (a tail `e^{-q/λ}` is a power of the scale `λ`).
-/

@[expose] public section

namespace Real

/-- `s e^{-κ s} ≤ (e κ)⁻¹` for `κ > 0`. -/
theorem mul_exp_neg_mul_le {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    s * exp (-(κ * s)) ≤ (exp 1 * κ)⁻¹ := by
  have h := mul_exp_neg_le_exp_neg_one (κ * s)
  calc s * exp (-(κ * s)) = κ⁻¹ * (κ * s * exp (-(κ * s))) := by field_simp
    _ ≤ κ⁻¹ * exp (-1) := by gcongr
    _ = (exp 1 * κ)⁻¹ := by rw [exp_neg, mul_inv, mul_comm]

/-- `(D + c) e^{-κ D} ≤ (c + 2 (e κ)⁻¹) e^{-κ D / 2}` for `D, c ≥ 0`, `κ > 0`. -/
theorem add_mul_exp_neg_mul_le {κ D c : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D) (hc : 0 ≤ c) :
    (D + c) * exp (-(κ * D)) ≤ (c + 2 * (exp 1 * κ)⁻¹) * exp (-(κ / 2 * D)) := by
  have hsplit : exp (-(κ * D)) = exp (-(κ / 2 * D)) * exp (-(κ / 2 * D)) := by
    rw [← exp_add]
    ring_nf
  have h1 := mul_exp_neg_mul_le (half_pos hκ) D
  have h2 : exp (-(κ / 2 * D)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have h3 : (exp 1 * (κ / 2))⁻¹ = 2 * (exp 1 * κ)⁻¹ := by
    field_simp
  rw [h3] at h1
  have he := (exp_pos (-(κ / 2 * D))).le
  rw [hsplit, add_mul, add_mul]
  calc D * (exp (-(κ / 2 * D)) * exp (-(κ / 2 * D))) +
        c * (exp (-(κ / 2 * D)) * exp (-(κ / 2 * D)))
      = D * exp (-(κ / 2 * D)) * exp (-(κ / 2 * D)) +
        c * exp (-(κ / 2 * D)) * exp (-(κ / 2 * D)) := by ring
    _ ≤ 2 * (exp 1 * κ)⁻¹ * exp (-(κ / 2 * D)) + c * 1 * exp (-(κ / 2 * D)) := by
        gcongr
    _ = _ := by ring

/-- `(1 + M) e^{-κ M} ≤ 1 + (e κ)⁻¹` for `M ≥ 0`, `κ > 0`. -/
theorem add_one_mul_exp_neg_mul_le {κ M : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M) :
    (1 + M) * exp (-(κ * M)) ≤ 1 + (exp 1 * κ)⁻¹ := by
  have h1 := mul_exp_neg_mul_le hκ M
  have h2 : exp (-(κ * M)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  rw [add_mul, one_mul]
  exact add_le_add h2 h1

/-- **A tail is a power of the scale**: `e^{-q / λ} ≤ e^{-q / 2} λ` for `q ≥ 1`, `0 < λ ≤ 1`. -/
theorem exp_neg_div_le_exp_neg_half_mul {q l : ℝ} (hq : 1 ≤ q) (hl : 0 < l) (hl1 : l ≤ 1) :
    exp (-(q / l)) ≤ exp (-(q / 2)) * l := by
  have hsplit : exp (-(q / l)) = exp (-(q / (2 * l))) * exp (-(q / (2 * l))) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have hA : exp (-(q / (2 * l))) ≤ exp (-(q / 2)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hB : exp (-(q / (2 * l))) ≤ l := by
    have h := mul_exp_neg_mul_le (by linarith : (0 : ℝ) < q / 2) l⁻¹
    have he : 2 < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
    have hle : (exp 1 * (q / 2))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      nlinarith
    have e : q / 2 * l⁻¹ = q / (2 * l) := by field_simp
    rw [e] at h
    have h' : l⁻¹ * exp (-(q / (2 * l))) ≤ 1 := h.trans hle
    calc exp (-(q / (2 * l))) = l * (l⁻¹ * exp (-(q / (2 * l)))) := by field_simp
      _ ≤ l * 1 := by gcongr
      _ = l := mul_one l
  rw [hsplit]
  exact mul_le_mul hA hB (exp_pos _).le (exp_pos _).le

end Real
