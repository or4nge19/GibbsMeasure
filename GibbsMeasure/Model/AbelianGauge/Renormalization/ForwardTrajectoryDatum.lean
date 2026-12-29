/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ForwardTrajectory

/-!
# A datum for slope one

`AbelianGauge.forwardTrajectory_slope_one_datum`: every hypothesis of
`AbelianGauge.forwardTrajectory_slope_one` holds at one displayed datum, and the mass difference
at the level `k = 2` is not zero. The datum: level spaces `ℝ`, `L = 4`, `c = 1`, the weights
`w_j^m = w_j^E = 1`, `κ_j = 1/32`, the extracted mass `m(E) = E/64`, the step map
`Φ_j(m, E) = E/16 + m/64` and the initial masses `1/8` and `0`.
-/

@[expose] public section

namespace AbelianGauge

/-- **The hypotheses of slope one hold together at a displayed datum** (QED3_supplement.tex
4c4750b, Proposition 6.3 (a)): with level spaces `ℝ`, `L = 4`, `c = 1`, unit weights,
`κ_j = 1/32`, `m(E) = E/64`, `Φ_j(m, E) = E/16 + m/64`, `k = 2` and the initial masses `1/8`
and `0`, every hypothesis of `forwardTrajectory_slope_one` holds (as the conjuncts, in order), and
the left side of its conclusion is `m_2 - m'_2 = 2 + 1/8192 ≠ 0`. The weights are constant; the
datum does not show `θ ≠ 0`. -/
theorem forwardTrajectory_slope_one_datum :
    (0 : ℝ) < 4 ∧ (0 : ℝ) ≤ 1 ∧ (∀ j ≤ 2, (0 : ℝ) < 1) ∧ (∀ j ≤ 2, (0 : ℝ) < 1) ∧
      (∀ j ≤ 2, (0 : ℝ) ≤ 1 / 32) ∧ (∀ j < 2, (1 / 32 : ℝ) ≤ 1 / 32) ∧
      (∀ j < 2, (1 : ℝ) * (1 / 32) ≤ 1 / 16) ∧ (∀ j < 2, (2 : ℝ) * (1 / 32) ≤ 1 / 16) ∧
      (∀ j < 2, (4 : ℝ)⁻¹ * 1 ≤ 1 / 4) ∧
      (∀ j < 2, ∀ F F' : ℝ, ‖F‖ ≤ 1 → ‖F'‖ ≤ 1 →
        |F / 64 - F' / 64| ≤ 1 * (1 / 32) * 1 * (‖F - F'‖ / 1)) ∧
      (∀ j < 2, ∀ (μ F : ℝ), |μ| ≤ 1 → ‖F‖ ≤ 1 →
        ‖F / 16 + μ / 64‖ ≤ 1 * (‖F‖ / 1 / 16 + 2 * (1 / 32))) ∧
      (∀ j < 2, ∀ (μ μ' F F' : ℝ), |μ| ≤ 1 → |μ'| ≤ 1 → ‖F‖ ≤ 1 → ‖F'‖ ≤ 1 →
        ‖F / 16 + μ / 64 - (F' / 16 + μ' / 64)‖ ≤
          1 * (‖F - F'‖ / 1 / 16 + 1 / 32 * (|μ - μ'| / 1 + ‖F - F'‖ / 1))) ∧
      (∀ j < 2, |(forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
        (fun _ μ F ↦ F / 16 + μ / 64) (1 / 8) j).1| ≤ 1) ∧
      (∀ j < 2, |(forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
        (fun _ μ F ↦ F / 16 + μ / 64) 0 j).1| ≤ 1) ∧
      (forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
          (fun _ μ F ↦ F / 16 + μ / 64) (1 / 8) 2).1 -
        (forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
          (fun _ μ F ↦ F / 16 + μ / 64) 0 2).1 = 2 + 1 / 8192 := by
  have hm0 : (forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
      (fun _ μ F ↦ F / 16 + μ / 64) (1 / 8) 0).1 = 1 / 8 := rfl
  have hm1 : (forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
      (fun _ μ F ↦ F / 16 + μ / 64) (1 / 8) 1).1 = 4 * (1 / 8 + 0 / 64) := rfl
  have hm2 : (forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
      (fun _ μ F ↦ F / 16 + μ / 64) (1 / 8) 2).1 =
        4 * (4 * (1 / 8 + 0 / 64) + (0 / 16 + 1 / 8 / 64) / 64) := rfl
  have hn0 : (forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
      (fun _ μ F ↦ F / 16 + μ / 64) 0 0).1 = 0 := rfl
  have hn1 : (forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
      (fun _ μ F ↦ F / 16 + μ / 64) 0 1).1 = 4 * (0 + 0 / 64) := rfl
  have hn2 : (forwardTrajectory (A := fun _ : ℕ ↦ ℝ) 4 (fun _ F ↦ F / 64)
      (fun _ μ F ↦ F / 16 + μ / 64) 0 2).1 =
        4 * (4 * (0 + 0 / 64) + (0 / 16 + 0 / 64) / 64) := rfl
  refine ⟨by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ F F' _ _
    rw [Real.norm_eq_abs, div_one, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    have := abs_nonneg (F - F')
    linarith
  · intro _ _ μ F hμ _
    simp only [Real.norm_eq_abs]
    have h1 := (abs_le.1 hμ).1
    have h1' := (abs_le.1 hμ).2
    have h2 := le_abs_self F
    have h3 := neg_abs_le F
    rw [abs_le]
    constructor <;> linarith
  · intro _ _ μ μ' F F' _ _ _ _
    simp only [Real.norm_eq_abs]
    have h1 := le_abs_self (F - F')
    have h2 := neg_abs_le (F - F')
    have h3 := le_abs_self (μ - μ')
    have h4 := neg_abs_le (μ - μ')
    rw [abs_le]
    constructor <;> linarith
  · intro j hj
    rcases j with _ | _ | j
    · rw [hm0, abs_le]
      constructor <;> norm_num
    · rw [hm1, abs_le]
      constructor <;> norm_num
    · omega
  · intro j hj
    rcases j with _ | _ | j
    · rw [hn0, abs_le]
      constructor <;> norm_num
    · rw [hn1, abs_le]
      constructor <;> norm_num
    · omega
  · rw [hm2, hn2]
    norm_num

end AbelianGauge
