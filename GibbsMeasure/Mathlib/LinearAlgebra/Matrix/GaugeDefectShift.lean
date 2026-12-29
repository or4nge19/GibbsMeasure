/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeCoerciveWeak

/-!
# The defect of the averages moved to another space of gauge directions

Let `X : Λ → V` be the derivative of the gauge directions and `Q : V → B` an averaging with
weights `W ≥ 0`, as in `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect`, and `Γ₂ ≥ 0` weights of
the gauge functions. If the averages see the gauge directions of a set `N'` up to a small defect,
`∑ W ‖Q X μ‖² ≤ e' ‖μ‖²_{Γ₂}` on `N'`, see every gauge direction at most with `c_Q`,
`∑ W ‖Q X w‖² ≤ c_Q ‖w‖²_{Γ₂}`, and every `μ` of a second set `N` is moved into `N'` by a gauge
function `w` with `‖w‖²_{Γ₂} ≤ η ‖μ‖²_{Γ₂}`, then on `N`

  `∑ W ‖Q X μ‖² ≤ (4 e' (1 + η) + 2 c_Q η) ‖μ‖²_{Γ₂}`

(`sum_mul_norm_mulVec_mulVec_sq_le_of_shift`): the defect `hQX` of
`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` on `N`, small with `e'` and `η`.
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {V Λ B : Type*} [Fintype V] [Fintype Λ] [Fintype B]

/-- **The defect of the averages on `N` from the defect on `N'` and a shift of `N` into `N'`**:
if `∑ W ‖Q X μ‖² ≤ e' ‖μ‖²_{Γ₂}` on `N'`, `∑ W ‖Q X w‖² ≤ c_Q ‖w‖²_{Γ₂}` for every `w`, and every
`μ ∈ N` has `w` with `μ - w ∈ N'` and `‖w‖²_{Γ₂} ≤ η ‖μ‖²_{Γ₂}`, then
`∑ W ‖Q X μ‖² ≤ (4 e' (1 + η) + 2 c_Q η) ‖μ‖²_{Γ₂}` for `μ ∈ N`. -/
theorem sum_mul_norm_mulVec_mulVec_sq_le_of_shift (X : Matrix V Λ 𝕜) (Q : Matrix B V 𝕜)
    (W : B → ℝ) (hW : ∀ b, 0 ≤ W b) (Γ₂ : Λ → ℝ) (hΓ₂ : ∀ x, 0 ≤ Γ₂ x) (N N' : Set (Λ → 𝕜))
    {e' cQ η : ℝ} (he' : 0 ≤ e') (hcQ : 0 ≤ cQ)
    (hQX' : ∀ μ ∈ N', ∑ b, W b * ‖(Q *ᵥ (X *ᵥ μ)) b‖ ^ 2 ≤ e' * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hQXw : ∀ w, ∑ b, W b * ‖(Q *ᵥ (X *ᵥ w)) b‖ ^ 2 ≤ cQ * ∑ x, Γ₂ x * ‖w x‖ ^ 2)
    (hshift : ∀ μ ∈ N, ∃ w, μ - w ∈ N' ∧
      ∑ x, Γ₂ x * ‖w x‖ ^ 2 ≤ η * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (μ : Λ → 𝕜) (hμ : μ ∈ N) :
    ∑ b, W b * ‖(Q *ᵥ (X *ᵥ μ)) b‖ ^ 2 ≤
      (4 * e' * (1 + η) + 2 * cQ * η) * ∑ x, Γ₂ x * ‖μ x‖ ^ 2 := by
  obtain ⟨w, hw, hwη⟩ := hshift μ hμ
  have e1 : Q *ᵥ (X *ᵥ μ) = Q *ᵥ (X *ᵥ (μ - w)) + Q *ᵥ (X *ᵥ w) := by
    rw [← mulVec_add, ← mulVec_add, sub_add_cancel]
  have hμ' : ∑ x, Γ₂ x * ‖(μ - w) x‖ ^ 2 ≤ 2 * (1 + η) * ∑ x, Γ₂ x * ‖μ x‖ ^ 2 := by
    have h := sum_mul_norm_add_sq_le hΓ₂ μ (-w)
    rw [← sub_eq_add_neg] at h
    simp only [Pi.neg_apply, norm_neg] at h
    linarith
  rw [e1]
  refine (sum_mul_norm_add_sq_le hW _ _).trans ?_
  have h1 := hQX' (μ - w) hw
  have h2 := (hQXw w).trans (mul_le_mul_of_nonneg_left hwη hcQ)
  have h3 := mul_le_mul_of_nonneg_left hμ' he'
  linarith

end Matrix
