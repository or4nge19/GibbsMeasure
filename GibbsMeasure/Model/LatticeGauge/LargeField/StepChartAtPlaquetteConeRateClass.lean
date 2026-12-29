/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeRate

/-!
# Cone growth for the squared spacing of a fixed layer

For `x ≥ 2` and `K ≤ m + J`, the scale `x^K / x^J` is bounded by `x^m`. Rewriting each
level factor at this scale gives the depth-independent exponential correction of the
cone rate estimate.
-/

@[expose] public section

namespace LatticeGauge

/-- **Product of the level factors at the class rate**. For `x ≥ 2`, `d, C ≥ 0`,
`0 ≤ a ≤ a₁` and `K ≤ m + J`, `∏_{m ≤ l < K} (x + 2 d C · 2 x^{2(K-l-1)} a x^{-2J})` is at most
`x^{K-m} exp (4 d C a₁ / (x (x² - 1)))`. -/
theorem prod_Ico_add_mul_two_mul_pow_mul_div_sq_le {x d C a a₁ : ℝ} (hx : 2 ≤ x) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (ha₁ : a ≤ a₁) {J m K : ℕ} (hJ : K ≤ m + J) :
    ∏ l ∈ Finset.Ico m K,
        (x + 2 * d * (C * (2 * (x ^ (2 * (K - (l + 1))) * (a / (x ^ J) ^ 2))))) ≤
      x ^ (K - m) * Real.exp (4 * d * C * a₁ / (x * (x ^ 2 - 1))) := by
  have hx0 : 0 < x := by linarith
  have ha₁' : 0 ≤ a₁ := ha.trans ha₁
  have hc₁ : 0 ≤ 4 * d * C * a₁ := by positivity
  have hlam0 : 0 ≤ x ^ K * (x ^ J)⁻¹ := by positivity
  have hlam : x ^ K * (x ^ J)⁻¹ ≤ x ^ m := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < x ^ J), ← pow_add]
    exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ x) hJ
  have hfac : ∀ l ∈ Finset.Ico m K,
      x + 2 * d * (C * (2 * (x ^ (2 * (K - (l + 1))) * (a / (x ^ J) ^ 2)))) ≤
        x + 4 * d * C * a₁ * (x ^ K * (x ^ J)⁻¹ * (x ^ (l + 1))⁻¹) ^ 2 := by
    intro l hl
    have hlK : l + 1 ≤ K := (Finset.mem_Ico.1 hl).2
    rw [Nat.mul_comm 2, pow_mul, pow_sub₀ _ hx0.ne' hlK, div_eq_mul_inv, ← inv_pow (x ^ J) 2]
    calc
      _ = x + 4 * d * C * a * (x ^ K * (x ^ J)⁻¹ * (x ^ (l + 1))⁻¹) ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc ∏ l ∈ Finset.Ico m K,
        (x + 2 * d * (C * (2 * (x ^ (2 * (K - (l + 1))) * (a / (x ^ J) ^ 2)))))
      ≤ ∏ l ∈ Finset.Ico m K, (x + 4 * d * C * a₁ * (x ^ K * (x ^ J)⁻¹ * (x ^ (l + 1))⁻¹) ^ 2) :=
        Finset.prod_le_prod₀ (fun l _ ↦ by positivity) hfac
    _ ≤ x ^ (K - m) * Real.exp (4 * d * C * a₁ / (x * (x ^ 2 - 1))) :=
        prod_Ico_add_mul_mul_inv_pow_succ_sq_le hx hc₁ hlam0 hlam K

end LatticeGauge
