/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.AnySide

/-!
# The root of the one-step power form

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `lem:one-step` (L4375–4410)
states `eq:sides-step` as a product of `2k`-th roots,
`|Z_𝕋[G]| ≤ Z_{𝕋^exc}[1]^{1/(2k)} ∏_{j < 2k-1} Z_{𝕋}[fold Gⱼ]^{1/(2k)}`; the carrier proves it in
power form (`|Z|^{2k} ≤ (∏ⱼ Zⱼ) · Z_exc`, the three folds of `prop:fold-any-side`). The proof of
`prop:fold-any-side` (L4566–4578) substitutes the three steps into each other with a common bound
`X` of the regular factors:

* `RandomField.abs_le_rpow_mul_rpow_of_pow_le_prod_mul`: from `|Z|^{2k} ≤ (∏_{j<2k-1} bⱼ) · E`,
  `E ≥ 0` and `0 ≤ bⱼ ≤ X` follows `|Z| ≤ E^{1/(2k)} X^{(2k-1)/(2k)}`, the hypothesis `h₁`, `h₂`,
  `h₃` of `le_exp_mul_rpow_of_three_steps` at `k = K + 1`;
* `RandomField.abs_le_rpow_mul_rpow_of_pow_le_prod_mul_witness`: an instance with `|Z| > 0`,
  `K = 1`.
-/

@[expose] public section

open Real

namespace RandomField

/-- **The `2k`-th root of the one-step power form with a uniform bound on the regular factors**
([LP1] `lem:one-step`, eq:sides-step L4386–4393, as used in the proof of `prop:fold-any-side`
L4566–4578): for `k = K + 1`, if `|Z|^{2k} ≤ (∏_{j < 2k-1} bⱼ) · E` with `E ≥ 0` and
`0 ≤ bⱼ ≤ X`, then `|Z| ≤ E^{1/(2k)} X^{(2k-1)/(2k)}`. -/
theorem abs_le_rpow_mul_rpow_of_pow_le_prod_mul {K : ℕ} {Z E X : ℝ} {b : Fin (2 * K + 1) → ℝ}
    (hE : 0 ≤ E) (hb : ∀ j, 0 ≤ b j) (hbX : ∀ j, b j ≤ X)
    (h : |Z| ^ (2 * (K + 1)) ≤ (∏ j, b j) * E) :
    |Z| ≤ E ^ (1 / (2 * ((K + 1 : ℕ) : ℝ))) *
      X ^ ((2 * ((K + 1 : ℕ) : ℝ) - 1) / (2 * ((K + 1 : ℕ) : ℝ))) := by
  have hX : 0 ≤ X := (hb 0).trans (hbX 0)
  have hprod : ∏ j, b j ≤ X ^ (2 * K + 1) := by
    calc ∏ j, b j ≤ ∏ _j : Fin (2 * K + 1), X :=
          Finset.prod_le_prod₀ (fun j _ ↦ hb j) fun j _ ↦ hbX j
      _ = X ^ (2 * K + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : |Z| ^ (2 * (K + 1)) ≤ X ^ (2 * K + 1) * E :=
    h.trans (mul_le_mul_of_nonneg_right hprod hE)
  have hN : (2 * ((K + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hZ : |Z| = (|Z| ^ (2 * (K + 1))) ^ (1 / (2 * ((K + 1 : ℕ) : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg Z)]
    have e : ((2 * (K + 1) : ℕ) : ℝ) * (1 / (2 * ((K + 1 : ℕ) : ℝ))) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_one_div_cancel hN
    rw [e, Real.rpow_one]
  calc |Z| = (|Z| ^ (2 * (K + 1))) ^ (1 / (2 * ((K + 1 : ℕ) : ℝ))) := hZ
    _ ≤ (X ^ (2 * K + 1) * E) ^ (1 / (2 * ((K + 1 : ℕ) : ℝ))) :=
        Real.rpow_le_rpow (by positivity) h2 (by positivity)
    _ = (X ^ (2 * K + 1)) ^ (1 / (2 * ((K + 1 : ℕ) : ℝ))) * E ^ (1 / (2 * ((K + 1 : ℕ) : ℝ))) :=
        Real.mul_rpow (pow_nonneg hX _) hE
    _ = E ^ (1 / (2 * ((K + 1 : ℕ) : ℝ))) *
          X ^ ((2 * ((K + 1 : ℕ) : ℝ) - 1) / (2 * ((K + 1 : ℕ) : ℝ))) := by
        rw [mul_comm ((X ^ (2 * K + 1)) ^ (1 / (2 * ((K + 1 : ℕ) : ℝ))))]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
        congr 1
        push_cast
        ring

/-- **The root of the one-step power form, an instance** (`K = 1`, three regular factors `2`, the
exceptional factor `2`, `|Z| = 2`: `2⁴ = 16 ≤ 2³ · 2`): `|2| ≤ 2^{1/4} 2^{3/4}`. -/
theorem abs_le_rpow_mul_rpow_of_pow_le_prod_mul_witness :
    |(2 : ℝ)| ≤ (2 : ℝ) ^ (1 / (2 * ((1 + 1 : ℕ) : ℝ))) *
      (2 : ℝ) ^ ((2 * ((1 + 1 : ℕ) : ℝ) - 1) / (2 * ((1 + 1 : ℕ) : ℝ))) :=
  abs_le_rpow_mul_rpow_of_pow_le_prod_mul (K := 1) (b := fun _ ↦ 2) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
    (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num)

end RandomField
