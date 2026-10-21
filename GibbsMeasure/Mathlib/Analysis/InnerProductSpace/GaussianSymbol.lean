/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bounds for Gaussian symbols

Elementary estimates for the exponents `-a‖x‖² + ⟪x, d⟫` of Gaussian Fourier symbols on a real
inner product space: completing the square (`neg_mul_norm_sq_add_inner_le`), the heat exponent of a
two-sided sandwich (`norm_add_sq_add_norm_sub_sq_div_eight`), and the linear bound
`e^{-‖x‖²/4 + ⟪x, d⟫/4} (1 - e^{-ε a(x)}) ≤ C ε` for the regularization error, where
`a(x) = ‖x + δ₁‖² + ‖x - δ₀‖²` (`exp_mul_one_sub_exp_le`). These are the scalar parts of the norm
formulas and the error bound of [M] Proposition 11.7.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host:
  Proposition 11.7.
-/

@[expose] public section

open Real RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Completing the square**: `-a‖x‖² + ⟪x, d⟫ ≤ ‖d‖² / (4a)` for `a > 0`, with equality at
`x = d / (2a)`. -/
theorem neg_mul_norm_sq_add_inner_le {a : ℝ} (ha : 0 < a) (x d : E) :
    -a * ‖x‖ ^ 2 + ⟪x, d⟫ ≤ ‖d‖ ^ 2 / (4 * a) := by
  have h := sq_nonneg ‖(2 * a) • x - d‖
  rw [norm_sub_sq_real, norm_smul, inner_smul_left, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * a)] at h
  simp only [conj_trivial] at h
  rw [div_eq_mul_inv, ← sub_nonneg]
  have h4a : 0 < 4 * a := by positivity
  have key : ‖d‖ ^ 2 * (4 * a)⁻¹ - (-a * ‖x‖ ^ 2 + ⟪x, d⟫) =
      ((2 * a * ‖x‖) ^ 2 - 2 * (2 * a * ⟪x, d⟫) + ‖d‖ ^ 2) * (4 * a)⁻¹ := by
    field_simp
    ring
  rw [key]
  exact mul_nonneg (by nlinarith) (inv_nonneg.2 h4a.le)

theorem neg_mul_norm_sq_add_inner_eq {a : ℝ} (ha : 0 < a) (d : E) :
    -a * ‖(2 * a)⁻¹ • d‖ ^ 2 + ⟪(2 * a)⁻¹ • d, d⟫ = ‖d‖ ^ 2 / (4 * a) := by
  rw [norm_smul, inner_smul_left, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (2 * a)⁻¹)]
  simp only [conj_trivial]
  field_simp
  ring

/-- **The two-sided heat exponent**:
`(‖x + δ₁‖² + ‖x - δ₀‖²)/8 = ‖x‖²/4 + ⟪x, δ₁ - δ₀⟫/4 + (‖δ₀‖² + ‖δ₁‖²)/8`. -/
theorem norm_add_sq_add_norm_sub_sq_div_eight (x δ₀ δ₁ : E) :
    (‖x + δ₁‖ ^ 2 + ‖x - δ₀‖ ^ 2) / 8 =
      ‖x‖ ^ 2 / 4 + ⟪x, δ₁ - δ₀⟫ / 4 + (‖δ₀‖ ^ 2 + ‖δ₁‖ ^ 2) / 8 := by
  rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_right]
  ring

/-- **The norm of the primed two-layer symbol**: `-‖x‖²/4 + ⟪x, d⟫/4 ≤ ‖d‖²/16`. -/
theorem neg_norm_sq_div_four_add_inner_div_four_le (x d : E) :
    -‖x‖ ^ 2 / 4 + ⟪x, d⟫ / 4 ≤ ‖d‖ ^ 2 / 16 := by
  have h := neg_mul_norm_sq_add_inner_le (a := 1) one_pos x d
  linarith

/-- **The norm of the regularized symbol**: for `ε > 0`,
`-2ε‖x‖² + (1/2 - 2ε)⟪x, d⟫ ≤ (1/2 - 2ε)² ‖d‖² / (8ε)`. -/
theorem regularized_symbol_le {ε : ℝ} (hε : 0 < ε) (x d : E) :
    -2 * ε * ‖x‖ ^ 2 + (1 / 2 - 2 * ε) * ⟪x, d⟫ ≤ (1 / 2 - 2 * ε) ^ 2 * ‖d‖ ^ 2 / (8 * ε) := by
  have h := neg_mul_norm_sq_add_inner_le (a := 2 * ε) (by positivity) x ((1 / 2 - 2 * ε) • d)
  rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  calc -2 * ε * ‖x‖ ^ 2 + (1 / 2 - 2 * ε) * ⟪x, d⟫ ≤
      (1 / 2 - 2 * ε) ^ 2 * ‖d‖ ^ 2 / (4 * (2 * ε)) := by linarith
    _ = (1 / 2 - 2 * ε) ^ 2 * ‖d‖ ^ 2 / (8 * ε) := by ring

theorem mul_exp_neg_div_four_le (r : ℝ) : r * exp (-(r / 4)) ≤ 4 := by
  have h := Real.add_one_le_exp (r / 4)
  have hpos := Real.exp_pos (r / 4)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  nlinarith

/-- **The regularization error is linear in `ε`**: with `a(x) = ‖x + δ₁‖² + ‖x - δ₀‖²` and
`d = δ₁ - δ₀`,
`e^{-‖x‖²/4 + ⟪x, d⟫/4} (1 - e^{-ε a(x)}) ≤ ε e^{‖d‖²/16} (16 + 2 (‖d/2 + δ₁‖² + ‖d/2 - δ₀‖²))`
for every `ε ≥ 0`. -/
theorem exp_mul_one_sub_exp_le {ε : ℝ} (hε : 0 ≤ ε) (x δ₀ δ₁ : E) :
    exp (-‖x‖ ^ 2 / 4 + ⟪x, δ₁ - δ₀⟫ / 4) *
        (1 - exp (-(ε * (‖x + δ₁‖ ^ 2 + ‖x - δ₀‖ ^ 2)))) ≤
      ε * (exp (‖δ₁ - δ₀‖ ^ 2 / 16) *
        (16 + 2 * (‖(2 : ℝ)⁻¹ • (δ₁ - δ₀) + δ₁‖ ^ 2 + ‖(2 : ℝ)⁻¹ • (δ₁ - δ₀) - δ₀‖ ^ 2))) := by
  set d := δ₁ - δ₀
  set y := x - (2 : ℝ)⁻¹ • d
  set A := ‖x + δ₁‖ ^ 2 + ‖x - δ₀‖ ^ 2
  set K := ‖(2 : ℝ)⁻¹ • d + δ₁‖ ^ 2 + ‖(2 : ℝ)⁻¹ • d - δ₀‖ ^ 2
  have hA0 : 0 ≤ A := by positivity
  -- completing the square around `d/2`
  have hsq : -‖x‖ ^ 2 / 4 + ⟪x, d⟫ / 4 = -‖y‖ ^ 2 / 4 + ‖d‖ ^ 2 / 16 := by
    simp only [y, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_two]
    ring
  -- the polynomial factor
  have hA : A ≤ 4 * ‖y‖ ^ 2 + 2 * K := by
    have e1 : x + δ₁ = y + ((2 : ℝ)⁻¹ • d + δ₁) := by simp only [y]; abel
    have e2 : x - δ₀ = y + ((2 : ℝ)⁻¹ • d - δ₀) := by simp only [y]; abel
    have two : ∀ u v : E, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v ↦ by
      have := norm_add_le u v
      nlinarith [mul_self_le_mul_self (norm_nonneg (u + v)) this, sq_nonneg (‖u‖ - ‖v‖)]
    have h1 := two y ((2 : ℝ)⁻¹ • d + δ₁)
    have h2 := two y ((2 : ℝ)⁻¹ • d - δ₀)
    simp only [A, K, e1, e2]
    linarith
  have hexp : 1 - exp (-(ε * A)) ≤ ε * A := by
    have := Real.add_one_le_exp (-(ε * A))
    linarith
  have hgauss : exp (-‖y‖ ^ 2 / 4) * A ≤ 16 + 2 * K := by
    have hy := mul_exp_neg_div_four_le (‖y‖ ^ 2)
    have hK : 0 ≤ K := by positivity
    have hle1 : exp (-‖y‖ ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sq_nonneg ‖y‖; linarith)
    calc exp (-‖y‖ ^ 2 / 4) * A ≤ exp (-‖y‖ ^ 2 / 4) * (4 * ‖y‖ ^ 2 + 2 * K) :=
          mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
      _ = 4 * (‖y‖ ^ 2 * exp (-(‖y‖ ^ 2 / 4))) + exp (-‖y‖ ^ 2 / 4) * (2 * K) := by
          rw [neg_div]; ring
      _ ≤ 4 * 4 + 1 * (2 * K) := by
          gcongr
      _ = 16 + 2 * K := by ring
  rw [hsq, Real.exp_add]
  have h1 : 0 ≤ 1 - exp (-(ε * A)) := by
    have : exp (-(ε * A)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  calc exp (-‖y‖ ^ 2 / 4) * exp (‖d‖ ^ 2 / 16) * (1 - exp (-(ε * A))) ≤
      exp (-‖y‖ ^ 2 / 4) * exp (‖d‖ ^ 2 / 16) * (ε * A) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ε * (exp (‖d‖ ^ 2 / 16) * (exp (-‖y‖ ^ 2 / 4) * A)) := by ring
    _ ≤ ε * (exp (‖d‖ ^ 2 / 16) * (16 + 2 * K)) := by gcongr
