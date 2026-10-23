/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The second derivative of a product of exponentials

For `x₁, …, xₘ` in a complete normed `ℝ`-algebra `𝔸`, let `f(t) = exp (t x₁) ⋯ exp (t xₘ)`
(`List.expProd`). Then `f(0) = 1`, `f'(0) = ∑ xᵢ` and `f''(0) = ∑ xᵢ² + 2 ∑_{i<j} xᵢ xⱼ`
(`List.expProdDeriv₂`, defined by the recursion `x :: X ↦ x² + 2 x (∑ X) + f''_X(0)`). Under a
*trace*, an `ℝ`-linear `τ` with `τ (a b) = τ (b a)`, the commutators drop out:
`τ (f''(0)) = τ ((∑ xᵢ)²)`.

## Main statements

* `List.hasDerivAt_expProd`: `f` has derivative `List.expProdDeriv X t` at every `t`;
  `List.expProdDeriv_zero`: `f'(0) = ∑ xᵢ`.
* `List.hasDerivAt_expProdDeriv_zero`: `f'` has derivative `List.expProdDeriv₂ X` at `0`;
  `List.deriv_deriv_expProd_zero`: `f''(0) = List.expProdDeriv₂ X`.
* `List.trace_expProdDeriv₂`: `τ (f''(0)) = τ ((∑ xᵢ)²)` for a trace `τ`.
* `List.norm_prod_exp_sub_taylor_le`: **Taylor's formula to second order**,
  `‖f(1) - 1 - ∑ xᵢ - f''(0) / 2‖ ≤ e^{σ} - 1 - σ - σ² / 2`, `σ = ∑ ‖xᵢ‖`.

This is the second-order part of the Baker–Campbell–Hausdorff expansion of a product of
exponentials, used for the Hessian of a lattice gauge action at the trivial field. Searched:
Mathlib at the pin (`exp_add_of_commute`, `hasDerivAt_exp_smul_const`; no second derivative of a
product of exponentials, no BCH), open Mathlib PRs ("Baker-Campbell-Hausdorff", "product of
exponentials derivative").
-/

@[expose] public section

open NormedSpace

namespace List

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The product `exp (t x₁) ⋯ exp (t xₘ)`. -/
noncomputable def expProd (X : List 𝔸) (t : ℝ) : 𝔸 :=
  (X.map fun x ↦ exp (t • x)).prod

@[simp]
theorem expProd_nil (t : ℝ) : expProd ([] : List 𝔸) t = 1 :=
  rfl

theorem expProd_cons (x : 𝔸) (X : List 𝔸) (t : ℝ) :
    expProd (x :: X) t = exp (t • x) * expProd X t :=
  rfl

@[simp]
theorem expProd_zero (X : List 𝔸) : expProd X 0 = 1 := by
  induction X with
  | nil => rfl
  | cons x X ih => rw [expProd_cons, ih, zero_smul, exp_zero, mul_one]

/-- The derivative of `expProd X`. -/
noncomputable def expProdDeriv : List 𝔸 → ℝ → 𝔸
  | [], _ => 0
  | x :: X, t => x * exp (t • x) * expProd X t + exp (t • x) * expProdDeriv X t

/-- The second derivative of `expProd X` at `0`: `∑ xᵢ² + 2 ∑_{i<j} xᵢ xⱼ`. -/
def expProdDeriv₂ : List 𝔸 → 𝔸
  | [] => 0
  | x :: X => x * x + (x * X.sum + x * X.sum) + expProdDeriv₂ X

section Deriv

variable [CompleteSpace 𝔸]

theorem hasDerivAt_expProd (X : List 𝔸) (t : ℝ) :
    HasDerivAt (expProd X) (expProdDeriv X t) t := by
  induction X with
  | nil => exact hasDerivAt_const t (1 : 𝔸)
  | cons x X ih =>
    have he : HasDerivAt (fun u : ℝ ↦ exp (u • x)) (x * exp (t • x)) t :=
      hasDerivAt_exp_smul_const' x t
    have h := he.fun_mul ih
    have hfun : expProd (x :: X) = fun u ↦ exp (u • x) * expProd X u :=
      funext fun u ↦ expProd_cons x X u
    rw [hfun]
    simpa only [expProdDeriv] using h

omit [CompleteSpace 𝔸] in
@[simp]
theorem expProdDeriv_zero (X : List 𝔸) : expProdDeriv X 0 = X.sum := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [expProdDeriv, ih, zero_smul, exp_zero, expProd_zero, mul_one, mul_one, one_mul,
      sum_cons]

theorem hasDerivAt_expProdDeriv_zero (X : List 𝔸) :
    HasDerivAt (expProdDeriv X) (expProdDeriv₂ X) 0 := by
  induction X with
  | nil => exact hasDerivAt_const (0 : ℝ) (0 : 𝔸)
  | cons x X ih =>
    have he : HasDerivAt (fun u : ℝ ↦ exp (u • x)) (x * exp ((0 : ℝ) • x)) 0 :=
      hasDerivAt_exp_smul_const' x 0
    have h₁ := (he.const_mul x).fun_mul (hasDerivAt_expProd X 0)
    have h₂ := he.fun_mul ih
    have h := h₁.add h₂
    refine h.congr_deriv ?_
    simp only [zero_smul, exp_zero, mul_one, expProd_zero, expProdDeriv_zero, one_mul,
      expProdDeriv₂]
    abel

theorem deriv_expProd (X : List 𝔸) : deriv (expProd X) = expProdDeriv X :=
  funext fun t ↦ (hasDerivAt_expProd X t).deriv

/-- **The second derivative of a product of exponentials at `0`.** -/
theorem deriv_deriv_expProd_zero (X : List 𝔸) :
    deriv (deriv (expProd X)) 0 = expProdDeriv₂ X := by
  rw [deriv_expProd, (hasDerivAt_expProdDeriv_zero X).deriv]

/-- **A product of exponentials to second order**: for a list `x₁, …, x_m`,
`‖exp x₁ ⋯ exp x_m - 1 - ∑ xᵢ - f''(0) / 2‖ ≤ e^{σ} - 1 - σ - σ² / 2`, `σ = ∑ ‖xᵢ‖`,
`f''(0) = ∑ xᵢ² + 2 ∑_{i<j} xᵢ xⱼ` (`expProdDeriv₂`). -/
theorem norm_prod_exp_sub_taylor_le (X : List 𝔸) :
    ‖(X.map exp).prod - 1 - X.sum - (2 : ℝ)⁻¹ • expProdDeriv₂ X‖ ≤
      Real.exp (X.map (‖·‖)).sum - 1 - (X.map (‖·‖)).sum - (X.map (‖·‖)).sum ^ 2 / 2 := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons a X ih =>
    simp only [map_cons, prod_cons, sum_cons]
    set Q := (X.map exp).prod
    set S := X.sum
    set T := expProdDeriv₂ X
    set σ := (X.map (‖·‖)).sum
    have h₁ := NormedSpace.norm_prod_exp_sub_one_sub_sum_le X
    have hQ1 : ‖Q - 1‖ ≤ Real.exp σ - 1 := by
      have hS : ‖S‖ ≤ σ := by
        clear ih h₁
        induction X with
        | nil => simp [S, σ]
        | cons b X ih' =>
          simp only [S, σ, sum_cons, map_cons]
          exact (norm_add_le _ _).trans (add_le_add le_rfl ih')
      calc ‖Q - 1‖ = ‖(Q - 1 - S) + S‖ := by rw [sub_add_cancel]
        _ ≤ ‖Q - 1 - S‖ + ‖S‖ := norm_add_le _ _
        _ ≤ (Real.exp σ - 1 - σ) + σ := add_le_add h₁ hS
        _ = Real.exp σ - 1 := by ring
    have e : exp a * Q - 1 - (a + S) - (2 : ℝ)⁻¹ • expProdDeriv₂ (a :: X) =
        (exp a - 1 - a - (2 : ℝ)⁻¹ • (a * a)) + (exp a - 1 - a - (2 : ℝ)⁻¹ • (a * a)) * (Q - 1) +
          (Q - 1 - S - (2 : ℝ)⁻¹ • T) + a * (Q - 1 - S) + (2 : ℝ)⁻¹ • (a * a * (Q - 1)) := by
      have h2 : (2 : ℝ)⁻¹ • (a * S + a * S) = a * S := by
        rw [← two_smul ℝ (a * S), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [show expProdDeriv₂ (a :: X) = a * a + (a * S + a * S) + T from rfl, smul_add,
        smul_add, h2]
      simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, smul_sub]
      abel
    have ha := NormedSpace.norm_exp_sub_one_sub_sub_le a
    have h0 : 0 ≤ Real.exp ‖a‖ - 1 - ‖a‖ - ‖a‖ ^ 2 / 2 := ha.trans' (norm_nonneg _)
    rw [e, Real.exp_add]
    calc ‖(exp a - 1 - a - (2 : ℝ)⁻¹ • (a * a)) +
          (exp a - 1 - a - (2 : ℝ)⁻¹ • (a * a)) * (Q - 1) + (Q - 1 - S - (2 : ℝ)⁻¹ • T) +
          a * (Q - 1 - S) + (2 : ℝ)⁻¹ • (a * a * (Q - 1))‖
        ≤ ‖exp a - 1 - a - (2 : ℝ)⁻¹ • (a * a)‖ +
            ‖exp a - 1 - a - (2 : ℝ)⁻¹ • (a * a)‖ * ‖Q - 1‖ + ‖Q - 1 - S - (2 : ℝ)⁻¹ • T‖ +
            ‖a‖ * ‖Q - 1 - S‖ + (2 : ℝ)⁻¹ * (‖a‖ * ‖a‖ * ‖Q - 1‖) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
              (norm_mul_le _ _))) le_rfl)) (norm_mul_le _ _))) ?_)
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))
      _ ≤ (Real.exp ‖a‖ - 1 - ‖a‖ - ‖a‖ ^ 2 / 2) +
            (Real.exp ‖a‖ - 1 - ‖a‖ - ‖a‖ ^ 2 / 2) * (Real.exp σ - 1) +
            (Real.exp σ - 1 - σ - σ ^ 2 / 2) + ‖a‖ * (Real.exp σ - 1 - σ) +
            (2 : ℝ)⁻¹ * (‖a‖ * ‖a‖ * (Real.exp σ - 1)) := by
          gcongr
      _ = Real.exp ‖a‖ * Real.exp σ - 1 - (‖a‖ + σ) - (‖a‖ + σ) ^ 2 / 2 := by ring

end Deriv

/-- **Under a trace the commutators drop out**: `τ (f''(0)) = τ ((∑ xᵢ)²)`. -/
theorem trace_expProdDeriv₂ (τ : 𝔸 →ₗ[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (X : List 𝔸) :
    τ (expProdDeriv₂ X) = τ (X.sum * X.sum) := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    rw [expProdDeriv₂, map_add, map_add, map_add, ih, sum_cons, add_mul, mul_add, mul_add,
      map_add, map_add, map_add, hτ X.sum x]
    ring

end List
