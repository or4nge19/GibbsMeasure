/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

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
