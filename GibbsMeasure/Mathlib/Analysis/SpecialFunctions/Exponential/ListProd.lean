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
# Products of exponentials along a line: first and second derivatives at `0`

For a list `a₁, …, aₖ` of elements of a complete normed algebra over `𝕂 = ℝ` or `ℂ`, the function
`t ↦ exp (t a₁) ⋯ exp (t aₖ)` (`NormedSpace.expListProd`) is `1` at `t = 0`, its derivative
(`NormedSpace.expListProdDeriv`, `NormedSpace.hasDerivAt_expListProd`) is `a₁ + ⋯ + aₖ` at `0`,
and its second derivative at `0` is `∑ᵢ aᵢ² + 2 ∑_{i < j} aᵢ aⱼ`
(`NormedSpace.expListProdSecond`, `NormedSpace.hasDerivAt_expListProdDeriv_zero`). Under a
tracial additive map `τ` (`τ (x y) = τ (y x)`) the second derivative is `τ ((a₁ + ⋯ + aₖ)²)`
(`NormedSpace.map_expListProdSecond`): the ordering of the factors is invisible to the trace at
second order.
-/

@[expose] public section

namespace NormedSpace

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- The product `exp (t a₁) ⋯ exp (t aₖ)` along the line `t`. -/
noncomputable def expListProd (as : List 𝔸) (t : 𝕂) : 𝔸 :=
  (as.map fun a ↦ exp (t • a)).prod

/-- The derivative of `t ↦ exp (t a₁) ⋯ exp (t aₖ)`. -/
noncomputable def expListProdDeriv : List 𝔸 → 𝕂 → 𝔸
  | [], _ => 0
  | a :: as, t => a * exp (t • a) * expListProd as t + exp (t • a) * expListProdDeriv as t

/-- The second derivative at `0` of `t ↦ exp (t a₁) ⋯ exp (t aₖ)`:
`∑ᵢ aᵢ² + 2 ∑_{i < j} aᵢ aⱼ`. -/
def expListProdSecond : List 𝔸 → 𝔸
  | [] => 0
  | a :: as => a * a + 2 • (a * as.sum) + expListProdSecond as

@[simp]
theorem expListProd_nil (t : 𝕂) : expListProd ([] : List 𝔸) t = 1 :=
  rfl

@[simp]
theorem expListProd_cons (a : 𝔸) (as : List 𝔸) (t : 𝕂) :
    expListProd (a :: as) t = exp (t • a) * expListProd as t :=
  rfl

@[simp]
theorem expListProd_zero (as : List 𝔸) : expListProd as (0 : 𝕂) = 1 := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

@[simp]
theorem expListProdDeriv_zero (as : List 𝔸) : expListProdDeriv as (0 : 𝕂) = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [expListProdDeriv, ih]

variable [CompleteSpace 𝔸]

/-- **The derivative of a product of exponentials along a line.** -/
theorem hasDerivAt_expListProd (as : List 𝔸) (t : 𝕂) :
    HasDerivAt (expListProd as) (expListProdDeriv as t) t := by
  induction as generalizing t with
  | nil => exact hasDerivAt_const t 1
  | cons a as ih =>
    exact HasDerivAt.mul (hasDerivAt_exp_smul_const' (𝕂 := 𝕂) a t) (ih t)

/-- **The second derivative at `0` of a product of exponentials along a line.** -/
theorem hasDerivAt_expListProdDeriv_zero (as : List 𝔸) :
    HasDerivAt (expListProdDeriv (𝕂 := 𝕂) as) (expListProdSecond as) 0 := by
  induction as with
  | nil => exact hasDerivAt_const (0 : 𝕂) (0 : 𝔸)
  | cons a as ih =>
    have h₁ := HasDerivAt.mul (HasDerivAt.const_mul a (hasDerivAt_exp_smul_const' (𝕂 := 𝕂) a 0))
      (hasDerivAt_expListProd (𝕂 := 𝕂) as 0)
    have h₂ := HasDerivAt.mul (hasDerivAt_exp_smul_const' (𝕂 := 𝕂) a 0) ih
    refine HasDerivAt.congr_deriv (HasDerivAt.add h₁ h₂) ?_
    simp only [zero_smul, exp_zero, mul_one, expListProd_zero, expListProdDeriv_zero,
      expListProdSecond, two_smul, one_mul]
    abel

omit [CompleteSpace 𝔸] in
/-- **Under a trace the second derivative is the square of the sum**: for an additive map `τ`
with `τ (x y) = τ (y x)`, `τ (∑ᵢ aᵢ² + 2 ∑_{i < j} aᵢ aⱼ) = τ ((∑ᵢ aᵢ)²)`. -/
theorem map_expListProdSecond {M : Type*} [AddCommMonoid M] (τ : 𝔸 →+ M)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (as : List 𝔸) :
    τ (expListProdSecond as) = τ (as.sum * as.sum) := by
  induction as with
  | nil => simp [expListProdSecond]
  | cons a as ih =>
    simp only [expListProdSecond, List.sum_cons, map_add, ih, add_mul, mul_add,
      two_smul, hτ as.sum a]
    abel

end NormedSpace
