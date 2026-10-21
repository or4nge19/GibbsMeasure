/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Module

/-!
# Positive functionals are Hermitian

A complex-linear functional `τ` on a unital `⋆`-algebra over `ℂ` with `τ (a a⋆) ≥ 0` for every
`a` (in the complex order: real and nonnegative) satisfies `τ (a⋆) = conj (τ a)`
(`map_star_of_forall_mul_star_nonneg`): polarize `τ ((a + 1) (a + 1)⋆)` and
`τ ((a + i) (a + i)⋆)`. No norm, order or completeness on the algebra is used, so it applies to
a trace `τ` on any `⋆`-algebra. Searched: Mathlib at the pin,
`Algebra/Order/Module/PositiveLinearMap`, `Analysis/CStarAlgebra/PositiveLinearMap`,
`Analysis/CStarAlgebra/PositiveLinearFunctional` (positive maps for a `StarOrderedRing` order;
no `map_star` from `0 ≤ τ (a a⋆)`).
-/

@[expose] public section

open Complex ComplexConjugate
open scoped ComplexOrder

variable {A F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FunLike F A ℂ]
  [LinearMapClass F ℂ A ℂ]

/-- **A positive functional is Hermitian**: `τ (a⋆) = conj (τ a)` when `τ (a a⋆) ≥ 0` for all
`a`. -/
theorem map_star_of_forall_mul_star_nonneg (τ : F) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (a : A) : τ (star a) = conj (τ a) := by
  have him (b : A) : (τ (b * star b)).im = 0 := (Complex.nonneg_iff.1 (hpos b)).2.symm
  have h₁ := him (a + 1)
  have h₂ := him (a + I • 1)
  have h₀ := him 1
  have hA := him a
  have e₁ : (a + 1) * star (a + 1) = a * star a + a + star a + 1 := by
    simp only [star_add, star_one, mul_add, add_mul, mul_one, one_mul]
    abel
  have e₂ : (a + I • 1) * star (a + I • 1) = a * star a + (-I) • a + I • star a + 1 := by
    simp only [star_add, star_smul, star_one, Complex.star_def, conj_I, mul_add, add_mul,
      mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> simp [I_mul_I]
  rw [e₁, map_add, map_add, map_add] at h₁
  rw [e₂, map_add, map_add, map_add, map_smul, map_smul] at h₂
  rw [one_mul, star_one] at h₀
  simp only [add_im, smul_eq_mul, neg_mul, neg_im, mul_im, I_re, I_im, zero_mul, one_mul,
    zero_add, hA, h₀, add_zero] at h₁ h₂
  apply Complex.ext
  · simp only [conj_re]
    linarith
  · simp only [conj_im]
    linarith
