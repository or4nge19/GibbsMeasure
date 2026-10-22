/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic

/-!
# Gaussian Berezin integrals are polynomial in the matrix

The Berezin integral `∫ exp(-ψ̄ D ψ) x` is a polynomial in the entries of `D`: the exponential of
the nilpotent quadratic form terminates, and each power of the form multiplies by one entry
(`ExteriorAlgebra.gaussianForm`). Consequently, for a matrix depending holomorphically on a
parameter entry by entry, the Berezin integral is holomorphic in the parameter
(`differentiable_berezin_exp_gaussianForm_mul`).
-/

@[expose] public section

namespace ExteriorAlgebra

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **Holomorphic dependence of the Gaussian Berezin integrals**: if every entry of `D ζ` is
holomorphic in `ζ`, then so is `∫ exp(-ψ̄ D(ζ) ψ) x`, for every `x`. -/
theorem differentiable_berezin_exp_gaussianForm_mul {D : E → Matrix κ κ ℂ}
    (hD : ∀ i j, Differentiable ℂ fun ζ ↦ D ζ i j) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    Differentiable ℂ fun ζ ↦
      berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm (D ζ)) * x) := by
  set b := Pi.basisFun ℂ (κ ×ₗ Fin 2)
  set N := Fintype.card (κ ×ₗ Fin 2) + 1
  have hpow (A : Matrix κ κ ℂ) : gaussianForm A ^ N = 0 :=
    eq_zero_of_mem_exteriorPower b (SetLike.pow_mem_graded _ (gaussianForm_mem_exteriorPower A))
      (by rw [smul_eq_mul]; lia)
  have key (j : ℕ) : ∀ y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ),
      Differentiable ℂ fun ζ ↦ berezin b (gaussianForm (D ζ) ^ j * y) := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using fun _ ↦ differentiable_const _
    | succ j ih =>
      intro y
      have h (A : Matrix κ κ ℂ) : berezin b (gaussianForm A ^ (j + 1) * y) =
          -∑ i, ∑ k, A i k * berezin b (gaussianForm A ^ j *
            (ι ℂ (Pi.single (toLex (i, 1)) 1) * ι ℂ (Pi.single (toLex (k, 0)) 1) * y)) := by
        simp only [gaussianForm, pow_succ, mul_neg, Finset.mul_sum, Algebra.mul_smul_comm,
          neg_mul, Finset.sum_mul, Algebra.smul_mul_assoc, mul_assoc, map_neg, map_sum, map_smul,
          smul_eq_mul]
      simp only [h]
      exact (Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun k _ ↦
        (hD i k).mul (ih _)).neg
  have hexp (A : Matrix κ κ ℂ) : berezin b (IsNilpotent.exp (gaussianForm A) * x) =
      ∑ j ∈ Finset.range N,
        algebraMap ℚ ℂ (j.factorial : ℚ)⁻¹ * berezin b (gaussianForm A ^ j * x) := by
    rw [IsNilpotent.exp_eq_sum (hpow A), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, map_rat_smul, Algebra.smul_def]
  simp only [hexp]
  exact Differentiable.fun_sum fun j _ ↦ (differentiable_const _).mul (key j _)

end ExteriorAlgebra
