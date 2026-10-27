/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianAnalytic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCompletion
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytic families of Berezin densities

The Gaussian Berezin integral `∫ e^{-ψ̄ A ψ} x` is a polynomial in the entries of `A` and linear in
`x`; the Berezin density `(det D₀)⁻¹ e^c ∫ e^{-ψ̄ A ψ} e^V` is therefore analytic, in several
complex variables, wherever the entries of `A`, the scalar `c` and the even interaction `V` are
(`ExteriorAlgebra.analyticOnNhd_berezin_exp_gaussianForm_mul`,
`ExteriorAlgebra.analyticOnNhd_berezinDensity`). This is the analytic form of
`ExteriorAlgebra.differentiable_berezin_exp_gaussianForm_mul` (entire dependence on one variable)
and of `ExteriorAlgebra.continuousOn_berezinDensity`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ExteriorAlgebra

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {s : Set E}

/-- **Analytic dependence of the Gaussian Berezin integrals**: if every entry of `D x` is analytic
on `s`, then so is `∫ exp(-ψ̄ D(x) ψ) y`, for every `y`. -/
theorem analyticOnNhd_berezin_exp_gaussianForm_mul {D : E → Matrix κ κ ℂ}
    (hD : ∀ i j, AnalyticOnNhd ℂ (fun x ↦ D x i j) s) (y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    AnalyticOnNhd ℂ (fun x ↦
      berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm (D x)) * y)) s := by
  set b := Pi.basisFun ℂ (κ ×ₗ Fin 2)
  set N := Fintype.card (κ ×ₗ Fin 2) + 1
  have hpow (A : Matrix κ κ ℂ) : gaussianForm A ^ N = 0 :=
    eq_zero_of_mem_exteriorPower b (SetLike.pow_mem_graded _ (gaussianForm_mem_exteriorPower A))
      (by rw [smul_eq_mul]; lia)
  have key (j : ℕ) : ∀ y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ),
      AnalyticOnNhd ℂ (fun x ↦ berezin b (gaussianForm (D x) ^ j * y)) s := by
    induction j with
    | zero => simpa only [pow_zero, one_mul] using fun _ ↦ analyticOnNhd_const
    | succ j ih =>
      intro y
      have h (A : Matrix κ κ ℂ) : berezin b (gaussianForm A ^ (j + 1) * y) =
          -∑ i, ∑ k, A i k * berezin b (gaussianForm A ^ j *
            (ι ℂ (Pi.single (toLex (i, 1)) 1) * ι ℂ (Pi.single (toLex (k, 0)) 1) * y)) := by
        simp only [gaussianForm, pow_succ, mul_neg, Finset.mul_sum, Algebra.mul_smul_comm,
          neg_mul, Finset.sum_mul, Algebra.smul_mul_assoc, mul_assoc, map_neg, map_sum, map_smul,
          smul_eq_mul]
      simp only [h]
      exact (Finset.analyticOnNhd_fun_sum _ fun i _ ↦ Finset.analyticOnNhd_fun_sum _ fun k _ ↦
        (hD i k).mul (ih _)).neg
  have hexp (A : Matrix κ κ ℂ) : berezin b (IsNilpotent.exp (gaussianForm A) * y) =
      ∑ j ∈ Finset.range N,
        algebraMap ℚ ℂ (j.factorial : ℚ)⁻¹ * berezin b (gaussianForm A ^ j * y) := by
    rw [IsNilpotent.exp_eq_sum (hpow A), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, map_rat_smul, Algebra.smul_def]
  simp only [hexp]
  exact Finset.analyticOnNhd_fun_sum _ fun j _ ↦ analyticOnNhd_const.mul (key j _)

variable {w : κ ×ₗ Fin 2 → ℝ} [Fact (∀ q, 0 < w q)]

/-- The Berezin integral `∫ e^{-ψ̄ A ψ} x` is analytic in the matrix `A` and the even interaction
`x` jointly: it is linear in `x`, which ranges over a finite-dimensional space. -/
theorem analyticOnNhd_berezin_exp_gaussianForm_mul_val {A : E → Matrix κ κ ℂ}
    {x : E → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun θ ↦ A θ i j) s) (hx : AnalyticOnNhd ℂ x s) :
    AnalyticOnNhd ℂ (fun θ ↦ berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (A θ)) * WeightedEven.val _ _ (x θ))) s := by
  let B := Module.finBasis ℂ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w)
  have hexp (θ : E) : berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (A θ)) * WeightedEven.val _ _ (x θ)) =
      ∑ i, B.repr (x θ) i * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (A θ)) * WeightedEven.val _ _ (B i)) := by
    conv_lhs => rw [← B.sum_repr (x θ)]
    simp only [map_sum, map_smul, Finset.mul_sum, Algebra.mul_smul_comm, smul_eq_mul]
  have hcoord (i : Fin (Module.finrank ℂ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w))) :
      AnalyticOnNhd ℂ (fun θ ↦ B.repr (x θ) i) s := fun θ hθ ↦
    ((LinearMap.toContinuousLinearMap (B.coord i)).analyticAt (x θ)).comp (hx θ hθ)
  have heq : (fun θ ↦ berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (A θ)) * WeightedEven.val _ _ (x θ))) = fun θ ↦
      ∑ i, B.repr (x θ) i * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (A θ)) * WeightedEven.val _ _ (B i)) := funext hexp
  rw [heq]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ ↦
    (hcoord i).mul (analyticOnNhd_berezin_exp_gaussianForm_mul hA _)

/-- **Analytic dependence of the Berezin density** on the action, the scalar and the
interaction. -/
theorem analyticOnNhd_berezinDensity [DecidableEq κ] (D₀ : Matrix κ κ ℂ) {A : E → Matrix κ κ ℂ}
    {c : E → ℂ}
    {V : E → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun θ ↦ A θ i j) s) (hc : AnalyticOnNhd ℂ c s)
    (hV : AnalyticOnNhd ℂ V s) :
    AnalyticOnNhd ℂ (fun θ ↦ berezinDensity D₀ (A θ) (c θ) (V θ)) s := by
  have hexp : AnalyticOnNhd ℂ (fun θ ↦ NormedSpace.exp (V θ)) s := fun θ hθ ↦
    (NormedSpace.exp_analytic (𝕂 := ℂ) (V θ)).comp (hV θ hθ)
  exact (analyticOnNhd_const.mul hc.cexp).mul
    (analyticOnNhd_berezin_exp_gaussianForm_mul_val hA hexp)

end ExteriorAlgebra
