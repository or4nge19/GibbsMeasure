/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianFactorization
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# Gaussian integrals of exponentials

This file owns the normalized Gaussian integral of an exponential in a weighted even exterior
algebra.  The Gaussian integral is contractive, so its deviation from one is bounded by the
usual Banach-algebra exponential remainder.  The construction is continuous in the interaction.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra

namespace ExteriorAlgebra.WeightedEven

variable {κ N J : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]

/-- The normalized Gaussian integral of the exponential of an even Grassmann interaction. -/
def gaussianIntegralExp
    (V : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) : WeightedEven b₂ w :=
  gaussianIntegral b₂ w wW ν (NormedSpace.exp V)

omit [Fact (∀ j, 0 < w j)] in
/-- The normalized Gaussian integral sends the zero interaction to one. -/
@[simp]
theorem gaussianIntegralExp_zero : gaussianIntegralExp b₂ w wW ν 0 = 1 := by
  rw [gaussianIntegralExp, NormedSpace.exp_zero]
  exact gaussianIntegral_one b₂ w wW ν

/-- Contractivity of the Gaussian integral transfers the sharp exponential remainder bound. -/
theorem norm_gaussianIntegralExp_sub_one_le (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2)
    (V : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :
    ‖gaussianIntegralExp b₂ w wW ν V - 1‖ ≤ Real.exp ‖V‖ - 1 := by
  rw [gaussianIntegralExp, ← gaussianIntegral_one b₂ w wW ν, ← map_sub]
  exact (norm_gaussianIntegral_le b₂ w wW ν hwW hν _).trans
    (NormedSpace.norm_exp_sub_one_le V)

/-- On the unit ball, the normalized Gaussian remainder is at most twice the interaction norm.
-/
theorem norm_gaussianIntegralExp_sub_one_le_two_mul (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2)
    {V : WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))} (hV : ‖V‖ ≤ 1) :
    ‖gaussianIntegralExp b₂ w wW ν V - 1‖ ≤ 2 * ‖V‖ := by
  rw [gaussianIntegralExp, ← gaussianIntegral_one b₂ w wW ν, ← map_sub]
  exact (norm_gaussianIntegral_le b₂ w wW ν hwW hν _).trans
    (NormedSpace.norm_exp_sub_one_le_two_mul hV)

/-- The normalized Gaussian integral of an exponential depends continuously on the interaction.
-/
theorem continuous_gaussianIntegralExp : Continuous (gaussianIntegralExp b₂ w wW ν) := by
  apply (LinearMap.continuous_of_finiteDimensional (gaussianIntegral b₂ w wW ν)).comp
  exact continuous_iff_continuousAt.2 fun x ↦
    (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

end ExteriorAlgebra.WeightedEven
