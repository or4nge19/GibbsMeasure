/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.DuhamelFormula
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The Dyson map of a complex Banach algebra and its transpose under a trace

For a complex Banach algebra `A`, the Dyson map `D exp(X) = NormedSpace.expDeriv X` is complex
linear (`NormedSpace.expDeriv_complex_smul`), its left-normalised form is the conjugation average
`D exp(X)[V] e^{-X} = ∫₀¹ e^{sX} V e^{-sX} ds` (`NormedSpace.expDeriv_mul_exp_neg`), and for a
trace `τ` (`τ (a b) = τ (b a)`) the transpose of the conjugation average at `X` is the one at `-X`:
`τ (D exp(X)[V] e^{-X} J) = τ (V D exp(-X)[J] e^{X})` (`NormedSpace.trace_expDeriv_mul_exp_neg_mul`;
research note rs19 (R5-2), `E_Aᵀ = E_{-A}`). The Dyson map is the complex derivative of `exp`
restricted to `ℝ` (`NormedSpace.expDeriv_eq_restrictScalars_fderiv`), so `(X, V) ↦ D exp(X)[V]` is
analytic (`NormedSpace.analyticAt_expDeriv_apply`).
-/

@[expose] public section

open MeasureTheory

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- **The Dyson map is complex linear**: `D exp(X)[c V] = c D exp(X)[V]`. -/
theorem expDeriv_complex_smul (X : A) (c : ℂ) (V : A) :
    expDeriv X (c • V) = c • expDeriv X V := by
  rw [expDeriv_apply, expDeriv_apply, ← intervalIntegral.integral_smul]
  congr 1
  funext s
  rw [mul_smul_comm, smul_mul_assoc]

/-- **The conjugation average**: `D exp(X)[V] e^{-X} = ∫₀¹ e^{sX} V e^{-sX} ds`. -/
theorem expDeriv_mul_exp_neg (X V : A) :
    expDeriv X V * exp (-X) = ∫ s in (0 : ℝ)..1, exp (s • X) * V * exp (-(s • X)) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hint := (continuous_exp_smul_mul_mul_exp_one_sub_smul X X V).intervalIntegrable
    (μ := volume) 0 1
  rw [expDeriv_apply]
  refine (((ContinuousLinearMap.mul ℝ A).flip (exp (-X))).intervalIntegral_comp_comm
    hint).symm.trans ?_
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  rw [mul_assoc, ← exp_add_of_commute (((Commute.refl X).smul_left (1 - s)).neg_right)]
  congr 2
  module

/-- **The transpose of the conjugation average under a trace** (rs19 (R5-2), `E_Aᵀ = E_{-A}`):
for a continuous linear functional `τ` with `τ (a b) = τ (b a)`,
`τ (D exp(X)[V] e^{-X} J) = τ (V D exp(-X)[J] e^{X})`. -/
theorem trace_expDeriv_mul_exp_neg_mul (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (X V J : A) :
    τ (expDeriv X V * exp (-X) * J) = τ (V * (expDeriv (-X) J * exp X)) := by
  have h₂ := expDeriv_mul_exp_neg (-X) J
  rw [neg_neg] at h₂
  rw [expDeriv_mul_exp_neg, h₂]
  have hcont : ∀ (Y M : A), Continuous fun s : ℝ ↦ exp (s • Y) * M * exp (-(s • Y)) := by
    intro Y M
    let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    exact ((exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (exp_continuous.comp (continuous_id.smul continuous_const).neg)
  set L₁ := (τ.restrictScalars ℝ).comp ((ContinuousLinearMap.mul ℝ A).flip J)
  set L₂ := (τ.restrictScalars ℝ).comp (ContinuousLinearMap.mul ℝ A V)
  calc τ ((∫ s in (0 : ℝ)..1, exp (s • X) * V * exp (-(s • X))) * J)
      = L₁ (∫ s in (0 : ℝ)..1, exp (s • X) * V * exp (-(s • X))) := by simp [L₁]
    _ = ∫ s in (0 : ℝ)..1, L₁ (exp (s • X) * V * exp (-(s • X))) :=
        (L₁.intervalIntegral_comp_comm ((hcont X V).intervalIntegrable 0 1)).symm
    _ = ∫ s in (0 : ℝ)..1, L₂ (exp (s • -X) * J * exp (-(s • -X))) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [L₁, L₂, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.mul_apply', smul_neg, neg_neg, mul_assoc]
        rw [hτ (exp (s • X))]
        simp only [mul_assoc]
    _ = L₂ (∫ s in (0 : ℝ)..1, exp (s • -X) * J * exp (-(s • -X))) :=
        L₂.intervalIntegral_comp_comm ((hcont (-X) J).intervalIntegrable 0 1)
    _ = τ (V * ∫ s in (0 : ℝ)..1, exp (s • -X) * J * exp (-(s • -X))) := by simp [L₂]

/-- **The Dyson map is the complex derivative of `exp`**: `D exp(X) = exp′(X)` restricted to `ℝ`. -/
theorem expDeriv_eq_restrictScalars_fderiv (X : A) :
    expDeriv X = (fderiv ℂ exp X).restrictScalars ℝ := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact (hasFDerivAt_exp_expDeriv X).unique
    ((exp_analytic (𝕂 := ℂ) X).differentiableAt.hasFDerivAt.restrictScalars ℝ)

/-- **The Dyson map is analytic** in the base point and the direction jointly. -/
theorem analyticAt_expDeriv_apply (q : A × A) :
    AnalyticAt ℂ (fun p : A × A ↦ expDeriv p.1 p.2) q := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h : (fun p : A × A ↦ expDeriv p.1 p.2) = fun p ↦ fderiv ℂ exp p.1 p.2 := by
    funext p
    rw [expDeriv_eq_restrictScalars_fderiv]
    rfl
  rw [h]
  exact AnalyticAt.comp₂ (h := fun p : (A →L[ℂ] A) × A ↦ p.1 p.2)
    ((ContinuousLinearMap.id ℂ (A →L[ℂ] A)).analyticAt_bilinear _)
    ((exp_analytic (𝕂 := ℂ) q.1).fderiv.comp analyticAt_fst) analyticAt_snd

end NormedSpace
