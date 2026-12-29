/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Measurable
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.IntegrationByPartsHilbert

/-!
# Gaussian integration by parts for Banach-valued functionals

For a Gaussian measure `μ` on a separable Banach space `E`, a Cameron–Martin vector
`x : cameronMartin μ`, a real Banach space `G` and `F : E → G` differentiable with `F` and `DF`
of polynomial growth,

`∫ (x y) • F y ∂μ = ∫ (DF y) (cmCoe x) ∂μ`
(`ProbabilityTheory.cameronMartin_integral_smul_by_parts_polyGrowth`),

and for a centered Gaussian measure on a real Hilbert space `H`, with `C = covarianceOperator μ`,

`∫ ⟪x, h⟫ • F x ∂μ = ∫ (DF x) (C h) ∂μ`
(`ProbabilityTheory.IsGaussian.integral_inner_smul_eq_integral_fderiv_covarianceOperator`).

Both are the scalar formulas (`cameronMartin_integral_by_parts_polyGrowth`,
`IsGaussian.integral_inner_mul_eq_integral_fderiv_covarianceOperator`) applied to `ℓ ∘ F` for every
continuous linear functional `ℓ` on `G`, lifted by
`MeasureTheory.integral_eq_of_forall_dual_integral_eq`. Integrability of the two sides: `x ∈ L²(μ)`
and the polynomial weight is in `L²(μ)` (Fernique); `y ↦ (DF y) v` is strongly measurable
(`Differentiable.stronglyMeasurable_fderiv_apply`), with no separability assumption on `G`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- Postcomposing with a continuous linear functional preserves a polynomial bound on `F` and on
`DF`, with the constant multiplied by `‖ℓ‖`. -/
lemma growth_comp_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → G}
    (hF : Differentiable ℝ F) (ℓ : StrongDual ℝ G) {C : ℝ} {m : ℕ}
    (hF_growth : ∀ y, ‖F y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hF'_growth : ∀ y, ‖fderiv ℝ F y‖ ≤ C * (1 + ‖y‖) ^ m) :
    (∀ y, fderiv ℝ (fun z ↦ ℓ (F z)) y = ℓ.comp (fderiv ℝ F y)) ∧
      (∀ y, |ℓ (F y)| ≤ ‖ℓ‖ * C * (1 + ‖y‖) ^ m) ∧
      ∀ y, ‖fderiv ℝ (fun z ↦ ℓ (F z)) y‖ ≤ ‖ℓ‖ * C * (1 + ‖y‖) ^ m := by
  have hd : ∀ y, fderiv ℝ (fun z ↦ ℓ (F z)) y = ℓ.comp (fderiv ℝ F y) := fun y ↦
    (ℓ.hasFDerivAt.comp y (hF y).hasFDerivAt).fderiv
  refine ⟨hd, fun y ↦ ?_, fun y ↦ ?_⟩
  · calc |ℓ (F y)| = ‖ℓ (F y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖F y‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * (C * (1 + ‖y‖) ^ m) := mul_le_mul_of_nonneg_left (hF_growth y) (norm_nonneg _)
      _ = ‖ℓ‖ * C * (1 + ‖y‖) ^ m := by ring
  · rw [hd y]
    calc ‖ℓ.comp (fderiv ℝ F y)‖ ≤ ‖ℓ‖ * ‖fderiv ℝ F y‖ := ℓ.opNorm_comp_le _
      _ ≤ ‖ℓ‖ * (C * (1 + ‖y‖) ^ m) := mul_le_mul_of_nonneg_left (hF'_growth y) (norm_nonneg _)
      _ = ‖ℓ‖ * C * (1 + ‖y‖) ^ m := by ring

section CameronMartin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] [SecondCountableTopology E] {μ : Measure E} [IsGaussian μ]

omit [CompleteSpace G] in
/-- A polynomial weight `C (1 + ‖y‖) ^ m` is in `L²` of a Gaussian measure. -/
lemma memLp_two_mul_one_add_norm_pow (C : ℝ) (m : ℕ) :
    MemLp (fun y : E ↦ C * (1 + ‖y‖) ^ m) 2 μ := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  refine ((IsGaussian.integrable_one_add_norm_pow (μ := μ) (2 * m)).const_mul (C ^ 2)).congr
    (ae_of_all _ fun y ↦ ?_)
  simp only
  ring

omit [CompleteSpace G] in
/-- `y ↦ (x y) • F y` is integrable for a Cameron–Martin vector `x` and `F` continuous of
polynomial growth. -/
lemma integrable_cameronMartin_smul (x : cameronMartin μ) {F : E → G} (hF : Continuous F)
    {C : ℝ} {m : ℕ} (hF_growth : ∀ y, ‖F y‖ ≤ C * (1 + ‖y‖) ^ m) :
    Integrable (fun y ↦ x y • F y) μ := by
  have hx2 : MemLp (fun y ↦ x y) 2 μ := Lp.memLp (x : Lp ℝ 2 μ)
  have hprod : Integrable (fun y ↦ ‖x y‖ * (C * (1 + ‖y‖) ^ m)) μ :=
    hx2.norm.integrable_mul (memLp_two_mul_one_add_norm_pow C m)
  refine hprod.mono' (hx2.aestronglyMeasurable.smul hF.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hF_growth y) (norm_nonneg _)

omit [CompleteSpace G] in
/-- `y ↦ (DF y) v` is integrable for `F` differentiable with `DF` of polynomial growth. -/
lemma integrable_fderiv_apply_of_growth {F : E → G} (hF : Differentiable ℝ F) (v : E)
    {C : ℝ} {m : ℕ} (hF'_growth : ∀ y, ‖fderiv ℝ F y‖ ≤ C * (1 + ‖y‖) ^ m) :
    Integrable (fun y ↦ fderiv ℝ F y v) μ := by
  refine ((IsGaussian.integrable_one_add_norm_pow (μ := μ) m).const_mul (C * ‖v‖)).mono'
    (hF.aestronglyMeasurable_fderiv_apply v) (ae_of_all _ fun y ↦ ?_)
  calc ‖fderiv ℝ F y v‖ ≤ ‖fderiv ℝ F y‖ * ‖v‖ := (fderiv ℝ F y).le_opNorm v
    _ ≤ (C * (1 + ‖y‖) ^ m) * ‖v‖ := mul_le_mul_of_nonneg_right (hF'_growth y) (norm_nonneg _)
    _ = C * ‖v‖ * (1 + ‖y‖) ^ m := by ring

/-- **Gaussian integration by parts along a Cameron–Martin vector, Banach-valued.** For
`F : E → G` differentiable with `F` and `DF` of polynomial growth,
`∫ (x y) • F y ∂μ = ∫ (DF y) (cmCoe x) ∂μ`. -/
theorem cameronMartin_integral_smul_by_parts_polyGrowth
    (x : cameronMartin μ) (F : E → G) (hF : Differentiable ℝ F)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hF_growth : ∀ y, ‖F y‖ ≤ C * (1 + ‖y‖) ^ m)
    (hF'_growth : ∀ y, ‖fderiv ℝ F y‖ ≤ C * (1 + ‖y‖) ^ m) :
    ∫ y, x y • F y ∂μ = ∫ y, fderiv ℝ F y (cmCoe x) ∂μ := by
  refine integral_eq_of_forall_dual_integral_eq
    (integrable_cameronMartin_smul x hF.continuous hF_growth)
    (integrable_fderiv_apply_of_growth hF (cmCoe x) hF'_growth) fun ℓ ↦ ?_
  obtain ⟨hd, hg, hg'⟩ := growth_comp_strongDual hF ℓ hF_growth hF'_growth
  have h := cameronMartin_integral_by_parts_polyGrowth (μ := μ) x (fun y ↦ ℓ (F y))
    (ℓ.differentiable.comp hF) (by positivity) hg hg'
  simp only [map_smul, smul_eq_mul]
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [hd y])

omit [CompleteSpace G] in
/-- Witness for `cameronMartin_integral_smul_by_parts_polyGrowth` at `F = id` (`G = E`):
`∫ (x y) • y ∂μ = cmCoe x`. -/
theorem cameronMartin_integral_smul_self (x : cameronMartin μ) :
    ∫ y, x y • y ∂μ = cmCoe x := by
  have h := cameronMartin_integral_smul_by_parts_polyGrowth (μ := μ) x (fun y : E ↦ y)
    differentiable_id zero_le_one (m := 1) (fun y ↦ by simp)
    (fun y ↦ by
      simp only [fderiv_fun_id, pow_one, one_mul]
      exact (ContinuousLinearMap.norm_id_le).trans (by linarith [norm_nonneg y]))
  simpa [fderiv_fun_id] using h

end CameronMartin

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {μ : Measure H} [IsGaussian μ]

namespace IsGaussian

variable (μ)

/-- **Centered Gaussian integration by parts on a Hilbert space, Banach-valued.** For a centered
Gaussian `μ` on `H`, `h : H`, and `F : H → G` (`G` a real Banach space) differentiable with `F`
and `DF` of polynomial growth,
`∫ ⟪x, h⟫ • F x ∂μ = ∫ (DF x) (covarianceOperator μ h) ∂μ`. -/
theorem integral_inner_smul_eq_integral_fderiv_covarianceOperator
    (hmean0 : (∫ x : H, x ∂μ) = 0) (h : H)
    (F : H → G) (hF : Differentiable ℝ F)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hF_growth : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hF'_growth : ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ m) :
    ∫ x : H, ⟪x, h⟫_ℝ • F x ∂μ = ∫ x : H, fderiv ℝ F x (covarianceOperator μ h) ∂μ := by
  have hint : Integrable (fun x : H ↦ ⟪x, h⟫_ℝ • F x) μ := by
    refine ((IsGaussian.integrable_one_add_norm_pow (μ := μ) (m + 1)).const_mul
      (‖h‖ * C)).mono' ((continuous_id.inner continuous_const).aestronglyMeasurable.smul
        hF.continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪x, h⟫_ℝ| * ‖F x‖ ≤ (‖h‖ * (1 + ‖x‖)) * (C * (1 + ‖x‖) ^ m) := by
          refine mul_le_mul ?_ (hF_growth x) (norm_nonneg _) (by positivity)
          calc |⟪x, h⟫_ℝ| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm x h
            _ ≤ ‖h‖ * (1 + ‖x‖) := by nlinarith [norm_nonneg x, norm_nonneg h]
      _ = ‖h‖ * C * (1 + ‖x‖) ^ (m + 1) := by ring
  refine integral_eq_of_forall_dual_integral_eq hint
    (integrable_fderiv_apply_of_growth hF (covarianceOperator μ h) hF'_growth) fun ℓ ↦ ?_
  obtain ⟨hd, hg, hg'⟩ := growth_comp_strongDual hF ℓ hF_growth hF'_growth
  have hIBP := integral_inner_mul_eq_integral_fderiv_covarianceOperator (μ := μ) hmean0 h
    (fun x ↦ ℓ (F x)) (ℓ.differentiable.comp hF) (by positivity) hg hg'
  simp only [map_smul, smul_eq_mul]
  rw [hIBP]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [hd y])

omit [CompleteSpace G] in
/-- Witness for `integral_inner_smul_eq_integral_fderiv_covarianceOperator` at `F = id`
(`G = H`): `∫ ⟪x, h⟫ • x ∂μ = covarianceOperator μ h` for centered `μ`. -/
theorem integral_inner_smul_self_eq_covarianceOperator
    (hmean0 : (∫ x : H, x ∂μ) = 0) (h : H) :
    ∫ x : H, ⟪x, h⟫_ℝ • x ∂μ = covarianceOperator μ h := by
  have hI := integral_inner_smul_eq_integral_fderiv_covarianceOperator (μ := μ) hmean0 h
    (fun x : H ↦ x) differentiable_id zero_le_one (m := 1) (fun x ↦ by simp)
    (fun x ↦ by
      simp only [fderiv_fun_id, pow_one, one_mul]
      exact (ContinuousLinearMap.norm_id_le).trans (by linarith [norm_nonneg x]))
  simpa [fderiv_fun_id] using hI

end IsGaussian

end Hilbert

end ProbabilityTheory
