/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Exponential moments of the norm under a Gaussian measure

For a Gaussian measure `μ` on a complete separable normed space, `x ↦ exp (C ‖x‖)` is integrable
for every real `C` (`ProbabilityTheory.IsGaussian.integrable_exp_mul_norm`), from Fernique's theorem
(`ProbabilityTheory.IsGaussian.exists_integrable_exp_sq`) and `C t ≤ C²/(4c) + c t²`. Hence every
a.e. strongly measurable function of exponential growth, `‖f x‖ ≤ C e^{C ‖x‖}`, is integrable
(`ProbabilityTheory.IsGaussian.integrable_of_norm_le_mul_exp_mul_norm`).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] (μ : Measure E) [IsGaussian μ]

/-- **Exponential moments of the norm** (from Fernique's theorem): under a Gaussian measure,
`x ↦ exp (C ‖x‖)` is integrable for every real `C`. -/
theorem integrable_exp_mul_norm (C : ℝ) : Integrable (fun x ↦ Real.exp (C * ‖x‖)) μ := by
  obtain ⟨c, hc, hint⟩ := exists_integrable_exp_sq μ
  have h4c : 0 < 4 * c := by linarith
  refine (hint.const_mul (Real.exp (C ^ 2 / (4 * c)))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [div_add' _ _ _ h4c.ne', le_div_iff₀ h4c]
  nlinarith [sq_nonneg (2 * c * ‖x‖ - C)]

/-- **Functions of exponential growth are Gaussian integrable**: an a.e. strongly measurable `f`
with `‖f x‖ ≤ C e^{C ‖x‖}` is integrable under a Gaussian measure. -/
theorem integrable_of_norm_le_mul_exp_mul_norm {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C * Real.exp (C * ‖x‖)) :
    Integrable f μ :=
  ((integrable_exp_mul_norm μ C).const_mul C).mono' hf (Filter.Eventually.of_forall hC)

end ProbabilityTheory.IsGaussian
