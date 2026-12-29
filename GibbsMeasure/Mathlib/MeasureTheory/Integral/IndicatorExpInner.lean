/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Exponential moments over an event

Cauchy–Schwarz for the exponential of a linear functional restricted to a measurable set: if
`μ S ≤ a` and `∫⁻ e^{⟪2G, x⟫} dμ ≤ e^{2c}`, then `∫⁻ 1_S(x) e^{⟪G, x⟫} dμ ≤ √a e^{c}`.

* `MeasureTheory.lintegral_indicator_mul_exp_inner_le`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **Cauchy–Schwarz for an exponential moment over an event**: for a measurable set `S` with
`μ S ≤ a` and a vector `G` with `∫⁻ e^{⟪2G, x⟫} dμ ≤ e^{2c}`,
`∫⁻ 1_S(x) e^{⟪G, x⟫} dμ ≤ √a e^{c}`. -/
theorem lintegral_indicator_mul_exp_inner_le (μ : Measure E) {S : Set E} (hS : MeasurableSet S)
    (G : E) {a c : ℝ} (ha : 0 ≤ a) (hSa : μ S ≤ ENNReal.ofReal a)
    (hG : ∫⁻ x, ENNReal.ofReal (Real.exp ⟪(2 : ℝ) • G, x⟫) ∂μ ≤
      ENNReal.ofReal (Real.exp (2 * c))) :
    ∫⁻ x, S.indicator 1 x * ENNReal.ofReal (Real.exp ⟪G, x⟫) ∂μ ≤
      ENNReal.ofReal (√a * Real.exp c) := by
  have hgm : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp ⟪G, x⟫) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (continuous_const.inner continuous_id).measurable)
  have hf2 : ∀ x, (S.indicator 1 x : ENNReal) ^ (2 : ℝ) = S.indicator 1 x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Pi.one_apply, ENNReal.one_rpow]
    · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hg2 : ∀ x, ENNReal.ofReal (Real.exp ⟪G, x⟫) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp ⟪(2 : ℝ) • G, x⟫) := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (p := 2) (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
      real_inner_smul_left, mul_comm]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (measurable_one.indicator hS).aemeasurable hgm.aemeasurable
  refine hH.trans ?_
  rw [lintegral_congr hf2, lintegral_indicator_one hS, lintegral_congr hg2]
  calc _ ≤ ENNReal.ofReal a ^ (1 / (2 : ℝ)) * ENNReal.ofReal (Real.exp (2 * c)) ^ (1 / (2 : ℝ)) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hSa (by norm_num)) (ENNReal.rpow_le_rpow hG (by norm_num))
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (p := 1 / 2) ha (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (p := 1 / 2) (Real.exp_pos _).le (by norm_num),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _), ← Real.exp_mul, ← Real.sqrt_eq_rpow]
        congr 3
        ring

end MeasureTheory
