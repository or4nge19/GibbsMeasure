/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Basic

/-!
# Two-sided tails of Gaussian functionals

* `ProbabilityTheory.gaussianReal_real_lt_abs_le`: for `g ∼ N(0, v)` and `t ≥ 0`,
  `P(|g| > t) ≤ 2 e^{-t²/(2v)}` (the Chernoff bound with the Gaussian moment generating function;
  for `v = 0` the right side is `2`);
* `ProbabilityTheory.stdGaussian_real_lt_abs_le`: for a functional `L` of a finite-dimensional
  real inner product space, `P(|L x| > t) ≤ 2 e^{-t²/(2‖L‖²)}` under the standard Gaussian, since
  `L` is `N(0, ‖L‖²)` (`variance_dual_stdGaussian`);
* `ProbabilityTheory.measure_lt_abs_le_of_lintegral_exp_le`: the same two-sided tail for any
  sub-Gaussian variable, `∫ e^{λ X} ≤ e^{λ² s/2}` for all `λ` (Gaussian domination).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The upper tail of `N(0, v)`: `P(g ≥ t) ≤ e^{-t²/(2v)}` for `v > 0`. -/
theorem gaussianReal_real_le_le {v : ℝ≥0} (hv : 0 < v) (t : ℝ) (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  have hv' : (0 : ℝ) < v := hv
  have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 v) t
    (div_nonneg ht hv'.le)
    (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) (t / v))
  rw [mgf_id_gaussianReal, ← Real.exp_add] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  field_simp
  ring

/-- **The two-sided Gaussian tail**: `P(|g| > t) ≤ 2 e^{-t²/(2v)}` for `g ∼ N(0, v)`, `t ≥ 0`. -/
theorem gaussianReal_real_lt_abs_le (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / (2 * v)) := by
  rcases eq_zero_or_pos v with hv | hv
  · rw [hv, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    have : (0 : ℝ) ∉ {x : ℝ | t < |x|} := by simpa using ht
    simp only [Set.indicator_of_notMem this, ENNReal.toReal_zero]
    positivity
  have hsub : {x : ℝ | t < |x|} ⊆ {x | t ≤ x} ∪ {x | t ≤ -x} := by
    intro x hx
    rcases le_or_gt 0 x with h | h
    · exact Or.inl (by simp only [Set.mem_ofPred_eq, abs_of_nonneg h] at hx; exact hx.le)
    · exact Or.inr (by simp only [Set.mem_ofPred_eq, abs_of_neg h] at hx; exact hx.le)
  have hneg : (gaussianReal 0 v).real {x | t ≤ -x} = (gaussianReal 0 v).real {x | t ≤ x} := by
    have hmap : (gaussianReal 0 v).map (fun x ↦ -x) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    conv_rhs => rw [← hmap]
    change _ = ((gaussianReal 0 v).map (fun x ↦ -x)).real (Set.Ici t)
    rw [map_measureReal_apply measurable_neg measurableSet_Ici]
    rfl
  calc (gaussianReal 0 v).real {x | t < |x|}
      ≤ (gaussianReal 0 v).real ({x | t ≤ x} ∪ {x | t ≤ -x}) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 v).real {x | t ≤ x} + (gaussianReal 0 v).real {x | t ≤ -x} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t ^ 2 / (2 * v)) := by
        rw [hneg, two_mul]
        exact add_le_add (gaussianReal_real_le_le hv t ht) (gaussianReal_real_le_le hv t ht)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The tail of a Gaussian functional**: under the standard Gaussian of `E`,
`P(|L x| > t) ≤ 2 e^{-t²/(2‖L‖²)}` for `t ≥ 0`. -/
theorem stdGaussian_real_lt_abs_le (L : StrongDual ℝ E) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | t < |L x|} ≤ 2 * Real.exp (-t ^ 2 / (2 * ‖L‖ ^ 2)) := by
  have hmap : (stdGaussian E).map L = gaussianReal 0 ⟨‖L‖ ^ 2, by positivity⟩ := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    congr
    exact Real.toNNReal_of_nonneg (by positivity)
  have hset : {x : E | t < |L x|} = L ⁻¹' {y : ℝ | t < |y|} := rfl
  rw [hset, ← map_measureReal_apply L.continuous.measurable
    (measurableSet_lt measurable_const continuous_abs.measurable), hmap]
  exact gaussianReal_real_lt_abs_le _ ht

/-- **The sub-Gaussian tail**: if `∫ e^{λ X} ≤ e^{λ² s/2}` for every real `λ`, with `s > 0`, then
`μ {a < |X|} ≤ 2 e^{-a²/(2s)}` for `a ≥ 0` (Markov at `λ = ±a/s`). -/
theorem measure_lt_abs_le_of_lintegral_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {s : ℝ} (hs : 0 < s)
    (h : ∀ c : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (c ^ 2 * s / 2))) {a : ℝ} (ha : 0 ≤ a) :
    μ {ω | a < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * s))) := by
  have hone : ∀ (c : ℝ) (Y : Ω → ℝ), Measurable Y → 0 ≤ c →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c * Y ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (c ^ 2 * s / 2))) →
      μ {ω | a ≤ Y ω} ≤ ENNReal.ofReal (Real.exp (c ^ 2 * s / 2 - c * a)) := by
    intro c Y hY hc hY'
    have hmeas : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (c * Y ω))) μ :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hY))).aemeasurable
    have hmarkov := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (Real.exp (c * a)))
    have hsub : {ω | a ≤ Y ω} ⊆ {ω | ENNReal.ofReal (Real.exp (c * a)) ≤
        ENNReal.ofReal (Real.exp (c * Y ω))} := fun ω hω ↦
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hc))
    have hcancel : ENNReal.ofReal (Real.exp (-(c * a))) *
        ENNReal.ofReal (Real.exp (c * a)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    calc μ {ω | a ≤ Y ω} = ENNReal.ofReal (Real.exp (-(c * a))) *
          (ENNReal.ofReal (Real.exp (c * a)) * μ {ω | a ≤ Y ω}) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(c * a))) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (c * Y ω)) ∂μ := by
          gcongr
          exact (mul_le_mul_right (measure_mono hsub) _).trans hmarkov
      _ ≤ ENNReal.ofReal (Real.exp (-(c * a))) * ENNReal.ofReal (Real.exp (c ^ 2 * s / 2)) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (c ^ 2 * s / 2 - c * a)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          ring
  have hc : 0 ≤ a / s := div_nonneg ha hs.le
  have hval : (a / s) ^ 2 * s / 2 - a / s * a = -a ^ 2 / (2 * s) := by
    field_simp
    ring
  have h1 := hone (a / s) X hX hc (h _)
  have h2 := hone (a / s) (fun ω ↦ -X ω) hX.neg hc (by
    have := h (-(a / s))
    simpa [neg_mul, mul_neg, neg_sq] using this)
  rw [hval] at h1 h2
  have hsub : {ω | a < |X ω|} ⊆ {ω | a ≤ X ω} ∪ {ω | a ≤ -X ω} := by
    intro ω hω
    rcases le_or_gt 0 (X ω) with hx | hx
    · exact Or.inl (by simp only [Set.mem_ofPred_eq, abs_of_nonneg hx] at hω; exact hω.le)
    · exact Or.inr (by simp only [Set.mem_ofPred_eq, abs_of_neg hx] at hω; exact hω.le)
  calc μ {ω | a < |X ω|} ≤ μ ({ω | a ≤ X ω} ∪ {ω | a ≤ -X ω}) := measure_mono hsub
    _ ≤ μ {ω | a ≤ X ω} + μ {ω | a ≤ -X ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * s))) +
        ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * s))) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * s))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1
        ring

end ProbabilityTheory
