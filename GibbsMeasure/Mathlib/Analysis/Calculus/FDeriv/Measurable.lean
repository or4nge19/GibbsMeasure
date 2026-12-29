/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Strong measurability of directional derivatives

Mathlib's `measurable_fderiv_apply_const` gives measurability of `x ↦ fderiv 𝕜 f x v` into a
Borel codomain. Into an arbitrary (possibly non-separable) normed space `F`, Bochner integration
needs *strong* measurability. For `f` differentiable on a second-countable domain this holds:
`fderiv ℝ f x v` is the pointwise limit of the continuous difference quotients
`(n + 1) • (f (x + (n + 1)⁻¹ • v) - f x)` (`Differentiable.stronglyMeasurable_fderiv_apply`).
-/

@[expose] public section

open Filter Topology MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A directional derivative `x ↦ fderiv ℝ f x v` of a differentiable `f` is strongly measurable,
whenever one of the domain and the codomain is second countable: it is the pointwise limit of the
continuous difference quotients `(n + 1) • (f (x + (n + 1)⁻¹ • v) - f x)`. -/
theorem Differentiable.stronglyMeasurable_fderiv_apply [SecondCountableTopologyEither E F]
    {f : E → F} (hf : Differentiable ℝ f) (v : E) :
    StronglyMeasurable fun x ↦ fderiv ℝ f x v := by
  have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun n ↦ Set.mem_Ioi.2 (by positivity))
  refine stronglyMeasurable_of_tendsto (u := atTop)
    (f := fun (n : ℕ) x ↦ ((n : ℝ) + 1)⁻¹⁻¹ • (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x))
    (fun n ↦ ?_) (tendsto_pi_nhds.2 fun x ↦ ?_)
  · exact (continuous_const.smul ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous)).stronglyMeasurable
  · exact ((hf x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.comp hseq

/-- `Differentiable.stronglyMeasurable_fderiv_apply`, almost-everywhere form. -/
theorem Differentiable.aestronglyMeasurable_fderiv_apply [SecondCountableTopologyEither E F]
    {f : E → F} (hf : Differentiable ℝ f) (v : E) {μ : Measure E} :
    AEStronglyMeasurable (fun x ↦ fderiv ℝ f x v) μ :=
  (hf.stronglyMeasurable_fderiv_apply v).aestronglyMeasurable
