/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepSources
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Witnesses for exponential sources in Markov and reference steps

A two-state input has a nonzero source and a nonconstant observable, with an exact
exponential transform. A two-state reference law is a probability measure. Counterexamples
show why unit kernel mass and finite input mass are required.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory LatticeGauge.LargeField
open scoped ENNReal

/-- A nonzero source and a nonconstant observable on a two-point input. -/
theorem source_witness :
    let μ : Measure Bool := Measure.dirac false + Measure.dirac true
    let V : Unit → Bool → ℂ := fun _ b ↦ if b then 1 else 0
    let f : Bool → ℂ := fun b ↦ if b then 1 else 0
    AnalyticOnNhd ℂ (fun z : Unit → ℂ ↦ ∫ b,
      (∫ c, f c ∂(Kernel.id : Kernel Bool Bool) b) *
        Complex.exp (∑ i, z i * V i b) ∂μ) Set.univ ∧
      V () true ≠ 0 ∧ f false ≠ f true := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num⟩
  refine Kernel.analyticOnNhd_integral_exp_apply
    (μ := Measure.dirac false + Measure.dirac true)
    (V := fun (_ : Unit) (b : Bool) ↦ if b then 1 else 0)
    (F := fun b : Bool ↦ if b then 1 else 0) (C := 1) Kernel.id ?_ ?_ ?_ ?_
  · intro i
    exact (measurable_of_countable _).aestronglyMeasurable
  · intro R hR
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp R)
    exact ae_of_all _ fun b ↦ by cases b <;> simp [hR]
  · exact (measurable_of_countable _).stronglyMeasurable
  · intro b
    cases b <;> norm_num

/-- The nonzero-source transform is the usual exponential, rather than a vacuous zero integral. -/
theorem source_witness_value (z : ℂ) :
    (∫ b : Bool, (if b then (1 : ℂ) else 0) *
      Complex.exp (z * if b then 1 else 0)
        ∂(Measure.dirac false + Measure.dirac true)) = Complex.exp z := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp

/-- Unit kernel mass is forced: doubling a Markov kernel doubles the constant test integral. -/
theorem kernel_mass_falsifier :
    (∫ _b : Bool, (1 : ℂ) ∂(Kernel.const Bool ((2 : ℝ≥0∞) • Measure.dirac true)) true) ≠ 1 := by
  norm_num [Kernel.const_apply, integral_smul_measure]

/-- The `R = 0` moment condition already rules out infinite input mass. -/
theorem exponential_moment_finite_mass_falsifier :
    ¬ Integrable (fun _ : ℝ ↦ Real.exp (0 * (0 : ℝ))) volume := by
  simp [integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0),
    not_isFiniteMeasure_iff]

/-- A genuine two-state reference resampling: full island, no gauge edges, zero action. -/
theorem reference_law_witness :
    let ν : Measure (ZMod 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    IsProbabilityMeasure (referenceLaw ν (Finset.univ : Finset Unit) ∅ Set.univ
      (fun _ ↦ 0)) := by
  dsimp only
  let : TopologicalSpace (ZMod 2) := ⊥
  let : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  let ν : Measure (ZMod 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have : IsProbabilityMeasure ν := ⟨by
    norm_num [ν, Measure.smul_apply]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  have : ν.IsOpenPosMeasure := by
    constructor
    rintro U hU ⟨x, hx⟩ hzero
    have h := measure_mono (Set.singleton_subset_iff.mpr hx) (μ := ν)
    rw [hzero] at h
    norm_num [ν, Measure.smul_apply] at h
  exact isProbabilityMeasure_referenceLaw ν _ _ isOpen_univ (Set.mem_univ _)
    measurable_const (fun _ ↦ le_rfl)
