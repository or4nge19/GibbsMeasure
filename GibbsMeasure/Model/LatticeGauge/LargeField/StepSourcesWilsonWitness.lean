/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepSources

/-!
# Witnesses for Wilson sources in normalized reference steps

An SU(2) field on a four-dimensional finite torus has a plaquette of cost four. A
point-supported smearing gives a nonzero source and a nonconstant Wilson observable.
A nonempty reference island with negative constant action witnesses the reference-step,
Wilson-kernel and positive real tilt adapters at the same data.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.LargeField Set Matrix
open scoped ENNReal

namespace WilsonWitness

abbrev Gauge := specialUnitaryGroup (Fin 2) ℂ
abbrev Link := LatticeLink (Fin 4 → ZMod 2) (Fin 4)

def rho : Gauge →* unitaryGroup (Fin 2) ℂ := specialUnitaryGroup.toUnitary

theorem measurable_rho (i j : Fin 2) :
    Measurable fun g : Gauge ↦ (rho g : Matrix (Fin 2) (Fin 2) ℂ) i j :=
  (continuous_subtype_val.matrix_elem i j).measurable

def minusOne : Gauge := ⟨-1, by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  exact ⟨by simp, by simp [det_neg]⟩⟩

def p₀ : LatticePlaquette (Fin 4 → ZMod 2) (Fin 4) :=
  LatticePlaquette.ofNe 0 (by decide : (0 : Fin 4) ≠ 1)

def badField (b : Link) : Gauge := if b = ⟨0, 0⟩ then minusOne else 1

/-- A nonempty reference island, disjoint from the link carrying the nonzero holonomy. -/
def island : Finset Link := {⟨0, 2⟩}

open scoped Classical in
def smear (x : Fin 4 → ℝ) : ℝ :=
  if x = rectBarycentre (𝔫 := fun _ ↦ 2) 1 p₀ then 1 else 0

def action (U : Link → Gauge) : ℝ := smearedAction rho 1 1 smear U

theorem periodise_smear :
    periodise 2 smear (rectBarycentre (𝔫 := fun _ ↦ 2) 1 p₀) = 1 := by
  classical
  rw [periodise_eq_of_mem 2 ?_ ?_]
  · simp [smear]
  · intro y hy i
    have he : y = rectBarycentre (𝔫 := fun _ ↦ 2) 1 p₀ := by
      by_contra h
      simp [smear, h] at hy
    rw [he]
    fin_cases i <;> norm_num [p₀, rectBarycentre, LatticePlaquette.ofNe]
  · intro i
    fin_cases i <;> norm_num [p₀, rectBarycentre, LatticePlaquette.ofNe]

theorem cost_bad : plaquetteCost (d := 3) (N := 1) rho badField p₀ = 4 := by
  classical
  norm_num [plaquetteCost, plaquetteHolonomy, squareHolonomy, p₀,
    LatticePlaquette.ofNe, badField, rho, minusOne, Matrix.trace, Fin.sum_univ_two,
    funext_iff]
  all_goals
    split_ifs with h
    · exact absurd h (by decide)
    · norm_num

theorem action_bad_pos : 0 < action badField := by
  classical
  have hnonneg (p : LatticePlaquette (Fin 4 → ZMod 2) (Fin 4)) :
      0 ≤ periodise 2 smear (rectBarycentre (𝔫 := fun _ ↦ 2) 1 p) *
        plaquetteCost (d := 3) (N := 1) rho badField p :=
    mul_nonneg (tsum_nonneg fun _ ↦ by simp only [smear]; split_ifs <;> norm_num)
      (plaquetteCost_nonneg (d := 3) (N := 1) rho _ _)
  have h := Finset.single_le_sum (s := Finset.univ) (fun p _ ↦ hnonneg p)
    (Finset.mem_univ p₀)
  rw [periodise_smear, cost_bad, one_mul] at h
  simpa only [action, smearedAction, Nat.cast_one, mul_one, one_mul] using
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) h

theorem action_one : action (1 : Link → Gauge) = 0 := by
  classical
  simp [action, smearedAction, plaquetteCost, plaquetteHolonomy, squareHolonomy,
    rho, Matrix.trace]

/-- The actual Wilson source on a four-dimensional torus is nonzero and nonconstant. -/
theorem wilson_source_nontrivial :
    action badField ≠ 0 ∧ action badField ≠ action (1 : Link → Gauge) :=
  ⟨action_bad_pos.ne', by rw [action_one]; exact action_bad_pos.ne'⟩

def input : Measure (Link → Gauge) := Measure.dirac badField + Measure.dirac 1

instance input_finite : IsFiniteMeasure input := by unfold input; infer_instance

def bound : ℝ :=
  ∑ p : LatticePlaquette (Fin 4 → ZMod 2) (Fin 4),
    |periodise 2 smear (rectBarycentre (𝔫 := fun _ ↦ 2) 1 p)| *
      (2 * Fintype.card (Fin 2))

theorem action_bound (U : Link → Gauge) : ‖(action U : ℂ)‖ ≤ bound := by
  classical
  simpa only [action, bound, Complex.norm_real, Real.norm_eq_abs, Nat.cast_one,
    mul_one, one_mul] using abs_smearedAction_le (d := 3) (N := 1) rho 1 smear U

theorem measurable_action : Measurable action :=
  measurable_smearedAction (d := 3) (N := 1) rho measurable_rho 1 smear

theorem action_measurable : StronglyMeasurable (fun U : Link → Gauge ↦ (action U : ℂ)) :=
  (Complex.measurable_ofReal.comp measurable_action).stronglyMeasurable

/-- A negative constant action has a positive finite normalizer on this reference slice. -/
theorem negative_normalizer :
    referenceNormalizer (Measure.dirac (1 : Gauge)) island ∅ univ
      (fun _ ↦ -1) = ENNReal.ofReal (Real.exp 1) := by
  classical
  simp [referenceNormalizer, referenceWeight]

/-- The nonzero Wilson insertion and nonconstant Wilson observable pass through the actual
reference-step adapter with a negative action, outside its nonnegative specialization. -/
theorem wilson_reference_witness :
    AnalyticOnNhd ℂ (fun z : Unit → ℂ ↦ ∑ _o ∈ ({()} : Finset Unit), ∫ U in univ,
      (∫ x, (action x : ℂ) ∂productKernel
        (islandSlice (Measure.dirac (1 : Gauge)) island ∅)
        (fun _ ξ ↦ referenceWeight island univ (fun _ ↦ -1) ξ /
          referenceNormalizer (Measure.dirac (1 : Gauge)) island ∅ univ (fun _ ↦ -1))
        (islandPlace island) U) *
          Complex.exp (∑ i, z i * (action U : ℂ)) ∂input) univ := by
  have := input_finite
  refine analyticOnNhd_integral_exp_referenceStep_of_normalizer
    (ν := Measure.dirac (1 : Gauge)) (μ := input) measurable_id {()} (fun _ ↦ univ)
    (fun _ ↦ island) (fun _ ↦ ∅) MeasurableSet.univ
    (fun _ ↦ measurable_const) ?_ ?_
    (fun _ ↦ action_measurable.aestronglyMeasurable) ?_ action_measurable action_bound
  · intro _ _ _
    rw [negative_normalizer]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · intro _ _ _
    rw [negative_normalizer]
    exact ENNReal.ofReal_ne_top
  · exact integrable_exp_sum_norm_smearedAction (μ := input) (d := 3) (N := 1)
      rho measurable_rho 1 (fun _ : Unit ↦ smear)

/-- The Wilson-specific insertion adapter uses that same normalized reference kernel. -/
theorem wilson_kernel_witness :
    let P := productKernel
      (islandSlice (Measure.dirac (1 : Gauge)) island ∅)
      (fun _ ξ ↦ referenceWeight island univ (fun _ ↦ -1) ξ /
        referenceNormalizer (Measure.dirac (1 : Gauge)) island ∅ univ (fun _ ↦ -1))
      (islandPlace island)
    AnalyticOnNhd ℂ (fun z : Unit → ℂ ↦ ∫ U,
      (∫ x, (action x : ℂ) ∂P U) *
        Complex.exp (∑ i, z i * smearedAction rho 1 1 smear U) ∂input) univ := by
  have := input_finite
  dsimp only
  have hZ0 : referenceNormalizer (Measure.dirac (1 : Gauge)) island ∅ univ
      (fun _ ↦ -1) ≠ 0 := by
    rw [negative_normalizer]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hZt : referenceNormalizer (Measure.dirac (1 : Gauge)) island ∅ univ
      (fun _ ↦ -1) ≠ ∞ := by rw [negative_normalizer]; exact ENNReal.ofReal_ne_top
  let P : Kernel (Link → Gauge) (Link → Gauge) := productKernel
    (islandSlice (Measure.dirac (1 : Gauge)) island ∅)
    (fun _ ξ ↦ referenceWeight island univ (fun _ ↦ -1) ξ /
      referenceNormalizer (Measure.dirac (1 : Gauge)) island ∅ univ (fun _ ↦ -1))
    (islandPlace island)
  have hP : IsMarkovKernel P := by
    refine isMarkovKernel_productKernel _ ?_ (measurable_islandPlace island) ?_
    · exact measurable_referenceWeight_div_of_measurableSet _
        MeasurableSet.univ measurable_const
    · intro x
      exact lintegral_referenceWeight_div_of_normalizer _ _ _ _ _ hZ0 hZt
  exact analyticOnNhd_integral_exp_smearedAction (μ := input) (d := 3) (N := 1)
    rho measurable_rho P 1 (fun _ : Unit ↦ smear) action_measurable action_bound

/-- The nonzero real Wilson source is the positive tilt of the same reference step. -/
theorem wilson_real_tilt_witness :
    (∫ x, (action x : ℂ) ∂referenceStep (Measure.dirac (1 : Gauge)) id
      ({()} : Finset Unit) (fun _ ↦ univ) (fun _ ↦ island) (fun _ ↦ ∅) univ
      (fun _ _ _ ↦ -1)
      (input.withDensity (fun U ↦ ENNReal.ofReal (Real.exp (action U))))) =
      ∑ _o ∈ ({()} : Finset Unit), ∫ U in univ, (Real.exp (action U) : ℂ) *
        ∫ x, (action x : ℂ) ∂productKernel
          (islandSlice (Measure.dirac (1 : Gauge)) island ∅)
          (fun _ ξ ↦ referenceWeight island univ (fun _ ↦ -1) ξ /
            referenceNormalizer (Measure.dirac (1 : Gauge)) island ∅ univ (fun _ ↦ -1))
          (islandPlace island) U ∂input := by
  have := input_finite
  have hw : Integrable (fun U ↦ Real.exp (action U)) input := by
    refine Integrable.of_bound
      measurable_action.exp.aestronglyMeasurable
      (Real.exp bound) (ae_of_all _ fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h := action_bound U
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  refine integral_referenceStep_withDensity_ofReal_of_normalizer
    (ν := Measure.dirac (1 : Gauge)) (μ := input) measurable_id {()} (fun _ ↦ univ)
    (fun _ ↦ island) (fun _ ↦ ∅) MeasurableSet.univ
    (fun _ ↦ measurable_const) ?_ ?_ (fun _ _ ↦ MeasurableSet.univ) hw
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) action_measurable action_bound
  · intro _ _ _
    rw [negative_normalizer]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  · intro _ _ _
    rw [negative_normalizer]
    exact ENNReal.ofReal_ne_top

end WilsonWitness
