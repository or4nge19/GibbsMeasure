/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The determinant of a linear isometry

`LinearIsometry.abs_det_toLinearMap`: a linear isometry `f` of a real normed space has
`|det f| = 1`. In finite dimension `f` is surjective, maps the unit ball onto itself, and an
additive Haar measure scales by `|det f|` under `f` (`Measure.addHaar_image_linearMap`); in
infinite dimension the determinant is `1` by convention.

Searched: Mathlib at the pin (`LinearMap.det`, `addHaar_image_linearMap`,
`LinearIsometryEquiv`, `normDet_eq_abs_det`, `Matrix.det_of_mem_unitary`): determinants of
isometries only for inner product spaces and matrices, none for a normed space.
-/

@[expose] public section

namespace LinearIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A linear isometry of a real normed space has determinant `± 1`.** -/
theorem abs_det_toLinearMap (f : E →ₗᵢ[ℝ] E) : |LinearMap.det f.toLinearMap| = 1 := by
  by_cases hE : Module.Finite ℝ E
  swap
  · rw [LinearMap.det_eq_one_of_not_module_finite hE, abs_one]
  have := hE
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective (f := f.toLinearMap)).1 f.injective
  let e := LinearIsometryEquiv.ofSurjective f hsurj
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  have himage : (f.toLinearMap : E → E) '' Metric.ball 0 1 = Metric.ball 0 1 := by
    have h := e.toIsometryEquiv.image_ball 0 1
    simpa [e] using h
  have h := MeasureTheory.Measure.addHaar_image_linearMap μ f.toLinearMap (Metric.ball 0 1)
  rw [himage] at h
  have h0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hT : μ (Metric.ball 0 1) ≠ ⊤ := (MeasureTheory.measure_ball_lt_top (μ := μ)).ne
  have h1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
  exact (mul_eq_right₀ (ENNReal.toReal_pos h0 hT).ne').1 h1.symm

end LinearIsometry

/-! ### Axiom guards -/

/-- info:
'LinearIsometry.abs_det_toLinearMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LinearIsometry.abs_det_toLinearMap
