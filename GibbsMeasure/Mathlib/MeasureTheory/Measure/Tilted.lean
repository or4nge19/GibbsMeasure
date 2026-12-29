/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Pushing an exponentially tilted measure forward

If the tilt factors through a measurable map `φ`, tilting commutes with the pushforward along `φ`:
`(μ.tilted (g ∘ φ)).map φ = (μ.map φ).tilted g` (`MeasureTheory.map_tilted_comp`). The underlying
statement is the same one for densities, `(μ.withDensity (f ∘ φ)).map φ = (μ.map φ).withDensity f`
(`MeasureTheory.Measure.map_withDensity_comp`); the normalising integral of the tilt is the same on
both sides by the change-of-variables formula.

**The additive constant of an exponential density** (research note rs20 (R8.26)): a constant added
to the exponent is a scalar factor, `μ.withDensity (e^{f + c}) = e^c • μ.withDensity (e^f)`
(`withDensity_ofReal_exp_add`), so the constant is read off one measurable test set `B` with
`0 < ∫⁻_B e^f dμ < ∞` (`eq_of_withDensity_ofReal_exp_add_apply_eq`); for a finite measure `μ ≠ 0`
and a measurable `f` such a set exists (`exists_measurableSet_setLIntegral_ofReal_exp_ne`).
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}

/-- Pushing forward a measure with a density that factors through the map: the density is
transported along. -/
theorem Measure.map_withDensity_comp {φ : α → β} (hφ : Measurable φ) {f : β → ℝ≥0∞}
    (hf : Measurable f) : (μ.withDensity (f ∘ φ)).map φ = (μ.map φ).withDensity f := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hφ]
  rfl

/-- Tilting commutes with pushing forward along a map through which the tilt factors. -/
theorem map_tilted_comp {φ : α → β} (hφ : Measurable φ) {g : β → ℝ} (hg : Measurable g) :
    (μ.tilted (g ∘ φ)).map φ = (μ.map φ).tilted g := by
  have hint : ∫ x, Real.exp (g x) ∂(μ.map φ) = ∫ x, Real.exp (g (φ x)) ∂μ :=
    integral_map hφ.aemeasurable (Real.measurable_exp.comp hg).aestronglyMeasurable
  simp only [Measure.tilted, hint, Function.comp_apply]
  exact Measure.map_withDensity_comp hφ
    (f := fun x ↦ ENNReal.ofReal (Real.exp (g x) / ∫ x, Real.exp (g (φ x)) ∂μ))
    ((Real.measurable_exp.comp hg).div_const _).ennreal_ofReal

/-- **A constant in the exponent is a scalar factor**: `μ.withDensity (e^{f + c}) =
e^c • μ.withDensity (e^f)`. -/
theorem withDensity_ofReal_exp_add (f : α → ℝ) (c : ℝ) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x + c))) =
      ENNReal.ofReal (Real.exp c) • μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))) := by
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- **The constant of an exponential density is read off one test set** (rs20 (R8.26)–(R8.27)):
if `μ.withDensity (e^{f + c})` gives a measurable set `B` with `0 < ∫⁻_B e^f dμ < ∞` the mass
`e^{c'} ∫⁻_B e^f dμ`, then `c = c'`. -/
theorem eq_of_withDensity_ofReal_exp_add_apply_eq {f : α → ℝ} {c c' : ℝ} {B : Set α}
    (hB : MeasurableSet B) (h0 : ∫⁻ x in B, ENNReal.ofReal (Real.exp (f x)) ∂μ ≠ 0)
    (htop : ∫⁻ x in B, ENNReal.ofReal (Real.exp (f x)) ∂μ ≠ ∞)
    (h : μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x + c))) B =
      ENNReal.ofReal (Real.exp c') * ∫⁻ x in B, ENNReal.ofReal (Real.exp (f x)) ∂μ) :
    c = c' := by
  rw [withDensity_ofReal_exp_add, smul_apply, smul_eq_mul, withDensity_apply _ hB] at h
  exact Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
    (Real.exp_pos _).le).1 ((ENNReal.mul_left_inj h0 htop).1 h))

/-- **A test set exists** (rs20, after (R8.26)): for a finite measure `μ ≠ 0` and a measurable
`f`, some sublevel set `{|f| ≤ r}` has positive measure, and on it `∫⁻ e^f dμ` lies between
`e^{-r} μ(B) > 0` and `e^r μ(B) < ∞`. -/
theorem exists_measurableSet_setLIntegral_ofReal_exp_ne [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {f : α → ℝ} (hf : Measurable f) :
    ∃ B, MeasurableSet B ∧ ∫⁻ x in B, ENNReal.ofReal (Real.exp (f x)) ∂μ ≠ 0 ∧
      ∫⁻ x in B, ENNReal.ofReal (Real.exp (f x)) ∂μ ≠ ∞ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, μ {x | |f x| ≤ r} ≠ 0 := by
    by_contra! h
    refine hμ (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ ↦ ?_)
      (measure_iUnion_null h)))
    obtain ⟨r, hr⟩ := exists_nat_ge |f x|
    exact Set.mem_iUnion.2 ⟨r, hr⟩
  have hB : MeasurableSet {x | |f x| ≤ r} :=
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  refine ⟨_, hB, fun h0 ↦ ?_, ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := Real.exp r)) (measure_ne_top μ {x | |f x| ≤ r})) ?_⟩
  · refine mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos (-r))).ne' hr (le_zero_iff.1 ?_)
    rw [← h0, ← setLIntegral_const]
    exact setLIntegral_mono' hB fun x hx ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (neg_le_of_abs_le hx))
  · rw [← setLIntegral_const]
    exact setLIntegral_mono' hB fun x hx ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (le_of_abs_le hx))

end MeasureTheory
