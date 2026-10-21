/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Chebyshev's association inequality for a set

If a function `g : α → ℝ≥0∞` takes larger values on a measurable set `s` than off it, then under a
probability measure the indicator of `s` and `g` are positively correlated:
`μ s * ∫⁻ g ∂μ ≤ ∫⁻ x in s, g x ∂μ` (`MeasureTheory.measure_mul_lintegral_le_setLIntegral`).
No measurability or integrability of `g` is assumed.

This is the one-set case of Chebyshev's (or Harris') association inequality
`(∫ f)(∫ g) ≤ ∫ f g` for monovarying `f` and `g`. Mathlib has the finite-sum version
(`MonovaryOn.sum_mul_sum_le_card_mul_sum`, `Mathlib.Algebra.Order.Chebyshev`), and no integral
version at the pin (searched `Monovary` in `Mathlib/MeasureTheory`, `Mathlib/Probability`; open
Mathlib PRs "Chebyshev integral inequality", "Harris inequality", "FKG").
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Chebyshev's association inequality for a set.** If `g y ≤ g x` whenever `x ∈ s` and
`y ∉ s`, then `μ s * ∫⁻ g ∂μ ≤ ∫⁻ x in s, g x ∂μ` for a probability measure `μ`. -/
theorem measure_mul_lintegral_le_setLIntegral [IsProbabilityMeasure μ] {s : Set α}
    (hs : MeasurableSet s) {g : α → ℝ≥0∞} (hg : ∀ x ∈ s, ∀ y ∉ s, g y ≤ g x) :
    μ s * ∫⁻ x, g x ∂μ ≤ ∫⁻ x in s, g x ∂μ := by
  have hkey : μ s * ∫⁻ x in sᶜ, g x ∂μ ≤ μ sᶜ * ∫⁻ x in s, g x ∂μ := by
    calc μ s * ∫⁻ x in sᶜ, g x ∂μ = ∫⁻ _ in s, (∫⁻ y in sᶜ, g y ∂μ) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in s, μ sᶜ * g x ∂μ := setLIntegral_mono' hs fun x hx ↦ by
          calc ∫⁻ y in sᶜ, g y ∂μ ≤ ∫⁻ _ in sᶜ, g x ∂μ :=
                setLIntegral_mono' hs.compl fun y hy ↦ hg x hx y hy
            _ = μ sᶜ * g x := by rw [setLIntegral_const, mul_comm]
      _ = μ sᶜ * ∫⁻ x in s, g x ∂μ := lintegral_const_mul' _ _ (measure_ne_top _ _)
  calc μ s * ∫⁻ x, g x ∂μ = μ s * ∫⁻ x in s, g x ∂μ + μ s * ∫⁻ x in sᶜ, g x ∂μ := by
        rw [← lintegral_add_compl g hs, mul_add]
    _ ≤ μ s * ∫⁻ x in s, g x ∂μ + μ sᶜ * ∫⁻ x in s, g x ∂μ := by gcongr
    _ = (μ s + μ sᶜ) * ∫⁻ x in s, g x ∂μ := (add_mul _ _ _).symm
    _ = ∫⁻ x in s, g x ∂μ := by rw [measure_add_measure_compl hs, measure_univ, one_mul]

end MeasureTheory
