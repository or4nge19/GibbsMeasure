/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The layer cake formula for `ENNReal`-valued functions

`∫⁻ f dμ = ∫⁻ t in Ioi 0, μ {x | ofReal t ≤ f x}` for every a.e.-measurable `f : α → ℝ≥0∞`
(`MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le`), including the value `∞`.

## Provenance

Staged verbatim from Mathlib PR #44813 (Weiyi Wang, Apache 2.0; head `67181c0`, open), where the
theorem is added to `Mathlib/MeasureTheory/Integral/Layercake.lean` in the section `Layercake`;
the same theorem is part of Mathlib PR #44928. Delete this file at a pin that contains it.
-/

@[expose] public section

open scoped ENNReal MeasureTheory Topology

open Set MeasureTheory Filter Measure

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula
for an `ENNReal`-valued function. -/
theorem lintegral_eq_lintegral_measure_ofReal_le (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi 0, μ {x | .ofReal t ≤ f x} := by
  by_cases h : f =ᵐ[μ] fun x ↦ .ofReal (f x).toReal
  · rw [lintegral_congr_ae h, lintegral_eq_lintegral_meas_le μ (.of_forall (by simp)) (by fun_prop)]
    congr with t
    apply measure_eq_measure_of_null_sdiff
    · refine ofPred_subset_ofPred.mpr fun x hx ↦ ?_
      grw [hx, ENNReal.ofReal_toReal_le]
    · refine measure_mono_null (fun x ↦ ?_) (aeEq_iff.mp h)
      simp only [Set.mem_sdiff, mem_ofPred_eq, not_le, ne_eq, and_imp]
      rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by simp)]
      grind
  · have h' : μ {x | f x = ∞} ≠ 0 := by grind [ENNReal.ofReal_toReal_eq_iff, aeEq_iff]
    rw [lintegral_eq_top_of_measure_eq_top_ne_zero hf h', Eq.comm, ← top_le_iff]
    trans ∫⁻ (t : ℝ) in Ioi 0, μ {x | f x = ∞}
    · simp [h']
    · gcongr
      simp +contextual

end MeasureTheory
