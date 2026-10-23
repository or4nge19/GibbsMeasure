/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Marginal

/-!
# Graphs of one coordinate are null for products of atomless probabilities

Let `μ` be a finite family of probability measures and suppose `μ i` has no atoms. A measurable
set of points `x` whose coordinate `x i` is a function `f x` of the other coordinates (`f` does
not read the coordinate `i`) is null for `Measure.pi μ`
(`MeasureTheory.Measure.pi_eq_zero_of_subset_graph`): resampling the coordinate `i`
(`lintegral_lintegral_update`) puts it in the single point `f x`, which has `μ i`-measure zero.

This is the nullity of a gauge slice under product Haar measure on an infinite compact group
(RS4 (2.1)): a live gauge-fixing delta is carried by such a set, so a measure containing it is
singular with respect to product Haar measure.
-/

@[expose] public section

open Function

namespace MeasureTheory.Measure

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]

/-- **A graph over the other coordinates is null** for a product of probability measures whose
factor `i` has no atoms: if `N` is measurable and every `x ∈ N` has `x i = f x` with `f` not
reading the coordinate `i`, then `Measure.pi μ N = 0`. -/
theorem pi_eq_zero_of_subset_graph (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : δ) [NullSingletonClass (μ i)] {f : (∀ j, X j) → X i}
    (hf : ∀ x y, f (update x i y) = f x)
    {N : Set (∀ j, X j)} (hN : MeasurableSet N) (hsub : ∀ x ∈ N, x i = f x) :
    Measure.pi μ N = 0 := by
  rw [← lintegral_indicator_one hN, ← lintegral_lintegral_update μ i
    (measurable_one.indicator hN)]
  have hinner (x : ∀ j, X j) : ∫⁻ y, N.indicator 1 (update x i y) ∂μ i = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hpt : ∀ᵐ y ∂μ i, y ≠ f x := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact measure_singleton (f x)
    filter_upwards [hpt] with y hy
    refine Set.indicator_of_notMem (fun hmem ↦ hy ?_) _
    have h := hsub _ hmem
    rwa [update_self, hf] at h
  simp [hinner]

end MeasureTheory.Measure
