/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Resampling one coordinate of a product of probability measures

Under a finite product `Measure.pi μ` of probability measures, replacing the coordinate `i` of a
point by an independent sample of `μ i` does not change the law:

  `∫⁻ x, ∫⁻ y, f (update x i y) ∂μ i ∂Measure.pi μ = ∫⁻ x, f x ∂Measure.pi μ`

(`MeasureTheory.lintegral_lintegral_update`). In marginal notation the inner integral is
`∫⋯∫⁻_{i}, f ∂μ`, which no longer depends on the coordinate `i`; integrating it once more over
`μ i` changes nothing because `μ i` has mass one, and both sides are the marginal over all
coordinates (`lmarginal_insert'`).
-/

public section

open Function Finset

namespace MeasureTheory

variable {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]

/-- **Resampling a coordinate preserves a product of probability measures**: replacing the
coordinate `i` by an independent sample of `μ i` leaves the integral of every measurable
`f ≥ 0` against `Measure.pi μ` unchanged. -/
theorem lintegral_lintegral_update (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : δ) {f : (∀ i, X i) → ENNReal} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f (update x i y) ∂μ i ∂Measure.pi μ = ∫⁻ x, f x ∂Measure.pi μ := by
  have x₀ : ∀ j, X j := fun j ↦ (nonempty_of_isProbabilityMeasure (μ j)).some
  have hsing : (fun x ↦ ∫⁻ y, f (update x i y) ∂μ i) = ∫⋯∫⁻_{i}, f ∂μ :=
    (lmarginal_singleton f i).symm
  have hu (x : ∀ j, X j) (y : X i) :
      (∫⋯∫⁻_{i}, f ∂μ) (update x i y) = (∫⋯∫⁻_{i}, f ∂μ) x :=
    lmarginal_update_of_mem μ (mem_singleton_self i) f x y
  have hi := notMem_erase i (univ : Finset δ)
  rw [hsing, lintegral_eq_lmarginal_univ x₀, lintegral_eq_lmarginal_univ x₀,
    ← insert_erase (mem_univ i), lmarginal_insert' _ (hf.lmarginal μ) hi,
    lmarginal_insert' _ hf hi]
  simp_rw [hu, lintegral_const, measure_univ, mul_one, hsing]

end MeasureTheory
