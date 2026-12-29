/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import GibbsMeasure.Mathlib.MeasureTheory.MeasurableSpace.Sigma

/-!
# The disjoint-union measure

`Measure.sigma μ` on `Σ a, β a` restricts to `μ a` on each fibre: on a measurable set `s`,
`sigma μ s = ∑' a, μ a sₐ`, over an index type of any cardinality.

Ported from QuantumlibCore, `QuantumlibCore/ToMathlib/MeasureTheory/Measure/Sigma.lean` (branch
`minlos-pin`, commit `939d3ddd`); only the closure needed here is copied.
-/

@[expose] public section

open Set ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} {β : ι → Type*} [∀ a, MeasurableSpace (β a)] (μ : ∀ a, Measure (β a))

/-- The measure on `Σ a, β a` whose restriction to the fibre over `a` is `μ a`. -/
noncomputable def sigma : Measure (Σ a, β a) :=
  sum fun a => (μ a).map (Sigma.mk a)

theorem sigma_apply_of_measurableSet {s : Set (Σ a, β a)} (hs : MeasurableSet s) :
    sigma μ s = ∑' a, μ a (Sigma.mk a ⁻¹' s) := by
  simp only [sigma, MeasureTheory.Measure.sum_apply _ hs, map_apply (measurable_sigmaMk _) hs]

end MeasureTheory.Measure
