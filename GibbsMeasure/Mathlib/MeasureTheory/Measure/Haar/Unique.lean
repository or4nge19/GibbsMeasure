/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A Haar measure on a compact group is bi-invariant

A compact group is unimodular: a (left) Haar measure is also right-invariant and invariant under
inversion. Mathlib has the proportionality of left-invariant measures on a compact group
(`MeasureTheory.Measure.isMulInvariant_eq_smul_of_compactSpace`) and inversion invariance only
for commutative groups (`IsHaarMeasure.isInvInvariant_of_regular`); here the scalar is read off at
`univ`, where both measures are finite and nonzero.

The prior of a lattice gauge theory is a Haar probability on a compact group; these instances
give it the invariance under `U ↦ g * U * h⁻¹` that gauge transformations of link variables use.

Ported from `lgt` `LGT/GaugeField/HaarProbability.lean` (same author).
-/

public section

open Set

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- On a compact group, a left-invariant measure, finite on compacts, with the total mass of a
Haar measure `μ` is `μ`: the scalar in `isMulInvariant_eq_smul_of_compactSpace` is `1` because
`μ univ` is finite and nonzero. -/
@[to_additive /-- On a compact additive group, a left-invariant measure, finite on compacts, with
the total mass of an additive Haar measure `μ` is `μ`. -/]
theorem isMulInvariant_eq_of_measure_univ_eq (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsMulLeftInvariant μ'] [IsFiniteMeasureOnCompacts μ'] (h : μ' univ = μ univ) :
    μ' = μ := by
  have hμ' := isMulInvariant_eq_smul_of_compactSpace μ' μ
  rw [hμ', smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  have hc : haarScalarFactor μ' μ = 1 := by
    rw [← ENNReal.coe_eq_one, ← ENNReal.mul_left_inj (NeZero.ne (μ univ)) (measure_ne_top μ _),
      one_mul, h]
  rw [hμ', hc, one_smul]

/-- **Compact groups are unimodular**: a Haar measure on a compact group is right-invariant. -/
@[to_additive /-- An additive Haar measure on a compact additive group is right-invariant. -/]
instance (priority := 100) IsHaarMeasure.isMulRightInvariant_of_compactSpace (μ : Measure G)
    [IsHaarMeasure μ] : IsMulRightInvariant μ :=
  ⟨fun g => isMulInvariant_eq_of_measure_univ_eq _ μ <| by
    rw [map_apply (measurable_mul_const g) .univ, preimage_univ]⟩

/-- A Haar measure on a compact group is invariant under inversion. -/
@[to_additive /-- An additive Haar measure on a compact additive group is invariant under
negation. -/]
instance (priority := 100) IsHaarMeasure.isInvInvariant_of_compactSpace (μ : Measure G)
    [IsHaarMeasure μ] : IsInvInvariant μ :=
  ⟨isMulInvariant_eq_of_measure_univ_eq _ μ <| by rw [Measure.inv_apply, inv_univ]⟩

end MeasureTheory.Measure
