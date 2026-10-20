/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar measures on compact groups are right invariant and invariant under inversion

A compact group is unimodular: a (left) Haar measure `μ` is right invariant
(`IsHaarMeasure.isMulRightInvariant_of_compactSpace`) and invariant under inversion
(`IsHaarMeasure.isInvInvariant_of_compactSpace`). The images of `μ` under `x ↦ x * g` and under
`x ↦ x⁻¹` (once `μ` is right invariant) are left invariant and finite, hence multiples `c • μ` of
`μ` by the uniqueness of Haar measure on a compact group
(`isMulInvariant_eq_smul_of_compactSpace`), and they have the total mass of `μ`, finite and
nonzero, so `c = 1`. The Haar probability of `U(n)`, `SU(n)` is a prior invariant under the gauge
group and under the reversal of links.

Searched (pin `d13f23b7`): `Mathlib/MeasureTheory/Measure/Haar/{Basic,Unique,MulEquivHaarChar}`,
`Mathlib/MeasureTheory/Group/Measure.lean`; `rg "IsMulRightInvariant|IsInvInvariant"` with
`CompactSpace`: only the abelian `IsHaarMeasure.isInvInvariant_of_regular`.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- On a compact group, a finite left-invariant measure with the total mass of a Haar measure `μ`
is `μ`. -/
@[to_additive /-- On a compact additive group, a finite left-invariant measure with the total
mass of an additive Haar measure `μ` is `μ`. -/]
theorem eq_of_isMulLeftInvariant_of_measure_univ_eq (μ ν : Measure G) [IsHaarMeasure μ]
    [IsMulLeftInvariant ν] [IsFiniteMeasure ν] (h : ν univ = μ univ) : ν = μ := by
  have hν := isMulInvariant_eq_smul_of_compactSpace ν μ
  have h0 : μ univ ≠ 0 := (isOpen_univ.measure_pos μ univ_nonempty).ne'
  have htop : μ univ ≠ ∞ := measure_ne_top μ univ
  have hc : (haarScalarFactor ν μ : ℝ≥0∞) * μ univ = 1 * μ univ := by
    rw [one_mul]
    calc _ = (haarScalarFactor ν μ • μ) univ := by
          rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
      _ = μ univ := by rw [← hν, h]
  have hc1 : haarScalarFactor ν μ = 1 := by
    exact_mod_cast (ENNReal.mul_left_inj h0 htop).1 hc
  rw [hν, hc1, one_smul]

/-- **A Haar measure on a compact group is right invariant**: compact groups are unimodular. -/
@[to_additive /-- **An additive Haar measure on a compact additive group is invariant under right
translations**. -/]
instance (priority := 100) IsHaarMeasure.isMulRightInvariant_of_compactSpace (μ : Measure G)
    [IsHaarMeasure μ] : IsMulRightInvariant μ where
  map_mul_right_eq_self g := eq_of_isMulLeftInvariant_of_measure_univ_eq μ _ <| by
    rw [map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ]

/-- **A Haar measure on a compact group is invariant under inversion.** -/
@[to_additive /-- **An additive Haar measure on a compact additive group is invariant under
negation.** -/]
instance (priority := 100) IsHaarMeasure.isInvInvariant_of_compactSpace (μ : Measure G)
    [IsHaarMeasure μ] : IsInvInvariant μ where
  inv_eq_self := eq_of_isMulLeftInvariant_of_measure_univ_eq μ _ <| by
    rw [inv_apply, inv_univ]

end MeasureTheory.Measure
