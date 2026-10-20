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

Likewise a right-invariant finite measure is a multiple of a Haar measure, hence absolutely
continuous with respect to it (`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`,
`MeasureTheory.Measure.absolutelyContinuous_of_isMulRightInvariant`): its image under inversion
is left-invariant.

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

/-- **A right-invariant finite measure on a compact group is a multiple of a Haar measure**: its
image under inversion is left-invariant, hence a multiple of the inversion-invariant Haar
measure. -/
@[to_additive /-- A right-invariant finite measure on a compact additive group is a multiple of
an additive Haar measure. -/]
theorem exists_eq_smul_of_isMulRightInvariant (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsMulRightInvariant μ'] [IsFiniteMeasure μ'] : ∃ c : NNReal, μ' = c • μ := by
  have hinv : Measurable (Inv.inv : G → G) := measurable_inv
  have hleft : IsMulLeftInvariant (μ'.map Inv.inv) := ⟨fun g ↦ by
    rw [map_map (measurable_const_mul g) hinv,
      show (g * ·) ∘ (Inv.inv : G → G) = Inv.inv ∘ (· * g⁻¹) from funext fun x ↦ by simp,
      ← map_map hinv (measurable_mul_const g⁻¹), map_mul_right_eq_self]⟩
  set c := haarScalarFactor (μ'.map Inv.inv) μ
  have h : μ'.map Inv.inv = c • μ := isMulInvariant_eq_smul_of_compactSpace (μ'.map Inv.inv) μ
  refine ⟨c, ?_⟩
  calc μ' = (μ'.map Inv.inv).map Inv.inv := by
        rw [map_map hinv hinv, show (Inv.inv : G → G) ∘ Inv.inv = id from funext inv_inv, map_id]
    _ = c • μ := by
        rw [h, Measure.map_smul, map_inv_eq_self]
        exact hinv.aemeasurable

/-- A right-invariant finite measure on a compact group is absolutely continuous with respect to a
Haar measure. -/
@[to_additive /-- A right-invariant finite measure on a compact additive group is absolutely
continuous with respect to an additive Haar measure. -/]
theorem absolutelyContinuous_of_isMulRightInvariant (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsMulRightInvariant μ'] [IsFiniteMeasure μ'] : μ' ≪ μ := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isMulRightInvariant μ' μ
  rw [hc]
  exact AbsolutelyContinuous.smul_left (AbsolutelyContinuous.refl _) _

end MeasureTheory.Measure
