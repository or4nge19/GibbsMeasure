/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The infimum over the fibres of a map is measurable

On a compact perfectly normal (e.g. metrizable) space every open set is σ-compact
(`IsOpen.isSigmaCompact`), and
σ-compact sets of a Hausdorff space are measurable for any measurable structure containing the
open sets (`IsSigmaCompact.measurableSet`). Hence, for a map `M` continuous on an open set `R`
and a continuous function `S`, the infimum of `S` over the fibres `R ∩ M⁻¹{y}` is a measurable
function of `y` (`measurable_iInf_inter_preimage_singleton`): its sublevel sets
`{y | m y < c} = M (R ∩ {S < c})` are continuous images of σ-compact sets.

This is the minimum value of a constrained variational problem (minimise `S` on the fibre of `M`)
as a function of the constraint; together with the uniqueness of the minimiser and the Borel
graph theorem (`MeasurableSet.exists_measurable_eq_of_injOn_fst`) it makes the minimiser a Borel
function of the constraint without a measurable selection theorem.
-/

@[expose] public section

open Set

variable {X Y : Type*} [TopologicalSpace X]

/-- **A σ-compact set of a Hausdorff space is measurable.** -/
theorem IsSigmaCompact.measurableSet [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {s : Set Y} (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n ↦ (hK n).measurableSet

/-- **The infimum over the fibres is measurable**: for `M` continuous on an open set `R` of a
compact perfectly normal space and `S` continuous, `y ↦ inf {S x | x ∈ R, M x = y}` (in `EReal`)
is measurable. -/
theorem measurable_iInf_inter_preimage_singleton [CompactSpace X] [PerfectlyNormalSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {R : Set X}
    (hR : IsOpen R) {M : X → Y} (hM : ContinuousOn M R) {S : X → ℝ} (hS : Continuous S) :
    Measurable fun y ↦ ⨅ x ∈ R ∩ M ⁻¹' {y}, (S x : EReal) := by
  refine measurable_of_Iio fun c ↦ ?_
  have h : (fun y ↦ ⨅ x ∈ R ∩ M ⁻¹' {y}, (S x : EReal)) ⁻¹' Iio c =
      M '' (R ∩ (fun x ↦ (S x : EReal)) ⁻¹' Iio c) := by
    ext y
    simp only [mem_preimage, mem_Iio, iInf_lt_iff, mem_inter_iff, mem_singleton_iff, mem_image,
      exists_prop]
    constructor
    · rintro ⟨x, ⟨hxR, hxy⟩, hx⟩
      exact ⟨x, ⟨hxR, hx⟩, hxy⟩
    · rintro ⟨x, ⟨hxR, hx⟩, hxy⟩
      exact ⟨x, ⟨hxR, hxy⟩, hx⟩
  rw [h]
  have hopen : IsOpen (R ∩ (fun x ↦ (S x : EReal)) ⁻¹' Iio c) :=
    hR.inter (isOpen_Iio.preimage (continuous_coe_real_ereal.comp hS))
  exact (hopen.isSigmaCompact.image_of_continuousOn (hM.mono inter_subset_left)).measurableSet
