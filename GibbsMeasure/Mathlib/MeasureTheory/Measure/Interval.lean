/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.MeasureTheory.Measure.Interval

/-!
# Measures of sets exhausted by lower sections, and the ordered Brunn–Minkowski step

* `MeasureTheory.measure_eq_iSup_inter_Iic`, `MeasureTheory.measure_eq_iSup_inter_Ici`: a set
  `S` directed upwards (downwards) has measure `⨆ x ∈ S, μ (S ∩ Iic x)` (`⨆ x ∈ S, μ (S ∩ Ici x)`).
* `PartialOrder.measure_add_measure_le_measure_add_add_iSup`: in an ordered additive magma with
  translation-subinvariant measure, `μ A + μ B ≤ μ (A + B) + ⨆ x ∈ A + B, μ {x}` for nonempty `A`,
  `B` (the multiplicative version is `PartialOrder.measure_add_measure_le_measure_mul_add_iSup`).
  No measurability is assumed.

## Provenance

Staged verbatim from Mathlib PR #44802 (Weiyi Wang, Apache 2.0; head `4a2214d`, open; also part of
Mathlib PR #44928), where these theorems are added to `Mathlib/MeasureTheory/Measure/Interval.lean`
in the sections `Preorder` and `PartialOrder`. Delete this file at a pin that contains them.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

section Preorder

variable [Preorder α]

theorem measure_eq_iSup_inter_Iic (μ : Measure α) (S : Set α) [IsDirectedOrder S]
    [(atTop : Filter S).IsCountablyGenerated] :
    μ S = ⨆ x ∈ S, μ (S ∩ Iic x) := by
  refine le_antisymm ?_ <| iSup₂_le fun _ _ ↦ measure_mono inter_subset_left
  rcases isEmpty_or_nonempty S with h | h
  · simp [isEmpty_coe_sort.mp h]
  have : Tendsto (fun x : S ↦ μ (S ∩ Iic x)) atTop (𝓝 (μ (⋃ x : S, S ∩ Iic x))) :=
    tendsto_measure_iUnion_atTop fun _ _ h ↦ inter_subset_inter_right _ <| Iic_subset_Iic.mpr h
  rw [le_antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx, le_rfl⟩] at this
  exact le_of_tendsto' this (le_biSup (μ <| S ∩ Iic ·) ·.property)

-- TODO: generate this using `@[to_dual]` once Monotone <-> Antitone is tagged with `@[to_dual]`
@[to_dual existing measure_eq_iSup_inter_Iic]
theorem measure_eq_iSup_inter_Ici (μ : Measure α) (S : Set α) [IsCodirectedOrder S]
    [(atBot : Filter S).IsCountablyGenerated] :
    μ S = ⨆ x ∈ S, μ (S ∩ Ici x) := by
  refine le_antisymm ?_ <| iSup₂_le fun _ _ ↦ measure_mono inter_subset_left
  rcases isEmpty_or_nonempty S with h | h
  · simp [isEmpty_coe_sort.mp h]
  have : Tendsto (fun x : S ↦ μ (S ∩ Ici x)) atBot (𝓝 (μ (⋃ x : S, S ∩ Ici x))) :=
    tendsto_measure_iUnion_atBot fun _ _ h ↦ inter_subset_inter_right _ <| Ici_subset_Ici.mpr h
  rw [le_antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx, le_rfl⟩] at this
  exact le_of_tendsto' this (le_biSup (μ <| S ∩ Ici ·) ·.property)

end Preorder

section PartialOrder

variable [PartialOrder α]

open scoped Pointwise in
/-- `μ A + μ B ≤ μ (A * B) + μ singleton` for ordered magma. -/
@[to_additive /-- `μ A + μ B ≤ μ (A + B) + μ singleton` for ordered add magma.
This is used to prove `Real.volume_add_volume_le` -/]
theorem _root_.PartialOrder.measure_add_measure_le_measure_mul_add_iSup [Mul α] [MulLeftMono α]
    [MulRightMono α] (hIic : ∀ x : α, MeasurableSet (Iic x))
    (hl : ∀ a s, μ s ≤ μ ((a * ·) '' s)) (hr : ∀ b s, μ s ≤ μ ((· * b) '' s))
    {A B : Set α} [IsDirectedOrder A] [(atTop : Filter A).IsCountablyGenerated]
    [IsCodirectedOrder B] [(atBot : Filter B).IsCountablyGenerated] (hA : A.Nonempty)
    (hB : B.Nonempty) :
    μ A + μ B ≤ μ (A * B) + ⨆ x ∈ A * B, μ {x} := by
  rw [measure_eq_iSup_inter_Iic μ A, measure_eq_iSup_inter_Ici μ B]
  refine ENNReal.biSup_add_biSup_le hA hB fun a ha b hb ↦ ?_
  calc
    _ ≤ μ ((· * b) '' (A ∩ Iic a)) + μ ((a * ·) '' (B ∩ Ici b)) := by
      gcongr 1
      · apply hr b
      · apply hl a
    _ ≤ μ (A * B ∩ Iic (a * b)) + μ ((A * B) \ Iio (a * b)) := by
      gcongr
      · rintro _ ⟨x, ⟨hx, hxa⟩, rfl⟩
        exact ⟨mul_mem_mul hx hb, mul_le_mul_left hxa b⟩
      · rintro _ ⟨y, ⟨hy, hyb⟩, rfl⟩
        refine ⟨mul_mem_mul ha hy, (mul_le_mul_right hyb a).not_gt⟩
    _ ≤ μ (A * B ∩ Iic (a * b)) + μ ((A * B) \ Iic (a * b)) + μ {a * b} := by
      grw [add_assoc, ← measure_union_le _ {a * b}, ← Set.sdiff_sdiff_eq_sdiff_union ?_,
        Set.Iic_sdiff_right]
      simpa using Set.mul_mem_mul ha hb
    _ ≤ _ := by
      grw [measure_inter_add_sdiff _ (hIic _), le_biSup (μ {·}) (Set.mul_mem_mul ha hb)]

end PartialOrder

end MeasureTheory
