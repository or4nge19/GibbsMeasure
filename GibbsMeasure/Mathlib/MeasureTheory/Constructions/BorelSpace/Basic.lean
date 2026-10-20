/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Preimages under functions continuous on a set

The part of a measurable set `s` on which a function continuous on `s` takes values in a
measurable set is measurable (`ContinuousOn.measurableSet_inter_preimage`): it is the image in
the ambient space of a measurable subset of the subtype `s`.

Staged for `Mathlib.MeasureTheory.Constructions.BorelSpace.Basic`.
-/

@[expose] public section

open Set

variable {α γ : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [TopologicalSpace γ] [MeasurableSpace γ] [BorelSpace γ]

/-- **The part of `s` where a function continuous on `s` lies in a measurable set is
measurable.** -/
theorem ContinuousOn.measurableSet_inter_preimage {f : α → γ} {s : Set α} (hf : ContinuousOn f s)
    (hs : MeasurableSet s) {t : Set γ} (ht : MeasurableSet t) : MeasurableSet (s ∩ f ⁻¹' t) := by
  have h : s ∩ f ⁻¹' t = Subtype.val '' (s.domRestrict f ⁻¹' t) := by
    rw [Set.domRestrict_eq, preimage_comp, Subtype.image_preimage_coe]
  rw [h]
  exact hs.subtype_image (hf.domRestrict.measurable ht)
