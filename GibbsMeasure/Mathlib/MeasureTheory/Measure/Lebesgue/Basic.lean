/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Interval
public import GibbsMeasure.Mathlib.Topology.Order.Basic

/-!
# The one-dimensional Brunn–Minkowski inequality

`volume A + volume B ≤ volume (A + B)` for nonempty `A B : Set ℝ`, with no measurability
assumption (`Real.volume_add_volume_le`).

## Provenance

Staged verbatim from Mathlib PR #44802 (Weiyi Wang, Apache 2.0; head `4a2214d`, open; also part of
Mathlib PR #44928), where the theorem is added to
`Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean` in the namespace `Real`. Delete this file at
a pin that contains it.
-/

@[expose] public section

open MeasureTheory

namespace Real

open scoped Pointwise in
/-- One-dimensional **Brunn–Minkowski theorem**. -/
theorem volume_add_volume_le {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  grw [PartialOrder.measure_add_measure_le_measure_add_add_iSup (by simp) (by simp) (by simp) hA hB]
  simp

end Real
