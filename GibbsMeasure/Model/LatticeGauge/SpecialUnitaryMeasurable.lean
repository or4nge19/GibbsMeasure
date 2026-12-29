/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep

/-!
# Borel measurability of the iterated block averages

The special unitary block average (CMP 109 (0.4)) is Borel measurable on every field
(`measurable_torusSpecialUnitaryBlockAverageMap`, from the measurability of the argument on
`U(n)`), and so are its iterates along the tower (`measurable_levelAverage`), as are the iterates
of any measurable one-step maps (`LargeField.measurable_levelAverage_of_measurable`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The iterated averages by measurable one-step maps are measurable** (for any decidable
equality on the directions, the instance of the consumer). -/
theorem LargeField.measurable_levelAverage_of_measurable
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j, Measurable (A j)) (m : ℕ) :
    ∀ k, Measurable fun (U : LevelField ι n L N (m + k)) c ↦ levelAverage L N m k U c A
  | 0 => measurable_id
  | k + 1 => (measurable_levelAverage_of_measurable hA m k).comp (hA (m + k))

/-- **The iterated block averages are measurable** (the double-contour average (0.4):
`LargeField.measurable_levelAverage_of_measurable`). -/
theorem measurable_levelAverage (m k : ℕ) :
    Measurable (levelAverage (ι := ι) (n := n) L N m k) :=
  LargeField.measurable_levelAverage_of_measurable
    (fun _ ↦ measurable_torusSpecialUnitaryBlockAverageMap) m k

end LatticeGauge
