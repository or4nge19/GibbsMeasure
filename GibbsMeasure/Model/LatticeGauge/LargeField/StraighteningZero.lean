/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningDomain

/-!
# The native straightened iterate at zero

The zero form is fixed at every background, without a domain hypothesis.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-- The straightened tower sends the zero form to zero at every background. -/
theorem straightenedIterate_zero (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ),
    straightenedIterate L N m k U 0 = 0
  | 0, _ => rfl
  | k + 1, U =>
    (congrArg (straightenedIterate L N m k
      (complexBlockAverage L (towerSize L N (m + k)) U))
        (funext fun b ↦ straighteningStep_zero L U b)).trans
      (straightenedIterate_zero m k _)

end LatticeGauge.LargeField
