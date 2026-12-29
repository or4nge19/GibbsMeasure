/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProduct
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevel

/-!
# The levels of the class `Λ_k(U₀, α)` are the averages from the finest level

T. Bałaban, CMP 98 (1985), §C (79)–(80) and §F (166)–(167): the carrier has two forms of the
averages of a gauge transformation over the tower of tori: the levels `levelGaugeAverage` on
which `IsGaugeAverageClass` is stated (indexed by `Fin (k + 1)`, the backgrounds the averaged
fields `levelField` of a unitary field), and `finestGaugeTransformAverage` (indexed by the
naturals, at an arbitrary family of backgrounds), on which the bounds of CMP 99a (1.73)–(1.74)
are stated. They
agree on every level when the family of backgrounds is that of the averaged fields
(`levelGaugeAverage_eq_finestGaugeTransformAverage`); on the coarsest level this is
`finestGaugeTransformAverage_zero_eq_iterGaugeTransformAverage`.

The proof is a descending induction on the level: both forms are the gauge transformation on the
finest level (`levelGaugeAverage_last`, `finestGaugeTransformAverage_self`), and each level is the
one-step average of the next at the background of the next (`levelGaugeAverage_castSucc`,
`finestGaugeTransformAverage_succ`).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ} [NeZero L] [NeZero N]

/-- **The levels of the class are the averages from the finest level**: at a family of
backgrounds `V` that agrees on the levels `j ≤ k` with the averaged fields of the unitary field
`U` (`levelField`), the level `j` of the averages of `v` (`levelGaugeAverage`, CMP 98
(166)–(167)) is the average of `v` from the finest level to the level `j`
(`finestGaugeTransformAverage`, CMP 98 (79)–(80)). -/
theorem levelGaugeAverage_eq_finestGaugeTransformAverage {k : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
    (hV : ∀ j : Fin (k + 1), V j = Unitary.toUnits ∘ levelField A L N k U j)
    (v : (ι → ZMod (towerSize L N k)) → Aˣ) (j : Fin (k + 1)) :
    levelGaugeAverage A F L N k U v j = finestGaugeTransformAverage F L N k V j v := by
  induction j using Fin.reverseInduction with
  | last => exact (levelGaugeAverage_last k U v).trans (finestGaugeTransformAverage_self V v).symm
  | cast i ih =>
    have hi : (i : ℕ) + 1 ≤ k := i.isLt
    rw [levelGaugeAverage_castSucc, ih]
    exact ((finestGaugeTransformAverage_succ V hi v).trans
      (congrArg (fun W ↦ gaugeTransformAverage F L (towerSize L N i) W
        (finestGaugeTransformAverage F L N k V ((i : ℕ) + 1) v)) (hV i.succ))).symm

end LatticeGauge
