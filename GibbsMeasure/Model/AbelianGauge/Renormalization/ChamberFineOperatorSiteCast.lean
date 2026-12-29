/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepIntegration
public import GibbsMeasure.Model.ChamberDirac.BlockPenaltyCoeff

/-!
# The chamber fine operator under a relabelling of the side of the torus

The massive chamber fine operator `c (∑ᵢ Δᵢ + μ)` at a real link field and the boundary
character lives on the chamber sites of the torus `(ℤ/T)³`. Relabelling the side along `T = T'`
(`linkTransport`) changes the index type of the matrix and not its determinant. This file owns:

* `AbelianGauge.det_smul_sum_bondDifferenceC_add_siteCast`: the determinant of the fine operator
  at the relabelled field on `(ℤ/T)³` is that of the fine operator at the field on `(ℤ/T')³`.

The coarse operator under the same relabelling is `AbelianGauge.coarseOperatorC_siteCast`. The
penalty of two levels, `AffineSignedPerm.blockPenaltyCoeff_two`, is owned by
`GibbsMeasure.Model.ChamberDirac.BlockPenaltyCoeff`, which this file imports.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ)

/-- **Relabelling the side of the fine torus leaves the determinant of the chamber fine
operator**: for `T = T'`, a scalar `c`, a complex mass `μ`, a real link field `F` on `(ℤ/T')³`
and the boundary character, the determinant of `c (∑ᵢ Δᵢ + μ)` at the relabelled field on
`(ℤ/T)³` is its determinant at `F` on `(ℤ/T')³`. -/
theorem det_smul_sum_bondDifferenceC_add_siteCast {T T' : ℕ} [NeZero T] [NeZero T']
    (h : T = T') (c μ : ℂ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (F : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℝ) :
    (c • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ
        (linkPhaseC q ((fun l ↦ (linkTransport h.symm F l : ℂ)) + chamberSeamField T αχ)) i +
          μ • 1)).det =
      (c • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T') γ w ρ
        (linkPhaseC q ((fun l ↦ (F l : ℂ)) + chamberSeamField T' αχ)) i + μ • 1)).det := by
  subst h
  rfl

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.det_smul_sum_bondDifferenceC_add_siteCast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_smul_sum_bondDifferenceC_add_siteCast
