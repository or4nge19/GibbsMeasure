/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep

/-!
# Gauge invariance of the regularity class on a tower level

The map from special unitary to unitary fields intertwines the gauge actions.
This transports gauge invariance for every observable whose norm is gauge invariant.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The regularity class is gauge invariant, for the fields of a level**, for a link observable
of gauge invariant norm (`gaugeTransform_mem_domainRegularSet_iff`). -/
theorem toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff {L N K : ℕ}
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    (hS : ∀ (v : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ))
      (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖S (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V) l‖ = ‖S V l‖)
    {ε εl : ℕ → ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k : ℕ}
    {Y : Set (ι → ZMod (towerSize L N K))}
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K) :
    toUnitaryLevelField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) ∈
        domainRegularSet (Pi.single · 1) S L ε εl Ω k Y ↔
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L ε εl Ω k Y := by
  rw [toUnitaryLevelField_gaugeTransform]
  exact gaugeTransform_mem_domainRegularSet_iff (Pi.single · 1) hS _ _

end LatticeGauge.LargeField
