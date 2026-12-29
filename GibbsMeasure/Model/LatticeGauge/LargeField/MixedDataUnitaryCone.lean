/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataUnitary

/-!
# Special unitary level fields on a backward cone

When both endpoints of a link project to one site, every finer link read by its
average projects to that site as well. This restricts the loop test for the agreement
of special unitary and unitary averages to a single block.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **The level fields of an `SU(n)` field are special unitary on a backward cone**.
For `V = toUnitaryLevelField W`, a block `y` of level `i` and a link `c` of level
`j ∈ (i, K]` over `y`, if the loops of the levels `[i, K)` over `y` are within `2 / n` of `1`,
then `Ū^{K-j}(V)_c` is special unitary. -/
theorem levelFieldN_mem_range_toUnitary_of_cone (W : LevelField ι n L N K)
    {V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hV : toUnitaryLevelField W = V) {i j : ℕ} (hij : i + 1 ≤ j) (hjK : j ≤ K)
    (y : ι → ZMod (towerSize L N i)) (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hs : towerIndex L N j i c.site = y)
    (ht : towerIndex L N j i (c.target (Pi.single · 1)) = y)
    (hloop : ∀ j', i ≤ j' → j' < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N j')) ι,
      towerIndex L N j' i c'.site = y →
      towerIndex L N j' i (c'.site + Pi.single c'.dir 1) = y →
      ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K V (j' + 1))
          (torusBlockCenter L (towerSize L N j') c'.site)
          (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ <
            2 / Fintype.card n) :
    levelFieldN (Matrix n n ℂ) L N K V j c ∈
      (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := by
  subst hV
  refine MonoidHom.mem_range.2 ⟨_, toUnitary_finestAverage_eq_levelFieldN W hjK c
    fun j' hjj' hj'K c' h₁ h₂ t ht' ↦ hloop j' (by omega) hj'K c' ?_ ?_ t ht'⟩
  · rw [← LargeField.towerIndex_towerIndex (by omega : i ≤ j) hjj']
    rcases h₁ with h₁ | h₁ <;> rw [h₁]
    · exact hs
    · exact ht
  · rw [← LargeField.towerIndex_towerIndex (by omega : i ≤ j) hjj']
    rcases h₂ with h₂ | h₂ <;> rw [h₂]
    · exact hs
    · exact ht

end LatticeGauge.LargeField
