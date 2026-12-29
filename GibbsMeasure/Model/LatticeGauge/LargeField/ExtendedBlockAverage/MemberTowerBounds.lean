/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerAnalytic
public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearizationBounds
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoreRestriction

/-!
# Norm and locality of the extended tower derivative

The operator is the existing `towerAverageDerivOfTower`. Its norm bound comes
from the analytic chart bound. Its support lies in the native determining set:
two blocks of side `L ^ k` after `k` averaging steps.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- The derivative of the extended tower has a volume independent operator bound
on the same intermediate small-field class as the analytic chart. The intermediate
plaquette premise follows from the finest bound (52) on the base-side-two tower, by
`eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_inputs_le`. -/
theorem eventuallyChosenAt_exists_norm_towerAverageDerivOfTower_extended_le (n : ℕ)
    {s : ℝ} (hs0 : 0 < s) (hsπ : s ≤ Real.pi)
    (hs : ∀ g : Matrix.specialUnitaryGroup (Fin n) ℂ,
      ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ < s →
      Matrix.tracelessToSelfAdjoint (Fin n) (Matrix.tracelessPart (Fin n)
        (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g))) =
          Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)) :
    let φ := Matrix.specialUnitaryGroup.toUnitary (n := Fin n)
    let j := Matrix.tracelessToSelfAdjoint (Fin n)
    let p := Matrix.tracelessPart (Fin n)
    let e := Unitary.subgroupExpChart φ j p
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary
      Matrix.tracelessPart_tracelessToSelfAdjoint
      Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary hsπ hs
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L],
      ∃ C ≥ 1, ∀ (N K : ℕ) [NeZero N],
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ j < K, ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N (j + 1))) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) (𝒯 N K U (j + 1)) q :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ) →
          ∀ i ≤ K, ‖towerAverageDerivOfTower e 𝒯 U i‖ ≤ C ^ (K - i) := by
  intro φ j p e
  refine (eventuallyChosenAt_exists_analyticOnNhd_levelCoordOfTower_extended n
    hs0 hsπ hs).mono fun L 𝔭 εᵥ _ H ↦ ?_
  intro hL
  obtain ⟨ρ, hρ, C, hC, H⟩ := @H hL
  refine ⟨C, hC, fun N K _ ↦ ?_⟩
  intro 𝓐 𝒯 U hU i hi
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  exact norm_towerAverageDerivOfTower_le_of_bound e 𝒯 U i
    (div_pos hρ (pow_pos hC0 _)) (pow_nonneg hC0.le _)
    (fun Y hY ↦ ((H N K U hU i hi).2 Y hY).1)

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- The derivative of the tower of any block-average member is supported in the
native two-block determining set. A variation supported outside it gives zero. -/
theorem IsBlockAverage.towerAverageDerivOfTower_apply_eq_zero_of_determiningLinks
    {M₀ : ℕ}
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph (Matrix.specialUnitaryGroup n ℂ) E)
    (i k : ℕ) (U : LevelField ι n L N (i + k))
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (Y : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → E)
    (hY : ∀ l ∈ determiningLinks L N i k c, Y l = 0) :
    towerAverageDerivOfTower e (finestAverageTower L 𝓐) U i Y c = 0 := by
  apply towerAverageDerivOfTower_apply_eq_zero_of_local e (finestAverageTower L 𝓐) U i c
    (determiningLinks L N i k c) ?_ Y hY
  intro V W hVW
  apply finestAverage_congr_of_twoBlock (A := fun j ↦ 𝓐 (towerSize L N j))
    (fun j b V W h ↦ h𝓐.congr _ V W b fun l hl ↦
      h l (mem_doubleBlockLinks.1 hl).1 (mem_doubleBlockLinks.1 hl).2)
    (Nat.le_add_right i k)
  intro l hl₁ hl₂
  exact hVW ⟨hl₁, hl₂⟩

/-- The actual extended tower derivative has the two-block support at every field,
including fields outside the small-field class. -/
theorem eventuallyChosenAt_towerAverageDerivOfTower_extended_determiningLinks (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph (Matrix.specialUnitaryGroup (Fin n) ℂ) E) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], ∀ (N i k : ℕ) [NeZero N],
      ∀ (U : LevelField (Fin 4) (Fin n) L N (i + k))
        (c : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4))
        (Y : LatticeLink (Fin 4 → ZMod (towerSize L N (i + k))) (Fin 4) → E),
        (∀ l ∈ determiningLinks L N i k c, Y l = 0) →
        towerAverageDerivOfTower e
          (finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap
            𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L)) U i Y c = 0 := by
  refine (eventuallyChosenAt_isBlockAverage_extended n).mono fun L 𝔭 _ _ H ↦ ?_
  intro hL N i k hN U c Y hY
  exact (@H hL).towerAverageDerivOfTower_apply_eq_zero_of_determiningLinks e i k U c Y hY

end LatticeGauge
