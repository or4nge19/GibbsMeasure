/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OneStepClassAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerCurvature
public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearizationComposition
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity

/-!
# Analyticity of the extended tower on its small-field class

The existing tower is composed through its actual special-unitary chart. A common
one-step ball gives a ball whose radius depends on the number of steps and the
chosen class constants, and is independent of every torus side.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- The inner order of choice for every depth: after `L`, `rB`, and `εB`, choose
`ρ` and the bound `C ≥ 1` before the class constant (`C` is the maximum of the one-step
bound and `1`). The same one-step radius `ρ` and `C` work at every volume and depth on the
full intermediate plaquette class, with radius `ρ / C ^ (K - i)` and bound `C ^ (K - i)`
at level `i`. -/
theorem eventually_exists_pos_analyticOnNhd_levelCoordOfTower_extended (n : ℕ)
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
    ∀ (L : ℕ) [NeZero L], ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ),
      ∃ ρ > 0, ∃ C ≥ 1, ∀ᶠ εᵥ in 𝓝[>] (0 : ℝ),
        0 < εᵥ ∧ εᵥ < thresholdOfTolerance (Fin 4) (Fin n) L εB ∧
          ∀ (N K : ℕ) [NeZero N],
            let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap rB εB
              (thresholdOfTolerance (Fin 4) (Fin n) L εB) L
            let 𝒯 := finestAverageTower L 𝓐
            ∀ U : LevelField (Fin 4) (Fin n) L N K,
              (∀ j < K, ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N (j + 1))) (Fin 4),
                ‖((plaquetteHolonomy (Pi.single · 1) (𝒯 N K U (j + 1)) q :
                  Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ) →
              ∀ i ≤ K, AnalyticOnNhd ℝ (levelCoordOfTower e 𝒯 U i)
                (Metric.ball 0 (ρ / C ^ (K - i))) ∧
                ∀ Y ∈ Metric.ball 0 (ρ / C ^ (K - i)),
                  ‖levelCoordOfTower e 𝒯 U i Y‖ ≤ C ^ (K - i) * ‖Y‖ ∧
                    ∀ c, 𝒯 N K (fun l ↦ e.symm (Y l) * U l) i c *
                      (𝒯 N K U i c)⁻¹ ∈ e.source := by
  intro φ j p e L _
  filter_upwards [eventually_exists_pos_analyticOnNhd_levelCoordOfTower_extended_one
    n hs0 hsπ hs L] with rB hrB
  filter_upwards [hrB] with εB hεB
  obtain ⟨ρ, hρ, hρs, C, hC, H⟩ := hεB
  refine ⟨ρ, hρ, max C 1, le_max_right _ _, ?_⟩
  filter_upwards [H] with εᵥ hεᵥ
  obtain ⟨hεᵥ0, hεᵥω, H⟩ := hεᵥ
  refine ⟨hεᵥ0, hεᵥω, fun N K _ ↦ ?_⟩
  intro 𝓐 𝒯 U hU
  let A := fun j ↦ 𝓐 (towerSize L N j)
  apply analyticOnNhd_levelCoordOfTower_of_oneStep e 𝒯 A
  · intro V
    funext l
    exact finestAverage_self_apply_of_map V l A
  · intro V j hj
    exact finestAverage_succ (by omega) V A
  · exact hρ
  · exact le_max_right _ _
  · intro y hy
    change y ∈ Metric.ball 0 s
    exact Metric.ball_subset_ball hρs hy
  · intro j hj
    obtain ⟨_, han, hb⟩ := H (towerSize L N j) (𝒯 N K U (j + 1)) (hU j hj)
    refine ⟨?_, fun Z hZ ↦ ⟨?_, (hb Z hZ).2.2⟩⟩
    · have hcoord := funext (fun Z ↦ levelCoordOfTower_finestAverageTower_one
        (L := L) (N := towerSize L N j) 𝓐 e (𝒯 N K U (j + 1)) Z)
      rw [hcoord] at han
      exact han
    · have h := (hb Z hZ).1
      have hcoord := levelCoordOfTower_finestAverageTower_one
        (L := L) (N := towerSize L N j) 𝓐 e (𝒯 N K U (j + 1)) Z
      rw [hcoord] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg Z))

/-- The `k`-step coordinates of the actual extended average are analytic uniformly
in the volume on backgrounds whose intermediate fields lie in the selected class.
All intermediate chart evaluations remain in the source of the same chart.

`MemberTowerCurvature` derives the intermediate premise from the finest class of CMP 98
(52) at every input level of the base-side-two tower. The corollary below uses that result;
the present form also applies to arbitrary intermediate fields and base sides. -/
theorem eventuallyChosenAt_exists_analyticOnNhd_levelCoordOfTower_extended (n : ℕ)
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
      ∃ ρ > 0, ∃ C ≥ 1, ∀ (N K : ℕ) [NeZero N],
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ j < K, ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N (j + 1))) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) (𝒯 N K U (j + 1)) q :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ) →
          ∀ i ≤ K, AnalyticOnNhd ℝ (levelCoordOfTower e 𝒯 U i)
            (Metric.ball 0 (ρ / C ^ (K - i))) ∧
            ∀ Y ∈ Metric.ball 0 (ρ / C ^ (K - i)),
              ‖levelCoordOfTower e 𝒯 U i Y‖ ≤ C ^ (K - i) * ‖Y‖ ∧
                ∀ c, 𝒯 N K (fun l ↦ e.symm (Y l) * U l) i c *
                  (𝒯 N K U i c)⁻¹ ∈ e.source := by
  intro φ j p e
  apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
    (Q := fun L rB εB εᵥ ↦ ∀ [NeZero L],
      ∃ ρ > 0, ∃ C ≥ 1, ∀ (N K : ℕ) [NeZero N],
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap rB εB
          (thresholdOfTolerance (Fin 4) (Fin n) L εB) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ j < K, ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N (j + 1))) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) (𝒯 N K U (j + 1)) q :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ) →
          ∀ i ≤ K, AnalyticOnNhd ℝ (levelCoordOfTower e 𝒯 U i)
            (Metric.ball 0 (ρ / C ^ (K - i))) ∧
            ∀ Y ∈ Metric.ball 0 (ρ / C ^ (K - i)),
              ‖levelCoordOfTower e 𝒯 U i Y‖ ≤ C ^ (K - i) * ‖Y‖ ∧
                ∀ c, 𝒯 N K (fun l ↦ e.symm (Y l) * U l) i c *
                  (𝒯 N K U i c)⁻¹ ∈ e.source)
  intro L hL
  have : NeZero L := ⟨hL.ne'⟩
  filter_upwards [eventually_exists_pos_analyticOnNhd_levelCoordOfTower_extended
    n hs0 hsπ hs L] with rB hrB
  filter_upwards [hrB] with εB hεB
  obtain ⟨ρ, hρ, C, hC, H⟩ := hεB
  filter_upwards [H] with εᵥ hεᵥ _
  exact ⟨ρ, hρ, C, hC, hεᵥ.2.2⟩

/-- The real analytic chart on the finest plaquette class (52), at base side two.
The printed intermediate factor two is supplied by `MemberTowerCurvature`. The radius
still has the stated `C ^ (K - i)` dependence; this is not a depth-uniform estimate. -/
theorem eventuallyChosenAt_exists_analyticOnNhd_levelCoordOfTower_extended_of_finest (n : ℕ)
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
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ρ > 0, ∃ C ≥ 1, ∀ K : ℕ,
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L 2 K,
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U q :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * K)) →
          ∀ i ≤ K, AnalyticOnNhd ℝ (levelCoordOfTower e 𝒯 U i)
            (Metric.ball 0 (ρ / C ^ (K - i))) ∧
            ∀ Y ∈ Metric.ball 0 (ρ / C ^ (K - i)),
              ‖levelCoordOfTower e 𝒯 U i Y‖ ≤ C ^ (K - i) * ‖Y‖ ∧
                ∀ c, 𝒯 2 K (fun l ↦ e.symm (Y l) * U l) i c *
                  (𝒯 2 K U i c)⁻¹ ∈ e.source := by
  intro φ j p e
  refine ((eventuallyChosenAt_exists_analyticOnNhd_levelCoordOfTower_extended n
    hs0 hsπ hs).and
      (eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_inputs_le n)).mono
        fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ρ, hρ, C, hC, H⟩ := @h.1 hinst
  refine ⟨ρ, hρ, C, hC, ?_⟩
  intro K 𝓐 𝒯 U hU
  exact H 2 K U (@h.2 hinst hL K U hU)

/-- Pure gauges satisfy every intermediate plaquette window of the analytic tower.
The gauge is arbitrary; no bound on its links is required. -/
theorem IsBlockAverage.plaquetteHolonomy_finestAverageTower_gaugeTransform_one
    {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
    {L N K M₀ : ℕ} [NeZero L] [NeZero N]
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐)
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    {j : ℕ} (hj : j ≤ K)
    (q : LatticePlaquette (ι → ZMod (towerSize L N j)) ι) :
    plaquetteHolonomy (Pi.single · 1)
      (finestAverageTower L 𝓐 N K
        (LatticeGauge.gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u 1) j) q = 1 := by
  have hflat : finestAverageTower L 𝓐 N K 1 j = 1 := by
    funext l
    exact finestAverage_one_of_map_one (fun j ↦ h𝓐.map_one _) j l
  rw [h𝓐.towerCovariant_finestAverageTower N K u 1 j hj, hflat,
    plaquetteHolonomy_gaugeTransform]
  simp [plaquetteHolonomy, squareHolonomy]

end LatticeGauge
