/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OneStepMemberAnalytic

/-!
# The analytic curvature window in the order of choice

The class constant is chosen after the barycentric tolerances and before the volume.
The entire plaquette class lies in every branch set `S_c`, and the one-step tower
coordinates are analytic on one common twist ball at all its backgrounds.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace EventuallyChosenAt

/-- A property of the tolerances and then the class constant lifts to the full order
when its choices are made before every later letter. -/
theorem of_forall_pos_eventually_rBary_εBary_εv {Q : ℕ → ℝ → ℝ → ℝ → Prop}
    (hQ : ∀ L, 0 < L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ),
      ∀ᶠ εᵥ in 𝓝[>] (0 : ℝ), Q L rB εB εᵥ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ Q L 𝔭.rBary 𝔭.εBary εᵥ := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_gt_atTop 0] with L hL _
  filter_upwards [hQ L hL] with rB hrB
  filter_upwards [hrB] with εB hεB
  iterate 3 refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [hεB] with εᵥ hεᵥ
  iterate 10 refine Eventually.of_forall fun _ ↦ ?_
  exact hεᵥ

end EventuallyChosenAt

open LargeField

/-- The twist radius and analytic bound are selected from `L`, `rB`, and `εB`, before
 the class constant or any later choices. This is the inner order of choice; the same
 constants work for every volume and every field in the full plaquette class. -/
theorem eventually_exists_pos_analyticOnNhd_levelCoordOfTower_extended_one (n : ℕ)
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
      ∃ ρ > 0, ρ ≤ s ∧ ∃ C > 0, ∀ᶠ εᵥ in 𝓝[>] (0 : ℝ),
        0 < εᵥ ∧ εᵥ < thresholdOfTolerance (Fin 4) (Fin n) L εB ∧
          ∀ (N : ℕ) [NeZero N],
          ∀ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
            Matrix.specialUnitaryGroup (Fin n) ℂ,
            (∀ q : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) U q :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ) →
            let ω := thresholdOfTolerance (Fin 4) (Fin n) L εB
            let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap rB εB ω L
            (∀ c, U ∈ doubleBlockSmallSet (Fin n) L N ω c) ∧
              AnalyticOnNhd ℝ (levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0)
                (Metric.ball 0 ρ) ∧
              ∀ (Y : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
                Matrix.tracelessSelfAdjoint (Fin n)), Y ∈ Metric.ball 0 ρ →
                ‖levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0 Y‖ ≤ C * ‖Y‖ ∧
                  (∀ l, Y l ∈ e.target) ∧
                    ∀ c, 𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ ∈ e.source := by
  intro φ j p e L _
  filter_upwards [eventually_exists_analyticOnNhd_levelCoordOfTower_extended_one
    (ι := Fin 4) (n := Fin n) (L := L) hs0 hsπ hs] with rB hrB
  filter_upwards [hrB, self_mem_nhdsWithin] with εB hεB hεB0
  let ω := thresholdOfTolerance (Fin 4) (Fin n) L εB
  have hω : 0 < ω :=
    mul_pos (inv_pos.2 (contourToleranceFactor_pos (ι := Fin 4) (n := Fin n) L)) hεB0
  obtain ⟨κ, hκ, hκω, ρ, hρ, hρs, C, hC, H⟩ := hεB ω hω
  refine ⟨ρ, hρ, hρs, C, hC, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hκ] with εᵥ hεᵥ
  refine ⟨hεᵥ.1, hεᵥ.2.trans hκω, fun N _ U hU ↦ ?_⟩
  refine ⟨fun c ↦ mem_doubleBlockSmallSet_of_norm_le (hεᵥ.2.trans hκω) hU c, ?_⟩
  exact H N U fun q ↦ (hU q).trans hεᵥ.2.le

/-- The actual extended average is analytic around the full small-plaquette class at
the class constant of the order. The strict containment in every `S_c` and the input
and output chart memberships hold on the same volume independent twist ball. -/
theorem eventuallyChosenAt_exists_analyticOnNhd_levelCoordOfTower_extended_one (n : ℕ)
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
      0 < εᵥ ∧ εᵥ < thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary ∧
        ∃ ρ > 0, ρ ≤ s ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N],
          ∀ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
            Matrix.specialUnitaryGroup (Fin n) ℂ,
            (∀ q : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) U q :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ) →
            let ω := thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary
            let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary ω L
            (∀ c, U ∈ doubleBlockSmallSet (Fin n) L N ω c) ∧
              AnalyticOnNhd ℝ (levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0)
                (Metric.ball 0 ρ) ∧
              ∀ (Y : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
                Matrix.tracelessSelfAdjoint (Fin n)), Y ∈ Metric.ball 0 ρ →
                ‖levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0 Y‖ ≤ C * ‖Y‖ ∧
                  (∀ l, Y l ∈ e.target) ∧
                    ∀ c, 𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ ∈ e.source := by
  intro φ j p e
  apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
    (Q := fun L rB εB εᵥ ↦ ∀ [NeZero L],
      0 < εᵥ ∧ εᵥ < thresholdOfTolerance (Fin 4) (Fin n) L εB ∧
        ∃ ρ > 0, ρ ≤ s ∧ ∃ C > 0, ∀ (N : ℕ) [NeZero N],
          ∀ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
            Matrix.specialUnitaryGroup (Fin n) ℂ,
            (∀ q : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) U q :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ) →
            let ω := thresholdOfTolerance (Fin 4) (Fin n) L εB
            let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap rB εB ω L
            (∀ c, U ∈ doubleBlockSmallSet (Fin n) L N ω c) ∧
              AnalyticOnNhd ℝ (levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0)
                (Metric.ball 0 ρ) ∧
              ∀ (Y : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
                Matrix.tracelessSelfAdjoint (Fin n)), Y ∈ Metric.ball 0 ρ →
                ‖levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0 Y‖ ≤ C * ‖Y‖ ∧
                  (∀ l, Y l ∈ e.target) ∧
                    ∀ c, 𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ ∈ e.source)
  intro L hL
  have : NeZero L := ⟨hL.ne'⟩
  filter_upwards [eventually_exists_pos_analyticOnNhd_levelCoordOfTower_extended_one
    n hs0 hsπ hs L] with rB hrB
  filter_upwards [hrB] with εB hεB
  obtain ⟨ρ, hρ, hρs, C, hC, H⟩ := hεB
  filter_upwards [H] with εᵥ hεᵥ _
  exact ⟨hεᵥ.1, hεᵥ.2.1, ρ, hρ, hρs, C, hC, hεᵥ.2.2⟩

end LatticeGauge
