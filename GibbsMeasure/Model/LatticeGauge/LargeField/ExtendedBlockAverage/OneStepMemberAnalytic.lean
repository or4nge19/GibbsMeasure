/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.OneStepAnalytic

/-!
# Analyticity of the actual extended step in its special-unitary chart

The curvature window lies strictly inside branch (a). The input and output fields stay
in the actual chart domains on one positive twist ball, independent of the volume.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

/-- The extended step is analytic in the source group's exponential chart on a volume
independent neighbourhood. The positive curvature window is strictly below the branch
threshold, and the same radius keeps both chart evaluations in their actual domains. -/
theorem eventually_exists_analyticOnNhd_levelCoordOfTower_extended_one
    {s : ℝ} (hs0 : 0 < s) (hsπ : s ≤ Real.pi)
    (hs : ∀ g : Matrix.specialUnitaryGroup n ℂ, ‖(g : Matrix n n ℂ) - 1‖ < s →
      Matrix.tracelessToSelfAdjoint n (Matrix.tracelessPart n
        (Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g))) =
          Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g)) :
    let φ := Matrix.specialUnitaryGroup.toUnitary (n := n)
    let j := Matrix.tracelessToSelfAdjoint n
    let p := Matrix.tracelessPart n
    let e := Unitary.subgroupExpChart φ j p
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary
      Matrix.tracelessPart_tracelessToSelfAdjoint
      Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary hsπ hs
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω →
      ∃ κ > 0, κ < ω ∧ ∃ ρ > 0, ρ ≤ s ∧ ∃ C > 0,
        ∀ (N : ℕ) [NeZero N],
          ∀ U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ,
            (∀ q : LatticePlaquette (ι → ZMod (L * N)) ι,
              ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
                Matrix n n ℂ) - 1‖ ≤ κ) →
            let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L
            AnalyticOnNhd ℝ (levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0)
              (Metric.ball 0 ρ) ∧
            ∀ (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n),
              Y ∈ Metric.ball 0 ρ →
              ‖levelCoordOfTower e (finestAverageTower L 𝓐) (K := 1) U 0 Y‖ ≤ C * ‖Y‖ ∧
                (∀ l, Y l ∈ e.target) ∧
                  ∀ c, 𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ ∈ e.source := by
  intro φ j p e
  filter_upwards [eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_eq_complexBlockAverage
    (ι := ι) (n := n) (L := L)] with r hr
  filter_upwards [hr] with ε hε ω hω
  obtain ⟨σ, hσeq, hσ⟩ := ((hε ω hω).and self_mem_nhdsWithin).exists
  let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := ι) (n := n) r ε ω L
  obtain ⟨κ, hκ, R, hR, C, hC, H⟩ :=
    exists_analyticOnNhd_levelCoordOfTower_one_of_complexBlockAverage 𝓐 hσ hσeq e
      (fun _ ↦ rfl) (fun Y ↦ Unitary.expLift_spec φ j
        Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary Y)
  let ρ := min R (min s (s / (C + 1)))
  have hρ : 0 < ρ := lt_min hR (lt_min hs0 (div_pos hs0 (by linarith)))
  refine ⟨min κ (ω / 2), lt_min hκ (by positivity),
    (min_le_right _ _).trans_lt (by linarith), ρ, hρ,
    (min_le_right _ _).trans (min_le_left _ _), C, hC, fun N _ U hU ↦ ?_⟩
  obtain ⟨han, hb⟩ := H N U fun q ↦ (hU q).trans (min_le_left _ _)
  refine ⟨han.mono (Metric.ball_subset_ball (min_le_left _ _)), fun Y hY ↦ ?_⟩
  have hYR : Y ∈ Metric.ball 0 R := Metric.ball_subset_ball (min_le_left _ _) hY
  have hYs : ‖Y‖ < s := (mem_ball_zero_iff.1 hY).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hYC' : ‖Y‖ * (C + 1) < s :=
    (lt_div_iff₀ (by linarith : 0 < C + 1)).1 ((mem_ball_zero_iff.1 hY).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hYC : (C + 1) * ‖Y‖ < s := by nlinarith
  have hsource (c : LatticeLink (ι → ZMod N) ι) :
      𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹ ∈ e.source := by
    change ‖((φ (_ * _) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 ∧
      ‖Unitary.argSelfAdjoint (φ (_ * _))‖ < s
    refine ⟨(hb Y hYR c).2.trans (by norm_num), (hb Y hYR c).1.trans_lt ?_⟩
    nlinarith [norm_nonneg Y]
  refine ⟨?_, ?_, hsource⟩
  · rw [levelCoordOfTower_finestAverageTower_one]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (norm_nonneg Y))).2
    intro c
    change ‖e (𝓐 N (fun l ↦ e.symm (Y l) * U l) c * (𝓐 N U c)⁻¹)‖ ≤ C * ‖Y‖
    rw [← j.norm_map, Unitary.apply_subgroupExpChart_of_mem_source φ j p
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary
      Matrix.tracelessPart_tracelessToSelfAdjoint
      Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary hsπ hs (hsource c)]
    exact (hb Y hYR c).1
  · intro l
    change Y l ∈ Metric.ball 0 s
    rw [mem_ball_zero_iff]
    exact (norm_le_pi_norm Y l).trans_lt hYs

end LatticeGauge
