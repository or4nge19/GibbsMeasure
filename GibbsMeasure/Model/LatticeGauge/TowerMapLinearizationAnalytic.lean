/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearization
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic tower coordinates from a complex extension

Real tower coordinates inherit analyticity from their holomorphic extension through a real
linear isometric inclusion and a continuous linear projection. The radius is unchanged.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι G E F : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] {L N K : ℕ} [NeZero L] [NeZero N]

/-- A holomorphic extension of a tower's coordinates gives real analytic coordinates on
the same ball. The coordinate spaces and the tower are arbitrary. -/
theorem analyticOnNhd_levelCoordOfTower_of_complexExtension
    (e : OpenPartialHomeomorph G E) (𝒯 : TowerMap ι G L)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ)
    (j : E →ₗᵢ[ℝ] F) (p : F →L[ℝ] E)
    (f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → F) →
      LatticeLink (ι → ZMod (towerSize L N i)) ι → F) {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (heq : ∀ Y ∈ Metric.ball 0 r,
      levelCoordOfTower e 𝒯 U i Y = fun c ↦ p (f (fun l ↦ j (Y l)) c)) :
    AnalyticOnNhd ℝ (levelCoordOfTower e 𝒯 U i) (Metric.ball 0 r) := by
  let jπ : (LatticeLink (ι → ZMod (towerSize L N K)) ι → E) →L[ℝ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → F) :=
    ContinuousLinearMap.pi fun l ↦ j.toContinuousLinearMap.comp (ContinuousLinearMap.proj l)
  let pπ : (LatticeLink (ι → ZMod (towerSize L N i)) ι → F) →L[ℝ]
      (LatticeLink (ι → ZMod (towerSize L N i)) ι → E) :=
    ContinuousLinearMap.pi fun c ↦ p.comp (ContinuousLinearMap.proj c)
  intro Y hY
  have hjY : jπ Y ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff] at hY ⊢
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg Y)).2 (fun l ↦ ?_) |>.trans_lt hY
    change ‖j (Y l)‖ ≤ ‖Y‖
    rw [j.norm_map]
    exact norm_le_pi_norm Y l
  have h : AnalyticAt ℝ (fun Z ↦ pπ (f (jπ Z))) Y :=
    (pπ.analyticAt (f (jπ Y))).comp (f := fun Z ↦ f (jπ Z))
      (((hf (jπ Y) hjY).restrictScalars (𝕜 := ℝ)).comp
        (f := fun Z ↦ jπ Z) (jπ.analyticAt Y))
  refine h.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hY] with Z hZ
  exact (heq Z hZ).symm

end LatticeGauge
