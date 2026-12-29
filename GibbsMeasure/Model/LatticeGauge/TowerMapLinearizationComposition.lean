/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearizationAnalytic
public import GibbsMeasure.Mathlib.Analysis.Analytic.ScaledComposition

/-!
# Composition of tower coordinates

A consistent tower is composed in its actual group chart. The chart inverse is
used only on values in its source, so the intermediate coordinates reconstruct
the entire intermediate group field.
-/

@[expose] public section

namespace LatticeGauge

variable {ι G E : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℝ E] [NeZero L] [NeZero N] in
/-- The level coordinates of a consistent tower compose through the one-step
coordinates whenever the intermediate relative field lies in the chart source. -/
theorem levelCoordOfTower_eq_oneStep_comp
    (e : OpenPartialHomeomorph G E) (𝒯 : TowerMap ι G L)
    (A : (j : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι → G) →
      LatticeLink (ι → ZMod (towerSize L N j)) ι → G)
    {i : ℕ}
    (hstep : ∀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      𝒯 N K V i = A i (𝒯 N K V (i + 1)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → E)
    (hsource : ∀ l, 𝒯 N K (fun b ↦ e.symm (Y b) * U b) (i + 1) l *
      (𝒯 N K U (i + 1) l)⁻¹ ∈ e.source) :
    levelCoordOfTower e 𝒯 U i Y =
      (fun Z c ↦ e (A i (fun l ↦ e.symm (Z l) * 𝒯 N K U (i + 1) l) c *
        (A i (𝒯 N K U (i + 1)) c)⁻¹)) (levelCoordOfTower e 𝒯 U (i + 1) Y) := by
  have hfield : (fun l ↦ e.symm (levelCoordOfTower e 𝒯 U (i + 1) Y l) *
      𝒯 N K U (i + 1) l) = 𝒯 N K (fun b ↦ e.symm (Y b) * U b) (i + 1) := by
    funext l
    change e.symm (e (_ * _⁻¹)) * _ = _
    rw [e.left_inv (hsource l), inv_mul_cancel_right]
  change (fun c ↦ e (𝒯 N K (fun b ↦ e.symm (Y b) * U b) i c *
    (𝒯 N K U i c)⁻¹)) = _
  rw [hstep, hstep]
  dsimp only
  rw [hfield]

/-- Analytic one-step coordinates on a common ball give analytic coordinates of the
whole consistent tower. At `k` steps the radius is `r / C ^ k`; neither its choice
nor the bound `C ^ k` involves the cardinalities of the level tori. -/
theorem analyticOnNhd_levelCoordOfTower_of_oneStep
    (e : OpenPartialHomeomorph G E) (𝒯 : TowerMap ι G L)
    (A : (j : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι → G) →
      LatticeLink (ι → ZMod (towerSize L N j)) ι → G)
    (htop : ∀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → G, 𝒯 N K V K = V)
    (hstep : ∀ (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (j : ℕ),
      j < K → 𝒯 N K V j = A j (𝒯 N K V (j + 1)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G)
    {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C)
    (htarget : Metric.ball (0 : E) r ⊆ e.target)
    (hA : ∀ j < K,
      let f := fun (Z : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι → E) c ↦
        e (A j (fun l ↦ e.symm (Z l) * 𝒯 N K U (j + 1) l) c *
          (A j (𝒯 N K U (j + 1)) c)⁻¹)
      AnalyticOnNhd ℝ f (Metric.ball 0 r) ∧
        ∀ Z ∈ Metric.ball 0 r, ‖f Z‖ ≤ C * ‖Z‖ ∧
          ∀ c, A j (fun l ↦ e.symm (Z l) * 𝒯 N K U (j + 1) l) c *
            (A j (𝒯 N K U (j + 1)) c)⁻¹ ∈ e.source) :
    ∀ i ≤ K, AnalyticOnNhd ℝ (levelCoordOfTower e 𝒯 U i)
      (Metric.ball 0 (r / C ^ (K - i))) ∧
      ∀ Y ∈ Metric.ball 0 (r / C ^ (K - i)),
        ‖levelCoordOfTower e 𝒯 U i Y‖ ≤ C ^ (K - i) * ‖Y‖ ∧
          ∀ c, 𝒯 N K (fun l ↦ e.symm (Y l) * U l) i c * (𝒯 N K U i c)⁻¹ ∈ e.source := by
  let f := fun j (Z : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι → E) c ↦
    e (A j (fun l ↦ e.symm (Z l) * 𝒯 N K U (j + 1) l) c *
      (A j (𝒯 N K U (j + 1)) c)⁻¹)
  let Q := fun j (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → E) ↦
    ∀ c, 𝒯 N K (fun l ↦ e.symm (Y l) * U l) j c * (𝒯 N K U j c)⁻¹ ∈ e.source
  have H := analyticOnNhd_of_sequence (𝕜 := ℝ) f
    (E := fun j ↦ LatticeLink (ι → ZMod (towerSize L N j)) ι → E)
    (fun j ↦ levelCoordOfTower e 𝒯 U j) Q hr (fun _ ↦ C) (fun _ _ ↦ hC)
    (by
      intro j hj
      refine ⟨(hA j hj).1, fun Z hZ ↦ ?_⟩
      exact ((hA j hj).2 Z hZ).1)
    (⟨?_, fun Y hY ↦ ?_⟩) (fun j hj Y hQ hnorm ↦ ?_)
  · intro i hi
    simpa only [Finset.prod_const, Nat.card_Ico] using H i hi
  · intro Y hY
    apply analyticAt_id.congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hY] with Z hZ
    funext l
    change Z l = e (𝒯 N K (fun b ↦ e.symm (Z b) * U b) K l * (𝒯 N K U K l)⁻¹)
    rw [htop, htop, mul_inv_cancel_right]
    exact (e.right_inv (htarget (mem_ball_zero_iff.2
      ((norm_le_pi_norm Z l).trans_lt (mem_ball_zero_iff.1 hZ))))).symm
  · have hid : levelCoordOfTower e 𝒯 U K Y = Y := by
      funext l
      change e (𝒯 N K (fun b ↦ e.symm (Y b) * U b) K l * (𝒯 N K U K l)⁻¹) = Y l
      rw [htop, htop, mul_inv_cancel_right]
      exact e.right_inv (htarget (mem_ball_zero_iff.2
        ((norm_le_pi_norm Y l).trans_lt (mem_ball_zero_iff.1 hY))))
    refine ⟨(congrArg norm hid).le, fun c ↦ ?_⟩
    rw [htop, htop, mul_inv_cancel_right]
    exact e.map_target (htarget (mem_ball_zero_iff.2
      ((norm_le_pi_norm Y c).trans_lt (mem_ball_zero_iff.1 hY))))
  · refine ⟨levelCoordOfTower_eq_oneStep_comp e 𝒯 A (fun V ↦ hstep V j hj) U Y hQ,
      fun c ↦ ?_⟩
    have hfield : (fun l ↦ e.symm (levelCoordOfTower e 𝒯 U (j + 1) Y l) *
        𝒯 N K U (j + 1) l) = 𝒯 N K (fun l ↦ e.symm (Y l) * U l) (j + 1) := by
      funext l
      change e.symm (e (_ * _⁻¹)) * _ = _
      rw [e.left_inv (hQ l), inv_mul_cancel_right]
    have h := (hA j hj).2 _ (mem_ball_zero_iff.2 hnorm) |>.2 c
    rw [hfield, ← hstep _ j hj, ← hstep _ j hj] at h
    exact h

end LatticeGauge
