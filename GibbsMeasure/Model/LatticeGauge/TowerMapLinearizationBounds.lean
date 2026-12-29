/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearizationAnalytic

/-!
# Bounds and support of the tower derivative

A linear bound for the chart controls the norm of the existing derivative. Exact
locality of a tower row gives the corresponding support statement for that row's
derivative, without an additional differentiability assumption.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι G E : Type*} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {L N K : ℕ} [NeZero L] [NeZero N]

/-- A bound for the chart on any positive ball bounds the actual tower derivative
by the same constant. In applications the chart bound follows from complex Schwarz. -/
theorem norm_towerAverageDerivOfTower_le_of_bound
    (e : OpenPartialHomeomorph G E) (𝒯 : TowerMap ι G L)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hB : ∀ Y ∈ Metric.ball 0 r, ‖levelCoordOfTower e 𝒯 U i Y‖ ≤ C * ‖Y‖) :
    ‖towerAverageDerivOfTower e 𝒯 U i‖ ≤ C := by
  have hzero : levelCoordOfTower e 𝒯 U i 0 = 0 := by
    apply norm_eq_zero.1
    have h := hB 0 (Metric.mem_ball_self hr)
    have hle : ‖levelCoordOfTower e 𝒯 U i 0‖ ≤ 0 := by
      simpa only [norm_zero, mul_zero] using h
    exact le_antisymm hle (norm_nonneg _)
  have hrow (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      ‖fderiv ℝ (fun Y ↦ levelCoordOfTower e 𝒯 U i Y c) 0‖ ≤ C := by
    apply norm_fderiv_le_of_lip' ℝ hC
    filter_upwards [Metric.ball_mem_nhds 0 hr] with Y hY
    simpa only [hzero, Pi.zero_apply, sub_zero] using
      (norm_le_pi_norm (levelCoordOfTower e 𝒯 U i Y) c).trans (hB Y hY)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro Y
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg Y))).2
  intro c
  exact ((fderiv ℝ (fun Z ↦ levelCoordOfTower e 𝒯 U i Z c) 0).le_opNorm Y).trans
    (mul_le_mul_of_nonneg_right (hrow c) (norm_nonneg Y))

omit [Fintype ι] [DecidableEq ι] in
/-- A local tower row annihilates every variation vanishing on its determining set.
This includes nondifferentiable rows, whose derivative is zero by definition. -/
theorem towerAverageDerivOfTower_apply_eq_zero_of_local [Finite ι]
    (e : OpenPartialHomeomorph G E) (𝒯 : TowerMap ι G L)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (S : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι))
    (hlocal : ∀ V W : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      Set.EqOn V W S → 𝒯 N K V i c = 𝒯 N K W i c)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → E) (hY : ∀ l ∈ S, Y l = 0) :
    towerAverageDerivOfTower e 𝒯 U i Y c = 0 := by
  classical
  let := Fintype.ofFinite ι
  let f := fun Z ↦ levelCoordOfTower e 𝒯 U i Z c
  change fderiv ℝ f 0 Y = 0
  by_cases hd : DifferentiableAt ℝ f 0
  · have hcurve : (fun t : ℝ ↦ f (t • Y)) = fun _ ↦ f 0 := by
      funext t
      change e (𝒯 N K (fun l ↦ e.symm ((t • Y) l) * U l) i c * _) =
        e (𝒯 N K (fun l ↦ e.symm (0 : E) * U l) i c * _)
      have h := hlocal (fun l ↦ e.symm ((t • Y) l) * U l)
        (fun l ↦ e.symm (0 : E) * U l)
        (fun l hl ↦ by simp only [Pi.smul_apply, hY l hl, smul_zero])
      rw [h]
    have hline : HasDerivAt (fun t : ℝ ↦ t • Y) Y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have hd0 : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • Y) := by
      simpa only [zero_smul] using hd.hasFDerivAt
    have h := hd0.comp_hasDerivAt (0 : ℝ) hline
    change HasDerivAt (fun t : ℝ ↦ f (t • Y)) (fderiv ℝ f 0 Y) 0 at h
    rw [hcurve] at h
    exact h.unique (hasDerivAt_const 0 (f 0))
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

end LatticeGauge
