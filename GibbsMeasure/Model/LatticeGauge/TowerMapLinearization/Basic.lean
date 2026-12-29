/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMap.Basic
public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgAnalytic

/-!
# Coordinates and derivative of the root average

This file owns the chart coordinates and derivative of a `TowerMap`. These are the ROOT
average (R) of CMP 109 (2.4), the tilde of CMP 98 (88)/(97). The double-bar average of CMP 98
(89)-(91) also straightens by a field-dependent gauge transformation.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {L N K : ℕ}

/-- The right-trivialised coordinates of level `i` of a tower in a chart `e` at the identity.
This is the ROOT average (R) of CMP 109 (2.4), the tilde of CMP 98 (88)/(97).
For the unitary exponential chart this is `arg (𝒯 (exp (i Y) U) (𝒯 U)⁻¹)`. -/
noncomputable def levelCoordOfTower (e : OpenPartialHomeomorph G E) (𝒯 : TowerMap ι G L)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → E) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → E :=
  fun c ↦ e (𝒯 N K (fun l ↦ e.symm (Y l) * U l) i c * (𝒯 N K U i c)⁻¹)

/-- The linearised ROOT average (R) of CMP 109 (2.4): one derivative at zero per coarse link.
At a nondifferentiable coordinate its row is zero, independently of the other coordinates. -/
noncomputable def towerAverageDerivOfTower (e : OpenPartialHomeomorph G E)
    (𝒯 : TowerMap ι G L) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ) :
    (LatticeLink (ι → ZMod (towerSize L N K)) ι → E) →L[ℝ]
      LatticeLink (ι → ZMod (towerSize L N i)) ι → E :=
  ContinuousLinearMap.pi fun c ↦ fderiv ℝ (fun Y ↦ levelCoordOfTower e 𝒯 U i Y c) 0

/-- Each row of the ROOT average (R) differentiates only its own coordinate. -/
theorem towerAverageDerivOfTower_apply (e : OpenPartialHomeomorph G E) (𝒯 : TowerMap ι G L)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → E)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    towerAverageDerivOfTower e 𝒯 U i Y c =
      fderiv ℝ (fun Y ↦ levelCoordOfTower e 𝒯 U i Y c) 0 Y :=
  rfl

/-- Where the ROOT-average coordinates are differentiable, their derivative is the
linearised ROOT average (R) of CMP 109 (2.4). -/
theorem hasFDerivAt_levelCoordOfTower [Finite ι] [NeZero L] [NeZero N]
    (e : OpenPartialHomeomorph G E) (𝒯 : TowerMap ι G L)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (i : ℕ)
    (hU : DifferentiableAt ℝ (levelCoordOfTower e 𝒯 U i) 0) :
    HasFDerivAt (levelCoordOfTower e 𝒯 U i) (towerAverageDerivOfTower e 𝒯 U i) 0 := by
  classical
  let := Fintype.ofFinite ι
  refine (hasFDerivAt_pi' (𝕜 := ℝ)
    (F' := fun _ : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦ E)
    (Φ := levelCoordOfTower e 𝒯 U i) (Φ' := towerAverageDerivOfTower e 𝒯 U i)
    (x := 0)).2 fun c ↦ ?_
  rw [towerAverageDerivOfTower, ContinuousLinearMap.proj_pi]
  exact ((differentiableAt_pi (𝕜 := ℝ)
    (F' := fun _ : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦ E)
    (Φ := levelCoordOfTower e 𝒯 U i) (x := 0)).1 hU c).hasFDerivAt

/-- The ROOT average (R) of a tower returning its input at the finest level has identity
linearisation there, at every background, in any identity chart containing zero. -/
theorem towerAverageDerivOfTower_self [Finite ι] [NeZero L] [NeZero N]
    (e : OpenPartialHomeomorph G E)
    (𝒯 : TowerMap ι G L) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G)
    (h𝒯 : ∀ V, 𝒯 N K V K = V) (he : (0 : E) ∈ e.target) :
    towerAverageDerivOfTower e 𝒯 U K =
      ContinuousLinearMap.id ℝ (LatticeLink (ι → ZMod (towerSize L N K)) ι → E) := by
  let := Fintype.ofFinite ι
  have hev : levelCoordOfTower e 𝒯 U K =ᶠ[𝓝 0] id := by
    have hl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
        ∀ᶠ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → E in 𝓝 0,
          Y l ∈ e.target :=
      (continuous_apply l).continuousAt.eventually (e.open_target.mem_nhds he)
    filter_upwards [eventually_all.2 hl] with Y hY
    funext l
    simp only [levelCoordOfTower, h𝒯, mul_inv_cancel_right, id]
    exact e.right_inv (hY l)
  have hid := (hasFDerivAt_id (𝕜 := ℝ)
    (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → E)).congr_of_eventuallyEq hev
  exact (hasFDerivAt_levelCoordOfTower e 𝒯 U K hid.differentiableAt).unique hid

end LatticeGauge
