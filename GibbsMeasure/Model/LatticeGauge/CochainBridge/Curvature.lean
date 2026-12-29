/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Basic
public import GibbsMeasure.Model.LatticeGauge.GaugeTransform
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant

/-!
# The covariant square is the action of plaquette holonomy

The square of the covariant gradient is the holonomy defect acting on the value transported
back across the second pair of edges. The holonomy is the existing lattice gauge object.
-/

@[expose] public section

open CubicalCell CubicalCochain

namespace LatticeGauge

variable {X ι G M : Type*} [AddCommGroup X] [LinearOrder ι]
  [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- The model gauge action conjugates the host differential in every degree. -/
theorem covariantCoboundary_gaugeTransform (e : ι → X)
    (U : LatticeLink X ι → G) (g : X → G) (k : ℕ) (u : CubicalCell X ι k → M) :
    covariantCoboundary e
      (gaugeTransform LatticeLink.site (LatticeLink.target e) g U ∘
        LatticeLink.equivCubicalCell.symm) k (fun c ↦ g c.site • u c) =
      fun c ↦ g c.site • covariantCoboundary e
        (U ∘ LatticeLink.equivCubicalCell.symm) k u c := by
  have h : gaugeTransform LatticeLink.site (LatticeLink.target e) g U ∘
      LatticeLink.equivCubicalCell.symm =
      fun c ↦ g c.site * (U ∘ LatticeLink.equivCubicalCell.symm) c *
        (g (c.site + e (linkEquiv.symm c).2))⁻¹ := by
    funext c
    obtain ⟨l, rfl⟩ := LatticeLink.equivCubicalCell.surjective c
    simp only [Function.comp_apply, Equiv.symm_apply_apply, gaugeTransform_apply,
      LatticeLink.equivCubicalCell_apply, LatticeLink.target]
    -- Cancel the inverse equivalence before reducing the cell constructor.
    simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]
    rfl
  rw [h]
  exact covariantCoboundary_gauge g u

/-- The plaquette curvature acts through the existing square holonomy. -/
theorem covariantCoboundary_sq_eq_squareHolonomy_smul_sub (e : ι → X)
    (U : LatticeLink X ι → G) (u : CubicalCell X ι 0 → M) (x : X)
    {i j : ι} (hij : i < j) :
    covariantCoboundary e (U ∘ LatticeLink.equivCubicalCell.symm) 1
      (covariantCoboundary e (U ∘ LatticeLink.equivCubicalCell.symm) 0 u)
      (plaquetteEquiv (x, ⟨(i, j), hij⟩)) =
      squareHolonomy e U x i j •
        ((U ⟨x, j⟩ * U ⟨x + e j, i⟩) • u (vertexEquiv (x + e i + e j))) -
      (U ⟨x, j⟩ * U ⟨x + e j, i⟩) • u (vertexEquiv (x + e i + e j)) := by
  rw [covariantCoboundary_covariantCoboundary_zero _ _ hij]
  simp only [Function.comp_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]
  simp [squareHolonomy, mul_smul]

end LatticeGauge
