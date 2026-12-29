/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Basic
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLog
public import GibbsMeasure.Model.LatticeGauge.BackgroundGauge
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Covariant lattice differences through the cubical differential

Unitary conjugation is Mathlib's `Unitary.conjStarAlgAut ℂ A`, viewed as its underlying
complex linear equivalence. The same action is used for real and complex coefficient
formulas, including fields in the self-adjoint part. The covariant gradient `covariantGrad`
takes backgrounds in any group acting by left multiplication (unitary or units), transported by
Mathlib's conjugation action `ConjAct.smulOneHom`.
-/

@[expose] public section

open CubicalCell CubicalCochain

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A]

/-- The complex covariant site difference is the cubical covariant gradient. -/
theorem covariantDiffC_eq_covariantCoboundary (e : ι → X)
    (U : LatticeLink X ι → unitary A) (u : X → A) (l : LatticeLink X ι) :
    covariantDiffC e U u l = covariantCoboundary e
      (fun c ↦ (Unitary.conjStarAlgAut ℂ A
        (U (LatticeLink.equivCubicalCell.symm c))).toAlgEquiv.toLinearEquiv) 0
      (fun c ↦ u c.site) l.equivCubicalCell := by
  rw [LatticeLink.equivCubicalCell_apply, covariantCoboundary_zero_apply]
  simp only [LatticeLink.equivCubicalCell_symm_linkEquiv, vertexEquiv_apply,
    LinearEquiv.smul_def]
  rfl

/-- The background difference is the covariant gradient in the adjoint representation. -/
theorem backgroundDifference_eq_covariantCoboundary (e : ι → X)
    (U : LatticeLink X ι → unitary A) (u : X → selfAdjoint A) (x : X) (j : ι) :
    backgroundDifference e U u x j = covariantCoboundary e
      (fun c ↦ (Unitary.conjStarAlgAut ℂ A
        (U (LatticeLink.equivCubicalCell.symm c))).toAlgEquiv.toLinearEquiv) 0
      (fun c ↦ (u c.site : A)) (linkEquiv (x, j)) := by
  rw [covariantCoboundary_zero_apply]
  simp only [LatticeLink.equivCubicalCell_symm_linkEquiv, vertexEquiv_apply,
    LinearEquiv.smul_def]
  rfl

/-- A fixed link component has the same covariant gradient as a site field, with its spacing,
for a background in any group `Γ` acting by left multiplication, transported by Mathlib's
conjugation action (`ConjAct.smulOneHom`). -/
theorem covariantGrad_eq_covariantCoboundary {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] (e : ι → X) (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (Y : LatticeLink X ι → A) (j : ι) (l : LatticeLink X ι) :
    covariantGrad e ξ U Y j l = ξ⁻¹ • covariantCoboundary e
      (fun c ↦ ConjAct.smulOneHom A (U (LatticeLink.equivCubicalCell.symm c))) 0
      (fun c ↦ Y ⟨c.site, l.dir⟩) (linkEquiv (l.site, j)) := by
  rw [covariantCoboundary_zero_apply]
  simp only [LatticeLink.equivCubicalCell_symm_linkEquiv, vertexEquiv_apply]
  rfl

end LatticeGauge
