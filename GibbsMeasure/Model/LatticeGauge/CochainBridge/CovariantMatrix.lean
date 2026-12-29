/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Basic
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscalePerturbation

/-!
# Covariant difference matrices as cubical operators

Unitary operators act through their native linear isometry equivalences. The matrix
coordinate differences and their torus specialization are evaluations of the covariant
cubical gradient. The divergence of the operator-valued link field is the ordinary codiff.
-/

@[expose] public section

open CubicalCell CubicalCochain Matrix

namespace LatticeGauge

variable {X ι κ : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [LinearOrder ι] [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
/-- The covariant difference matrix is the coordinate matrix of the covariant gradient. -/
theorem covariantDiffMatrix_mulVec_eq_covariantCoboundary (e : ι → X)
    (S : X → ι → Prop) [∀ x j, Decidable (S x j)]
    (U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (v : X × κ → ℂ) (x : X) (j : ι) (a : κ) :
    (covariantDiffMatrix e S U *ᵥ v) ((x, j), a) = if S x j then
      (covariantCoboundary e
        (fun c ↦ (Unitary.linearIsometryEquiv
          (U (LatticeLink.equivCubicalCell.symm c))).toLinearEquiv) 0
        (fun c ↦ euclideanField v c.site) (linkEquiv (x, j))) a else 0 := by
  rw [covariantDiffMatrix_mulVec]
  split_ifs
  · rw [covariantCoboundary_zero_apply]
    simp only [LatticeLink.equivCubicalCell_symm_linkEquiv, vertexEquiv_apply,
      LinearEquiv.smul_def]
    rfl
  · rfl

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- The torus difference matrix is the covariant cubical gradient without a bond restriction. -/
theorem torusDiffMatrix_mulVec_eq_covariantCoboundary
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (v : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) (j : ι) (a : κ) :
    (torusDiffMatrix U *ᵥ v) ((x, j), a) =
      (covariantCoboundary (Pi.single · 1)
        (fun c ↦ (Unitary.linearIsometryEquiv
          (U (LatticeLink.equivCubicalCell.symm c))).toLinearEquiv) 0
        (fun c ↦ euclideanField v c.site) (linkEquiv (x, j))) a := by
  simpa only [ite_true] using
    covariantDiffMatrix_mulVec_eq_covariantCoboundary (Pi.single · 1) (fun _ _ ↦ True)
      U v x j a

omit [DecidableEq κ] [NeZero n] in
/-- The divergence of the operator-valued link field is the ordinary cubical codifferential. -/
theorem linkDivergence_eq_codiff
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (x : ι → ZMod n) :
    linkDivergence U x = codiff (Pi.single · 1) 0
      ((fun l ↦ (U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) ∘
        LatticeLink.equivCubicalCell.symm) (vertexEquiv x) := by
  rw [linkDivergence_apply, codiff_zero_apply_equivCubicalCell]

end LatticeGauge.Multiscale
