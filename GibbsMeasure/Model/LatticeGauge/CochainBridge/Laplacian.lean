/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Abelian
public import GibbsMeasure.Model.LatticeGauge.Abelian.VectorLaplacian
public import GibbsMeasure.Model.LatticeGauge.Abelian.Landau
public import GibbsMeasure.Model.LatticeGauge.LandauFormula
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.PlaneShift

/-!
# Coordinate vector Laplacians as the cubical Hodge Laplacian

The matrix Weitzenböck operator is the Hodge Laplacian transported through the link-cell
bijection. The averaging term in the Landau matrix formulas is retained explicitly.
-/

@[expose] public section

open CubicalCell CubicalCochain Matrix

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [LinearOrder ι] [Fintype ι]

/-- The directional difference matrix acts as the cubical gradient on that direction. -/
theorem diffMatrix_mulVec_eq_coboundary (e : ι → X) (j : ι) (u : X → ℝ) (x : X) :
    (diffMatrix e j *ᵥ u) x =
      coboundary e 0 (fun c ↦ u c.site) (linkEquiv (x, j)) := by
  rw [diffMatrix_mulVec, coboundary_zero_apply]
  rfl

/-- The transpose gradient matrix is the cubical codifferential on one-cochains. -/
theorem transpose_gradient_mulVec_eq_codiff (e : ι → X) (v : LatticeLink X ι → ℝ) (x : X) :
    ((LinearMap.toMatrix' (gradient e))ᵀ *ᵥ v) x =
      codiff e 0 (v ∘ LatticeLink.equivCubicalCell.symm) (vertexEquiv x) := by
  rw [transpose_toMatrix'_gradient_mulVec]
  exact divergence_eq_codiff e v x

/-- The coordinate Weitzenböck matrix acts as the cubical Hodge Laplacian. -/
theorem vectorLaplacian_mulVec_eq_hodgeLaplacian (e : ι → X)
    (v : LatticeLink X ι → ℝ) (l : LatticeLink X ι) :
    (((LinearMap.toMatrix' (curl e))ᵀ * LinearMap.toMatrix' (curl e) +
      LinearMap.toMatrix' (gradient e) * (LinearMap.toMatrix' (gradient e))ᵀ) *ᵥ v) l =
      hodgeLaplacian (R := ℝ) e 1 (v ∘ LatticeLink.equivCubicalCell.symm)
        l.equivCubicalCell := by
  rw [transpose_curl_mul_add_gradient_mul_transpose, linkDiag_mulVec,
    ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, transpose_toMatrix'_gradient_mulVec,
    divergence_apply, LatticeLink.equivCubicalCell_apply, hodgeLaplacian_one_apply]
  simp only [Function.comp_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [gradient_apply, LatticeLink.target_mk, sub_add_cancel]
  ring

/-- The abstract vector Laplacian matrix formula specializes to Hodge plus averaging. -/
theorem laplacianFormOf_mulVec_eq_hodgeLaplacian {γ : Type*} [Fintype γ]
    (e : ι → X) (Q : Matrix γ (LatticeLink X ι) ℝ) (a : ℝ)
    (v : LatticeLink X ι → ℝ) (l : LatticeLink X ι) :
    (laplacianFormOf (LinearMap.toMatrix' (curl e)) (LinearMap.toMatrix' (gradient e)) Q a
      *ᵥ v) l =
      hodgeLaplacian (R := ℝ) e 1 (v ∘ LatticeLink.equivCubicalCell.symm)
        l.equivCubicalCell + ((a • (Qᵀ * Q)) *ᵥ v) l := by
  rw [laplacianFormOf, add_mulVec, Pi.add_apply, vectorLaplacian_mulVec_eq_hodgeLaplacian]

/-- The torus Landau Laplacian is the cubical Hodge Laplacian plus its averaging term. -/
theorem laplacianForm_mulVec_eq_hodgeLaplacian {L N : ℕ} [NeZero L] [NeZero N]
    (a : ℝ) (v : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    (laplacianForm ι L N a *ᵥ v) l =
      hodgeLaplacian (R := ℝ) (Pi.single · 1) 1
        (v ∘ LatticeLink.equivCubicalCell.symm) l.equivCubicalCell +
      ((a • ((blockAverageMatrix ι L N)ᵀ * blockAverageMatrix ι L N)) *ᵥ v) l := by
  change (laplacianFormOf (LinearMap.toMatrix' (curl (Pi.single · 1)))
    (LinearMap.toMatrix' (gradient (Pi.single · 1))) (blockAverageMatrix ι L N) a *ᵥ v) l = _
  exact laplacianFormOf_mulVec_eq_hodgeLaplacian (Pi.single · 1) _ a v l

end LatticeGauge.Abelian
