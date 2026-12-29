/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLog
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.LieAlgebra
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Covariant differences on the complex Lie algebra of a closed unitary subgroup

Reconstruction in an orthonormal self-adjoint basis intertwines the existing covariant
matrix with the native covariant cochain difference (`covariantDiffC` in gauge notation).
Both the difference and its adjoint preserve fields valued
in the native `Unitary.complexLieAlgebra`, for every closed subgroup and finite additive
site group. The corresponding native submodule is invariant under the covariant Laplacian.

The contour averaging operator and its Landau correction still require their own
subgroup-preservation identification (REG-X, rs55 fix 2); it is not asserted here.
-/

@[expose] public section

open Finset Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge.Multiscale

variable {X ι κ A : Type*} [Fintype X] [DecidableEq X]
  [Fintype ι] [Fintype κ] [DecidableEq κ] [CStarAlgebra A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)

omit [Fintype ι] in
/-- Reconstruction identifies the covariant difference matrix with the native algebra-valued
covariant cochain difference, on every finite additive site type. -/
theorem sum_smul_covariantDiffMatrix [Add X] (e : ι → X)
    (U : LatticeLink X ι → unitary A) (v : X × κ → ℂ) (x : X) (μ : ι) :
    ∑ i, (covariantDiffMatrix e (fun _ _ ↦ True)
      (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ v) ((x, μ), i) • (b i : A) =
      CubicalCochain.covariantFwdDiff (e μ)
        (fun y ↦ (Unitary.conjStarAlgAut ℂ A (U ⟨y, μ⟩)).toAlgEquiv.toLinearEquiv)
        (fun z ↦ ∑ i, v (z, i) • (b i : A)) x := by
  rw [CubicalCochain.covariantFwdDiff_apply]
  simp only [covariantDiffMatrix_mulVec, ite_true, PiLp.sub_apply, sub_smul,
    sum_sub_distrib, Function.comp_apply]
  rw [selfAdjoint.sum_smul_adjointColour b hτ hb]
  rfl

omit [Fintype ι] in
/-- The covariant difference preserves the complexified Lie algebra, without a choice of
basis of that Lie algebra or a restriction to the full unitary group. -/
theorem sum_smul_covariantDiffMatrix_mem_complexLieAlgebra [Add X]
    (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (e : ι → X) (U : LatticeLink X ι → unitary A) (hU : ∀ l, U l ∈ G)
    (v : X × κ → ℂ)
    (hv : ∀ x, (∑ i, v (x, i) • (b i : A)) ∈ Unitary.complexLieAlgebra G hG)
    (x : X) (μ : ι) :
    (∑ i, (covariantDiffMatrix e (fun _ _ ↦ True)
      (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ v) ((x, μ), i) • (b i : A)) ∈
        Unitary.complexLieAlgebra G hG := by
  rw [sum_smul_covariantDiffMatrix b τ hτ hb, CubicalCochain.covariantFwdDiff_apply]
  exact (Unitary.complexLieAlgebra G hG).sub_mem
    (Unitary.mul_mul_star_mem_complexLieAlgebra (hU ⟨x, μ⟩) (hv _)) (hv _)

variable [AddCommGroup X]

/-- The adjoint difference preserves fields in the same native complex Lie algebra.
The incoming transport is conjugation by the inverse group element. -/
theorem sum_smul_conjTranspose_covariantDiffMatrix_mem_complexLieAlgebra
    (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (e : ι → X) (U : LatticeLink X ι → unitary A) (hU : ∀ l, U l ∈ G)
    (v : (X × ι) × κ → ℂ)
    (hv : ∀ x μ, (∑ i, v ((x, μ), i) • (b i : A)) ∈
      Unitary.complexLieAlgebra G hG) (x : X) :
    (∑ i, ((covariantDiffMatrix e (fun _ _ ↦ True)
      (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ v) (x, i) • (b i : A)) ∈
        Unitary.complexLieAlgebra G hG := by
  let r : EuclideanSpace ℂ κ →ₗ[ℂ] A :=
    ∑ i, (EuclideanSpace.projₗ i).smulRight (b i : A)
  have hr (w : EuclideanSpace ℂ κ) : r w = ∑ i, w i • (b i : A) := by
    simp [r]
  change (∑ i, (euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True)
    (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ v) x) i • (b i : A)) ∈ _
  rw [← hr (euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True)
    (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ v) x)]
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mulVec, map_sum]
  apply (Unitary.complexLieAlgebra G hG).sum_mem
  intro μ _
  rw [map_sub, hr, hr, Function.comp_apply, selfAdjoint.star_adjointColour,
    selfAdjoint.sum_smul_adjointColour b hτ hb]
  exact (Unitary.complexLieAlgebra G hG).sub_mem
    (Unitary.mul_mul_star_mem_complexLieAlgebra (G.inv_mem (hU _)) (hv _ μ)) (hv _ μ)

/-- The actual coordinate fields valued in a subgroup's complex Lie algebra form a native
invariant submodule of the covariant Laplacian, and of its nonsingular inverse. -/
theorem covariantLaplacian_mem_invtSubmodule_complexLieAlgebra
    (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (e : ι → X) (U : LatticeLink X ι → unitary A) (hU : ∀ l, U l ∈ G) :
    let r : (X × κ → ℂ) →ₗ[ℂ] (X → A) := LinearMap.pi fun x ↦
      ∑ i, (LinearMap.proj (x, i)).smulRight (b i : A)
    let V := (Submodule.pi Set.univ
      (fun _ : X ↦ (Unitary.complexLieAlgebra G hG).toSubmodule)).comap r
    let D := covariantDiffMatrix e (fun _ _ ↦ True)
      (selfAdjoint.adjointColour b τ hτ hb ∘ U)
    V ∈ Module.End.invtSubmodule (Dᴴ * D).mulVecLin ∧
      V ∈ Module.End.invtSubmodule ((Dᴴ * D)⁻¹).mulVecLin := by
  dsimp only
  let r : (X × κ → ℂ) →ₗ[ℂ] (X → A) := LinearMap.pi fun x ↦
    ∑ i, (LinearMap.proj (x, i)).smulRight (b i : A)
  let V := (Submodule.pi Set.univ
    (fun _ : X ↦ (Unitary.complexLieAlgebra G hG).toSubmodule)).comap r
  let D := covariantDiffMatrix e (fun _ _ ↦ True)
    (selfAdjoint.adjointColour b τ hτ hb ∘ U)
  have hmem (v : X × κ → ℂ) : v ∈ V ↔
      ∀ x, (∑ i, v (x, i) • (b i : A)) ∈ Unitary.complexLieAlgebra G hG := by
    simp [V, r, Submodule.mem_pi]
  have hV : V ∈ Module.End.invtSubmodule (Dᴴ * D).mulVecLin := by
    intro v hv
    apply (hmem _).2
    intro x
    change (∑ i, ((Dᴴ * D) *ᵥ v) (x, i) • (b i : A)) ∈ _
    rw [← mulVec_mulVec]
    exact sum_smul_conjTranspose_covariantDiffMatrix_mem_complexLieAlgebra b τ hτ hb
      G hG e U hU (D *ᵥ v)
      (sum_smul_covariantDiffMatrix_mem_complexLieAlgebra b τ hτ hb G hG e U hU v
        ((hmem v).1 hv)) x
  exact ⟨hV, Matrix.inv_mem_invtSubmodule (Dᴴ * D) V hV⟩

end LatticeGauge.Multiscale
