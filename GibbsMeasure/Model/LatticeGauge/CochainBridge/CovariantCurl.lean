/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.CovariantAdjoint
public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl

/-!
# The covariant exterior curl and its adjoint as cubical operators

The J9 exterior curl is the degree-one covariant coboundary. Its incoming adjoint is the
covariant codifferential, and their composition carries the model's inverse-cube spacing. The
background takes values in any group acting by left multiplication (unitary or units), transported
by Mathlib's conjugation action (`ConjAct.smulOneHom`).
The linearised holonomy curl and staple linearisation have additional curvature terms.
-/

@[expose] public section

open CubicalCell CubicalCochain Finset

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [CStarAlgebra A]
  {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]

omit [Fintype ι] in
/-- The covariant square curl on an increasingly oriented plaquette is `d¹`. -/
theorem covariantSquareCurl_eq_covariantCoboundary (e : ι → X)
    (W : LatticeLink X ι → Γ) (h : LatticeLink X ι → A) (x : X)
    {i j : ι} (hij : i < j) :
    covariantSquareCurl e W h x i j = covariantCoboundary e
      (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1
      (linkCochainEquiv ℂ A h) (plaquetteEquiv (x, ⟨(i, j), hij⟩)) := by
  rw [covariantCoboundary_one_apply _ _ hij]
  simp only [linkCochainEquiv, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]
  exact covariantSquareCurl_apply_smul e W h x i j

omit [Fintype ι] in
/-- The exterior curl on a plaquette is the transported covariant coboundary. -/
theorem covariantExtCurl_eq_covariantCoboundary (e : ι → X)
    (W : LatticeLink X ι → Γ) (h : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    covariantExtCurl e W h p = covariantCoboundary e
      (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1
      (linkCochainEquiv ℂ A h) p.equivCubicalCell :=
  rfl

/-- The exterior curl's incoming adjoint is the transported covariant codifferential. -/
theorem covariantCurlAdjoint_eq_covariantCodiff (e : ι → X)
    (W : LatticeLink X ι → Γ) (F : LatticePlaquette X ι → A)
    (l : LatticeLink X ι) :
    covariantCurlAdjoint e W F l = covariantCodiff e
      (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1
      (plaquetteCochainEquiv ℂ A F) l.equivCubicalCell := rfl

/-- Bałaban's normalised exterior curl-curl is `ξ⁻³ δ¹ d¹`. -/
theorem curlAdjointCurl_eq_covariantCodiff_covariantCoboundary (e : ι → X)
    (W : LatticeLink X ι → Γ) (ξ : ℝ) (h : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    curlAdjointCurl e W ξ h l = (ξ ^ 3)⁻¹ • covariantCodiff e
      (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1
      (covariantCoboundary e
        (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1
        (linkCochainEquiv ℂ A h)) l.equivCubicalCell := by
  simp only [curlAdjointCurl, covariantCurlAdjoint, covariantExtCurl,
    LinearMap.comp_apply, LinearEquiv.coe_coe, CubicalCochain.covariantCodiffₗ_apply,
    CubicalCochain.covariantCoboundaryₗ_apply, LinearEquiv.apply_symm_apply]
  rfl

end LatticeGauge
