/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisFold
public import GibbsMeasure.Model.ChamberDirac.ChamberChainTranslate
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CollarTranslate
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferRelabel

/-!
# The sheared site-plane slab

The closing slab of a twisted torus along `e₁` (the slab of `D(a, 2a, c)` ending at the closing
vector `a e₋`) has the step `t e₁ + d`, `d` of height `0` (`d = -a e₂`). Its symmetric slab
integrand (`axisShearIntegrand`), with unimodular weights `ε` on its upper crossing modes (the
closing gauge of the chain, `ε = 1` without twist), is the standard one (`axisSymIntegrand`) read
through the translation of its upper collar and of its upper crossing modes by `d`, with the mode
signs and the weights `ε` on the output: `𝔖_shear[G] = M_s V_A 𝔖[G]` (`axisShearOp`,
`transferOp_axisShearIntegrand`), hence
`𝔖_shear[G]⋆ 𝔖_shear[G] = 𝔖[G]⋆ 𝔖[G]` (`adjoint_comp_axisShearOp`): the sheared slab has the
fold of the straight slab ([LP1] `eq:slab-operator-rules`, the translation rule; the input of the
second line of `prop:slab-fold-holder`).

The Fock matrix (`axisShearFock`) takes a Grassmann insertion `x` of the open slab and the
integrand and the operator a Grassmann insertion `G`, measurable and dominated coefficientwise by
a slab Gaussian in the operator rules. A real observable `Y` is the scalar insertion
`algebraMap ∘ Y` (`axisShearIntegrand_algebraMap`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2–4.3,
  `eq:slab-operator-rules`, `prop:slab-fold-holder`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht : 0 < t) {d : PlaneCylinder S} (hd : planeHeight hS d = 0)

/-- The translation of the crossing modes of a site plane by `d`. -/
noncomputable abbrev axisModeShift : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ≃
    chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 :=
  chainModeTranslate (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) hd 0

omit [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)] in
/-- **The crossing weights of a site plane are invariant under the translation of the modes.** -/
theorem siteCrossRoot_modeRelabel
    (q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2) :
    siteCrossRoot hS w ρ M (modeRelabel (axisModeShift hS hd) q) = siteCrossRoot hS w ρ M q := by
  unfold siteCrossRoot
  rw [slabCross_level_modeRelabel hd axisNormal_dvd_two (planeHeight_planeCylinderHom hS)
    QuotientAddGroup.mk_surjective (signedPerm_planeRefl axisNormal_dvd_two hS) ⟨0, map_zero _⟩
    (planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS) spinMatrix_pauliFrame_axisNormal w ρ M
    1 0 q]

omit [DecidableEq (PlaneCylinder S)]
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)] in
include hd in
theorem planeHeight_axisStep_add (t : ℤ) :
    planeHeight hS (axisStep (S := S) t) + 0 = planeHeight hS (axisStep t + d) + 0 := by
  rw [map_add, hd]
  omega

/-- **The symmetric slab Fock matrix of the sheared slab** of step `t e₁ + d`, with the
unimodular weights `ε` of its upper crossing modes and the Grassmann insertion `x` of the open
slab. -/
noncomputable def axisShearFock (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
    Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2))
      (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) ℂ :=
  fockWeight (siteCrossSign hS w ρ M) *
    slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
      (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 1 r τ' D) 0
      (planeHeight hS (axisStep (S := S) t) + 0)) x (axisStep t + d)
      (planeHeight_axisStep_add hS hd t) (axisStep_gap hS ht) *
    fockWeight (siteCrossRoot hS w ρ M) * fockWeight fun q ↦ (ε q : ℂ)

/-- **A scalar insertion factors out of the sheared slab Fock matrix.** -/
theorem axisShearFock_algebraMap (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) (c : ℂ) :
    axisShearFock hS hfin r w ρ M ht hd τ' ε D (algebraMap ℂ _ c) =
      c • axisShearFock hS hfin r w ρ M ht hd τ' ε D 1 := by
  rw [axisShearFock, axisShearFock, slabFock_algebraMap, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul]

omit [DecidableEq (PlaneCylinder S)] in
theorem fockWeight_mul_mul_fockWeight_apply {K : Type*} [LinearOrder K] [Fintype K]
    (β : K ×ₗ Fin 2 → ℂ) (B : Matrix (Finset (K ×ₗ Fin 2)) (Finset (K ×ₗ Fin 2)) ℂ)
    (α : K ×ₗ Fin 2 → ℂ) (I I' : Finset (K ×ₗ Fin 2)) :
    (fockWeight β * B * fockWeight α) I I' = (∏ q ∈ I, β q) * B I I' * ∏ q ∈ I', α q := by
  simp [fockWeight, Matrix.mul_diagonal, Matrix.diagonal_mul]

omit [DecidableEq (PlaneCylinder S)] in
theorem mul_fockWeight_apply {K K' : Type*} [LinearOrder K'] [Fintype K']
    (B : Matrix K (Finset (K' ×ₗ Fin 2)) ℂ) (α : K' ×ₗ Fin 2 → ℂ) (I : K)
    (I' : Finset (K' ×ₗ Fin 2)) : (B * fockWeight α) I I' = B I I' * ∏ q ∈ I', α q := by
  simp [fockWeight, Matrix.mul_diagonal]

/-- **The sheared slab Fock matrix is the standard one with translated, signed and weighted
columns.** -/
theorem axisShearFock_apply (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (I I' : Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) :
    axisShearFock hS hfin r w ρ M ht hd τ' ε D x I I' =
      ((relabelSign ℂ (axisModeShift hS hd) I' : ℤ) : ℂ) * (∏ q ∈ I', (ε q : ℂ)) *
        axisSymFock hS hfin r w ρ M ht τ' D x I
          (I'.map (modeRelabel (axisModeShift hS hd)).toEmbedding) := by
  rw [axisShearFock, mul_fockWeight_apply, axisSymFock, fockWeight_mul_mul_fockWeight_apply,
    fockWeight_mul_mul_fockWeight_apply, slabFock_add_step hd _ _ (axisStep t) rfl, Finset.prod_map]
  simp only [Equiv.coe_toEmbedding, siteCrossRoot_modeRelabel hS w ρ M hd]
  ring

/-- **The relabeling of the Fock index of a site plane** by the translation of the modes. -/
noncomputable abbrev axisFockShift :
    (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) ≃
    (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :=
  Equiv.sigmaCongrRight fun _ ↦ Equiv.finsetCongr (modeRelabel (axisModeShift hS hd))

/-- **The symmetric slab integrand of the sheared slab** of step `t e₁ + d`, with the
unimodular weights `ε` of its upper crossing modes. -/
noncomputable def axisShearIntegrand (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) :
    Matrix (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
        ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))
      (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
        ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) ℂ :=
  (Matrix.sigmaBlock (Φ := fun c : Unit ↦ Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) c) ×ₗ Fin 2)) () ()
    (((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
      (axisStep t + d) 0 D : ℝ) : ℂ) • axisShearFock hS hfin r w ρ M ht hd τ' ε D (G D)))ᵀ

/-- **A real scalar observable factors out of the sheared slab integrand.** -/
theorem axisShearIntegrand_algebraMap (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ℝ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) :
    axisShearIntegrand hS hfin r w ρ M ht hd τ' ε (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) D =
      (((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
        (axisStep t + d) 0 D * Y D : ℝ) : ℂ) •
        Matrix.sigmaBlock (Φ := fun c : Unit ↦ Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) c) ×ₗ Fin 2)) () ()
          (axisShearFock hS hfin r w ρ M ht hd τ' ε D 1))ᵀ := by
  rw [axisShearIntegrand, axisShearFock_algebraMap, smul_smul, Matrix.sigmaBlock_smul,
    Complex.ofReal_mul]

/-- **The sheared slab integrand is the standard one with the translated, signed and weighted
upper modes.** -/
theorem axisShearIntegrand_apply (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (I' I : Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :
    axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G D I' I =
      ((relabelSign ℂ (axisModeShift hS hd) I'.2 : ℤ) : ℂ) * (∏ q ∈ I'.2, (ε q : ℂ)) *
        axisSymIntegrand hS hfin r w ρ M ht τ' G D (axisFockShift hS hd I') I := by
  obtain ⟨⟨⟩, I'⟩ := I'
  obtain ⟨⟨⟩, I⟩ := I
  rw [axisSymIntegrand_apply]
  simp only [axisShearIntegrand, transpose_apply, sigmaBlock_apply_mk, Matrix.smul_apply,
    smul_eq_mul]
  rw [show axisFockShift hS hd ⟨(), I'⟩ =
      ⟨(), I'.map (modeRelabel (axisModeShift hS hd)).toEmbedding⟩ from rfl,
    axisShearFock_apply hS hfin r w ρ M ht hd,
    slabWeight_add_step hd r (fun _ ↦ 1 / 4) (fun _ ↦ rfl) (axisStep t) 0 D]
  ring

/-- **The kernel of the sheared slab** is the kernel of the standard slab read through the
translation of the upper collar and of the upper modes, with the mode signs and weights. -/
theorem sigmaSlabKernel_axisShearIntegrand (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (x : SigmaCollarVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      (fun _ : Unit ↦ (0 : ℤ)))
    (y : InteriorCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (x' : SigmaCollarVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      (fun _ : Unit ↦ (0 : ℤ)))
    (I' I : Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :
    sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
        (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t + d) () ()
        (axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G) x y x' I' I =
      ((relabelSign ℂ (axisModeShift hS hd) I'.2 : ℤ) : ℂ) * (∏ q ∈ I'.2, (ε q : ℂ)) *
        sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
          (axisSymIntegrand hS hfin r w ρ M ht τ' G) x y
          ⟨x'.1, collarTranslate (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 hd ℝ ℤ 1
            0 x'.2⟩ (axisFockShift hS hd I') I := by
  obtain ⟨⟨⟩, x⟩ := x
  obtain ⟨⟨⟩, x'⟩ := x'
  rw [sigmaSlabKernel_add_step hd, sigmaSlabKernel_mk, sigmaSlabKernel_mk]
  exact axisShearIntegrand_apply hS hfin r w ρ M ht hd τ' ε G _ I' I

variable [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]

/-- The mirror relabeling of the sheared slab: the collar translated by `-d`, the modes by `d`. -/
noncomputable abbrev axisShearRelabel :=
  sigmaMirrorEquiv (ofs := fun _ : Unit ↦ (0 : ℤ))
    (fun _ ↦ collarTranslate (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 hd ℝ ℤ 1 0)
    (axisFockShift hS hd)

/-- The mode signs and weights of the sheared slab, on the mirror space. -/
noncomputable abbrev axisShearSign
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (p : SigmaCollarVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      (fun _ : Unit ↦ (0 : ℤ)) × (Σ _ : Unit,
      Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
        ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))) : ℂ :=
  ((relabelSign ℂ (axisModeShift hS hd) p.2.2 : ℤ) : ℂ) * ∏ q ∈ p.2.2, (ε q : ℂ)

omit [DecidableEq (PlaneCylinder S)]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] in
theorem norm_axisShearSign
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle) (p) :
    ‖axisShearSign hS hfin hd ε p‖ = 1 := by
  rw [axisShearSign, norm_mul, norm_prod]
  rcases Int.units_eq_one_or (relabelSign ℂ (axisModeShift hS hd) p.2.2) with h | h <;>
    simp [h]

omit [DecidableEq (PlaneCylinder S)]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)] in
theorem measurable_axisShearSign
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle) :
    Measurable (axisShearSign hS hfin hd ε) := by
  have : Countable (PlaneCylinder S) := Quotient.countable
  have : ∀ k, Countable (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k) :=
    fun _ ↦ Subtype.countable
  have : Countable (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0) :=
    Countable.of_equiv _ toLex
  have : Countable (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2) :=
    Countable.of_equiv _ toLex
  exact (measurable_of_countable fun J : (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) ↦
      ((relabelSign ℂ (axisModeShift hS hd) J.2 : ℤ) : ℂ) * ∏ q ∈ J.2, (ε q : ℂ)).comp
        measurable_snd

/-- **The slab operator of the sheared slab** of step `t e₁ + d`, with the weights `ε` of its
upper crossing modes and the Grassmann insertion `G`. -/
noncomputable def axisShearOp (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
    Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
      (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) (Measure.count : Measure ℤ)).prod
          (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
            (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))) :=
  transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (boxReal r 0) Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
      (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) Measure.count)
      (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t + d) () ()
        (axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G))

/-- **The translation rule for the sheared slab** ([LP1] `eq:slab-operator-rules`):
`𝔖_shear[G] = M_s V_A 𝔖[G]`, `A` the translation of the upper collar and modes, `s` the mode
signs and weights. -/
theorem transferOp_axisShearIntegrand (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D) :
    axisShearOp hS hfin r w ρ M ht hd τ' ε G =
      (Lp.unitMulₗᵢ (axisShearSign hS hfin hd ε) (measurable_axisShearSign hS hfin hd ε)
          (norm_axisShearSign hS hfin hd ε)).toContinuousLinearMap ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ (axisShearRelabel hS hfin hd)
          (measurePreserving_sigmaMirrorEquiv (boxReal r 0) Measure.count
            (fun _ ↦ measurePreserving_collarTranslate hd _ _ _) _)).toContinuousLinearMap ∘L
        axisSlabOp hS hfin r w ρ M ht τ' G := by
  have hrel : ∀ x y x' I' I, sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t + d) () ()
        (axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G) x y x' I' I =
      axisShearSign hS hfin hd ε (x', I') *
        sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
          (axisSymIntegrand hS hfin r w ρ M ht τ' G) x y
          (axisShearRelabel hS hfin hd (x', I')).1 (axisShearRelabel hS hfin hd (x', I')).2 I :=
    fun x y x' I' I ↦ by
      rw [sigmaMirrorEquiv_apply]
      exact sigmaSlabKernel_axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G x y x' I' I
  have hg := measurable_sigmaSlabKernel (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
    (measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ' hGm)
  have h2 := (lintegral_transferAbsKernel_sigmaSlabKernel_sq (μ₁ := boxReal r 0)
    (μ₂ := Measure.count) (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
      (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
        Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
      (axisSymIntegrand hS hfin r w ρ M ht τ' G)).trans_ne
        (lintegral_axisSymIntegrand_sq_ne_top hS hfin r w ρ M ht hr ht1 τ' hκ hCG hG)
  unfold axisShearOp
  exact transferOp_eq_unitMul_comp (axisShearRelabel hS hfin hd)
    (measurePreserving_sigmaMirrorEquiv (boxReal r 0) Measure.count
      (fun _ ↦ measurePreserving_collarTranslate hd _ _ _) _) (axisShearSign hS hfin hd ε)
    (measurable_axisShearSign hS hfin hd ε) (norm_axisShearSign hS hfin hd ε) hrel hg h2

/-- **The sheared slab has the fold of the straight slab**: `𝔖_shear[G]⋆ 𝔖_shear[G] =
𝔖[G]⋆ 𝔖[G]`, so `tr ((𝔖_shear⋆ 𝔖_shear)^N) = ‖𝔖[G]‖_{2N}^{2N}` ([LP1] `prop:slab-fold-holder`, the
closing slab of the twisted torus). -/
theorem adjoint_comp_axisShearOp (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D) :
    ContinuousLinearMap.adjoint (axisShearOp hS hfin r w ρ M ht hd τ' ε G) *
        axisShearOp hS hfin r w ρ M ht hd τ' ε G =
      ContinuousLinearMap.adjoint (axisSlabOp hS hfin r w ρ M ht τ' G) *
        axisSlabOp hS hfin r w ρ M ht τ' G := by
  have hrel : ∀ x y x' I' I, sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t + d) () ()
        (axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G) x y x' I' I =
      axisShearSign hS hfin hd ε (x', I') *
        sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
          (axisSymIntegrand hS hfin r w ρ M ht τ' G) x y
          (axisShearRelabel hS hfin hd (x', I')).1 (axisShearRelabel hS hfin hd (x', I')).2 I :=
    fun x y x' I' I ↦ by
      rw [sigmaMirrorEquiv_apply]
      exact sigmaSlabKernel_axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G x y x' I' I
  have hg := measurable_sigmaSlabKernel (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
    (measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ' hGm)
  have h2 := (lintegral_transferAbsKernel_sigmaSlabKernel_sq (μ₁ := boxReal r 0)
    (μ₂ := Measure.count) (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
      (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
        Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
      (axisSymIntegrand hS hfin r w ρ M ht τ' G)).trans_ne
        (lintegral_axisSymIntegrand_sq_ne_top hS hfin r w ρ M ht hr ht1 τ' hκ hCG hG)
  unfold axisShearOp
  exact adjoint_comp_transferOp_eq_of_relabel (axisShearRelabel hS hfin hd)
    (measurePreserving_sigmaMirrorEquiv (boxReal r 0) Measure.count
      (fun _ ↦ measurePreserving_collarTranslate hd _ _ _) _) (axisShearSign hS hfin hd ε)
    (measurable_axisShearSign hS hfin hd ε) (norm_axisShearSign hS hfin hd ε) hrel hg h2

omit [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] in
/-- **The sheared slab integrand assembled from the collars is measurable.** -/
theorem measurable_axisShearIntegrand_slabAssemble
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    (I I' : Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :
    Measurable fun q : (CollarCellVar (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 × InteriorCellVar (fun i ↦ planeCylinderHom S
        (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 (planeHeight hS (axisStep (S := S) t) + 0)) ×
          CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 ↦
      axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G (slabAssemble (fun i ↦ planeCylinderHom S
        (Pi.single i 1)) hfin 1 (axisStep t + d) 0 0 (planeHeight hS (axisStep (S := S) t) + 0)
          q.1.1 q.1.2 q.2) I I' := by
  have h := (measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ' hGm
    (axisFockShift hS hd I) I').comp (measurable_fst.prodMk
      ((collarTranslate (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 hd ℝ ℤ 1
        0).measurable.comp measurable_snd))
  have key : (fun q : (CollarCellVar (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 × InteriorCellVar (fun i ↦ planeCylinderHom S
        (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 (planeHeight hS (axisStep (S := S) t) + 0)) ×
          CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 ↦
      axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G (slabAssemble (fun i ↦ planeCylinderHom S
        (Pi.single i 1)) hfin 1 (axisStep t + d) 0 0 (planeHeight hS (axisStep (S := S) t) + 0)
          q.1.1 q.1.2 q.2) I I') = fun q ↦
      ((relabelSign ℂ (axisModeShift hS hd) I.2 : ℤ) : ℂ) * (∏ q ∈ I.2, (ε q : ℂ)) *
        axisSymIntegrand hS hfin r w ρ M ht τ'
          G (slabAssemble (fun i ↦ planeCylinderHom S
          (Pi.single i 1)) hfin 1 (axisStep t) 0 0 (planeHeight hS (axisStep (S := S) t) + 0)
            q.1.1 q.1.2 (collarTranslate (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 hd
              ℝ ℤ 1 0 q.2)) (axisFockShift hS hd I) I' := funext fun q ↦ by
    rw [slabAssemble_add_step hd, axisShearIntegrand_apply hS hfin r w ρ M ht hd τ' ε G]
  rw [key]
  exact h.const_mul _

/-- **The sheared slab kernel is square integrable**: it is the standard one read through the
measure-preserving translation of the upper collar and the relabeling of the upper modes, with
unimodular weights. -/
theorem lintegral_axisShearIntegrand_sq_ne_top (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (ε : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D) :
    ∫⁻ p, (∫⁻ z, ‖axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G
        (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t + d)
          ((fun _ : Unit ↦ (0 : ℤ)) ()) ((fun _ : Unit ↦ (0 : ℤ)) ())
          (planeHeight hS (axisStep (S := S) t) + 0) p.2.1 z p.1.1) p.1.2 p.2.2‖ₑ
        ∂(interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())
            (planeHeight hS (axisStep (S := S) t) + 0))) ^ 2
      ∂(((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod
          (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
            (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))).prod
        ((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod Measure.count)) ≠ ⊤ := by
  have : Countable (PlaneCylinder S) := Quotient.countable
  have : ∀ k, Countable (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k) :=
    fun _ ↦ Subtype.countable
  have : Countable (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0) :=
    Countable.of_equiv _ toLex
  have : Countable (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2) :=
    Countable.of_equiv _ toLex
  set Φ := ((collarTranslate (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 hd ℝ ℤ 1
    ((fun _ : Unit ↦ (0 : ℤ)) ())).prodCongr
      (MeasurableEquiv.ofCountable (axisFockShift hS hd))).prodCongr
      (MeasurableEquiv.refl ((CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
        ℝ ℤ 1 ((fun _ : Unit ↦ (0 : ℤ)) ())) × (Σ _ : Unit, Finset (chainMode (planeHeight hS)
          axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))) with hΦdef
  have hΦ : MeasurePreserving Φ
      (((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod Measure.count).prod
        ((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod Measure.count))
      (((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod Measure.count).prod
        ((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod Measure.count)) :=
    ((measurePreserving_collarTranslate hd _ _ _).prod
      (MeasurableEquiv.measurePreserving_count _)).prod (MeasurePreserving.id _)
  set F : ((CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 ((fun _ : Unit ↦ (0 : ℤ)) ())) × (Σ _ : Unit, Finset (chainMode (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))) ×
      ((CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 ((fun _ : Unit ↦ (0 : ℤ)) ())) × (Σ _ : Unit, Finset (chainMode (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))) → ENNReal :=
    fun p ↦ (∫⁻ z, ‖axisSymIntegrand hS hfin r w ρ M ht τ' G
        (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t)
          ((fun _ : Unit ↦ (0 : ℤ)) ()) ((fun _ : Unit ↦ (0 : ℤ)) ())
          (planeHeight hS (axisStep (S := S) t) + 0) p.2.1 z p.1.1) p.1.2 p.2.2‖ₑ
        ∂(interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())
            (planeHeight hS (axisStep (S := S) t) + 0))) ^ 2 with hF
  have hpt : ∀ p : ((CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 ((fun _ : Unit ↦ (0 : ℤ)) ())) × (Σ _ : Unit, Finset (chainMode (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))) ×
      ((CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 ((fun _ : Unit ↦ (0 : ℤ)) ())) × (Σ _ : Unit, Finset (chainMode (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))),
      (∫⁻ z, ‖axisShearIntegrand hS hfin r w ρ M ht hd τ' ε G
        (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t + d)
          ((fun _ : Unit ↦ (0 : ℤ)) ()) ((fun _ : Unit ↦ (0 : ℤ)) ())
          (planeHeight hS (axisStep (S := S) t) + 0) p.2.1 z p.1.1) p.1.2 p.2.2‖ₑ
        ∂(interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())
            (planeHeight hS (axisStep (S := S) t) + 0))) ^ 2 =
      F (Φ p) := fun p ↦ by
    refine congrArg (· ^ 2) (lintegral_congr fun z ↦ ?_)
    have h1 : ‖((relabelSign ℂ (axisModeShift hS hd) p.1.2.2 : ℤ) : ℂ) *
        ∏ q ∈ p.1.2.2, (ε q : ℂ)‖ = 1 := by
      rw [norm_mul, norm_prod]
      rcases Int.units_eq_one_or (relabelSign ℂ (axisModeShift hS hd) p.1.2.2) with h | h <;>
        simp [h]
    rw [slabAssemble_add_step hd, axisShearIntegrand_apply hS hfin r w ρ M ht hd τ' ε G,
      enorm_mul, ← ofReal_norm (((relabelSign ℂ (axisModeShift hS hd) p.1.2.2 : ℤ) : ℂ) *
        ∏ q ∈ p.1.2.2, (ε q : ℂ)), h1, ENNReal.ofReal_one, one_mul]
    rfl
  rw [lintegral_congr hpt, hΦ.lintegral_comp_emb Φ.measurableEmbedding F]
  exact lintegral_axisSymIntegrand_sq_ne_top hS hfin r w ρ M ht hr ht1 τ' hκ hCG hG

end AbelianGauge
