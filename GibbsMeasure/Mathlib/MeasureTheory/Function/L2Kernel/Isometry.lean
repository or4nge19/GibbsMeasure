/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.IsometryEquivCongr
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.CompIsometry
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.CompMeasurableEquiv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Antiunitary transport of operator-valued kernels

Measure-preserving changes of variables and antiunitaries of the fibres transport
the almost-everywhere integral formula of an operator on vector-valued L². The
two kernel arguments change independently. No square-integrability assumption on
the kernel is needed, so the formula also applies to heat-regularized local kernels.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace MeasureTheory

variable {X Y X' Y' E F E' F' : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
  {μ : Measure X} {ν : Measure Y} {μ' : Measure X'} {ν' : Measure Y'}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-- The integral formula for a kernel after independent changes of base and fibre
coordinates. Antiunitary conjugation of each kernel value gives a complex-linear map. -/
theorem ae_eq_integral_apply_arrowCongrSL
    {T : Lp E 2 μ →L[ℂ] Lp F 2 ν} {κ : Y × X → E →L[ℂ] F}
    (hT : ∀ ψ, T ψ =ᵐ[ν] fun y ↦ ∫ x, κ (y, x) (ψ x) ∂μ)
    (f : X' ≃ᵐ X) (hf : MeasurePreserving f μ' μ)
    (g : Y' ≃ᵐ Y) (hg : MeasurePreserving g ν' ν)
    (a : E ≃ₗᵢ⋆[ℂ] E') (b : F ≃ₗᵢ⋆[ℂ] F') (φ : Lp E' 2 μ') :
    (((Lp.compMeasurableEquivₗᵢ ℂ f hf).trans (a.compLp 2 μ')).arrowCongrSL
      ((Lp.compMeasurableEquivₗᵢ ℂ g hg).trans (b.compLp 2 ν')) T) φ =ᵐ[ν']
      fun y ↦ ∫ x, (a.arrowCongrSL b (κ (g y, f x))) (φ x) ∂μ' := by
  let bR : F ≃L[ℝ] F' :=
    { toEquiv := b.toEquiv
      map_add' := b.map_add
      map_smul' := fun r x ↦ by
        change b (r • x) = r • b x
        rw [← Complex.coe_smul, map_smulₛₗ]
        change conj (r : ℂ) • b x = r • b x
        rw [Complex.conj_ofReal, Complex.coe_smul]
      continuous_toFun := b.continuous
      continuous_invFun := b.symm.continuous }
  let ψ := ((Lp.compMeasurableEquivₗᵢ ℂ f hf).trans (a.compLp 2 μ')).symm φ
  have hψ : ψ =ᵐ[μ] fun x ↦ a.symm (φ (f.symm x)) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (a.symm.compLp 2 μ' φ) (hf.symm f),
      (hf.symm f).quasiMeasurePreserving.ae_eq_comp (a.symm.coeFn_compLp 2 μ' φ)]
      with x hx hy
    exact hx.trans hy
  filter_upwards [b.coeFn_compLp_compMeasurePreserving 2 ν' hg (T ψ),
    hg.quasiMeasurePreserving.ae_eq_comp (hT ψ)] with y hy hTy
  change (b.compLp 2 ν' (Lp.compMeasurePreserving g hg (T ψ))) y = _
  simp only [Function.comp_apply] at hTy
  rw [hy, hTy]
  change bR (∫ x, κ (g y, x) (ψ x) ∂μ) = _
  rw [← bR.integral_comp_comm]
  change (∫ x, b (κ (g y, x) (ψ x)) ∂μ) = _
  rw [integral_congr_ae (hψ.mono fun x hx ↦ by rw [hx]),
    ← hf.integral_comp' (fun x ↦ b (κ (g y, x) (a.symm (φ (f.symm x)))))]
  simp only [MeasurableEquiv.symm_apply_apply, LinearIsometryEquiv.arrowCongrSL_apply]

end MeasureTheory
