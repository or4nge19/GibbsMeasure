/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.CompMeasurableEquiv

/-!
# Integral kernels under measure-preserving changes of variables

If `T : L²(μ) → L²(ν)` has the kernel `k` and `f : X' ≃ᵐ X`, `g : Y' ≃ᵐ Y` are measure-preserving
measurable equivalences, then the conjugate `U_g T U_f⁻¹ : L²(μ') → L²(ν')` by the unitaries
`U_f φ = φ ∘ f` (`Lp.compMeasurableEquivₗᵢ`) has the kernel `(y', x') ↦ k(g y', f x')`
(`MeasureTheory.HasL2Kernel.compMeasurableEquivₗᵢ`).

## Searches

The carrier's `MeasureTheory.HasL2Kernel` (`GibbsMeasure/Mathlib/MeasureTheory/Function/L2Kernel`)
has composition, adjoints and translations of kernels; no change of variables.
-/

@[expose] public section

open Filter

namespace MeasureTheory

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X']
  [MeasurableSpace Y'] {μ : Measure X} {ν : Measure Y} {μ' : Measure X'} {ν' : Measure Y'}

/-- **The kernel of a conjugate by changes of variables**: `U_g T U_f⁻¹` has the kernel
`(y', x') ↦ k(g y', f x')`. -/
theorem HasL2Kernel.compMeasurableEquivₗᵢ {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} {k : Y × X → ℂ}
    (hT : HasL2Kernel T k) (f : X' ≃ᵐ X) (hf : MeasurePreserving f μ' μ) (g : Y' ≃ᵐ Y)
    (hg : MeasurePreserving g ν' ν) :
    HasL2Kernel (((Lp.compMeasurableEquivₗᵢ ℂ g hg : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν') :
        Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν') ∘L T ∘L
      (((Lp.compMeasurableEquivₗᵢ ℂ f hf).symm : Lp ℂ 2 μ' ≃ₗᵢ[ℂ] Lp ℂ 2 μ) :
        Lp ℂ 2 μ' →L[ℂ] Lp ℂ 2 μ))
      fun p ↦ k (g p.1, f p.2) := fun φ ↦ by
  set ψ := (Lp.compMeasurableEquivₗᵢ ℂ f hf).symm φ
  have hψ : (ψ : X → ℂ) =ᵐ[μ] φ ∘ f.symm := Lp.coeFn_compMeasurePreserving φ (hf.symm f)
  filter_upwards [Lp.coeFn_compMeasurableEquivₗᵢ ℂ g hg (T ψ),
    hg.quasiMeasurePreserving.ae_eq_comp (hT ψ)] with y h1 h2
  change (Lp.compMeasurableEquivₗᵢ ℂ g hg (T ψ) : Y' → ℂ) y = _
  rw [h1, h2, Function.comp_apply, integral_congr_ae (hψ.mono fun x hx ↦ by
    rw [hx]), ← hf.integral_comp' fun x ↦ k (g y, x) * ((φ : X' → ℂ) ∘ f.symm) x]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]

end MeasureTheory
