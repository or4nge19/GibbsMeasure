/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Composition with a measure-preserving measurable equivalence on `Lp`

Composition with a measure-preserving map is a linear isometry `Lp E p ν →ₗᵢ Lp E p μ`
(`MeasureTheory.Lp.compMeasurePreservingₗᵢ`). For a measure-preserving measurable equivalence it
is a linear isometry equivalence, with inverse the composition with the inverse.

## Main definitions

* `MeasureTheory.Lp.compMeasurableEquivₗᵢ f hf : Lp E p ν ≃ₗᵢ[𝕜] Lp E p μ`.

## Searches

Mathlib `d13f23b7`, `MeasureTheory/Function/LpSpace/Basic.lean`: `compMeasurePreserving`,
`compMeasurePreservingₗ`, `compMeasurePreservingₗᵢ`, `compMeasurePreserving_comp`; no equivalence
(`grep ≃ₗᵢ` in `MeasureTheory/Function`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup E] {p : ℝ≥0∞} (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E]

theorem compMeasurePreserving_compMeasurePreserving_symm (f : α ≃ᵐ β)
    (hf : MeasurePreserving f μ ν) (g : Lp E p μ) :
    compMeasurePreserving f hf (compMeasurePreserving f.symm (hf.symm f) g) = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_compMeasurePreserving (compMeasurePreserving f.symm (hf.symm f) g) hf,
    hf.quasiMeasurePreserving.ae_eq_comp (coeFn_compMeasurePreserving g (hf.symm f))]
    with x h₁ h₂
  rw [h₁, h₂, Function.comp_apply, Function.comp_apply, MeasurableEquiv.symm_apply_apply]

variable [Fact (1 ≤ p)]

/-- **Composition with a measure-preserving measurable equivalence** as a linear isometry
equivalence `Lp E p ν ≃ₗᵢ[𝕜] Lp E p μ`, `g ↦ g ∘ f`, with inverse `g ↦ g ∘ f.symm`. -/
noncomputable def compMeasurableEquivₗᵢ (f : α ≃ᵐ β) (hf : MeasurePreserving f μ ν) :
    Lp E p ν ≃ₗᵢ[𝕜] Lp E p μ :=
  LinearIsometryEquiv.ofLinearIsometry (compMeasurePreservingₗᵢ 𝕜 f hf)
    (compMeasurePreservingₗᵢ 𝕜 f.symm (hf.symm f)).toLinearMap
    (LinearMap.ext fun g ↦ compMeasurePreserving_compMeasurePreserving_symm f hf g)
    (LinearMap.ext fun g ↦ compMeasurePreserving_compMeasurePreserving_symm f.symm (hf.symm f) g)

theorem compMeasurableEquivₗᵢ_apply (f : α ≃ᵐ β) (hf : MeasurePreserving f μ ν) (g : Lp E p ν) :
    compMeasurableEquivₗᵢ 𝕜 f hf g = compMeasurePreserving f hf g :=
  rfl

theorem coeFn_compMeasurableEquivₗᵢ (f : α ≃ᵐ β) (hf : MeasurePreserving f μ ν)
    (g : Lp E p ν) : compMeasurableEquivₗᵢ 𝕜 f hf g =ᵐ[μ] g ∘ f :=
  coeFn_compMeasurePreserving g hf

theorem compMeasurableEquivₗᵢ_symm_apply (f : α ≃ᵐ β) (hf : MeasurePreserving f μ ν)
    (g : Lp E p μ) :
    (compMeasurableEquivₗᵢ 𝕜 f hf).symm g = compMeasurePreserving f.symm (hf.symm f) g :=
  rfl

end MeasureTheory.Lp
