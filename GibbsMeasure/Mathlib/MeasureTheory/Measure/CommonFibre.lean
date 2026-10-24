/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Constrained integrals: push-forward equivalence and common-fibre kernels

A constraint `δ(M(x) - y)` of Bałaban's renormalisation operations (CMP 119 (1988) 243, (2.21);
review E8, the paper is not on disk) is a kernel, not a density. Two measure-theoretic facts
decide when its fibres are usable (research note RS5 §2, `kernels.md` §4).

* **Push-forward equivalence** (RS5 (2.2)): if `M_* μ = c ν` with `0 < c < ∞` and the weight
  `w` is a.e. nonzero, then `η = M_*(w μ)` has the same null sets as `ν`
  (`map_withDensity_absolutelyContinuous`, `absolutelyContinuous_map_withDensity`). This is an
  almost-everywhere statement: it says nothing about a given fibre.
* **Common-fibre kernels** (RS5 `kernels.md` Theorem 4.2): if `Θ : Y × F → X` is measurable,
  `M (Θ (y, ξ)) = y` and `μ = Θ_*(ν ⊗ λ)`, then `K y = λ.map (Θ (y, ·))` (`fibreKernel`) is a
  kernel with mass `λ(F)` on **every** fibre `M⁻¹{y}` (`fibreKernel_apply_univ`,
  `fibreKernel_apply_preimage_singleton`), and integrals against `μ` are iterated integrals over
  the common skeleton `(F, λ)` (`lintegral_eq_lintegral_fibreKernel`). A fixed cutoff `S ⊆ F`
  replaces `λ` by `λ|_S`, a fixed skeleton in the sense of the positivity dichotomy
  (`MeasureTheory.Measure.sum_withDensity_apply_univ_pos_or_forall_eq_zero`).
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Push-forward equivalence -/

/-- **The weighted push-forward is absolutely continuous** with respect to `ν` when
`M_* μ = c ν`. -/
theorem map_withDensity_absolutelyContinuous {μ : Measure X} {ν : Measure Y} {M : X → Y}
    (hM : Measurable M) {c : ℝ≥0∞} (hμ : μ.map M = c • ν) (w : X → ℝ≥0∞) :
    (μ.withDensity w).map M ≪ ν :=
  ((withDensity_absolutelyContinuous μ w).map hM).trans (hμ ▸ smul_absolutelyContinuous)

/-- **`ν` is absolutely continuous with respect to the weighted push-forward** (RS5 (2.2)) when
`M_* μ = c ν`, `c ≠ 0`, and the weight is a.e. nonzero: a weighted push-forward has no new null
sets. -/
theorem absolutelyContinuous_map_withDensity {μ : Measure X} {ν : Measure Y} {M : X → Y}
    (hM : Measurable M) {c : ℝ≥0∞} (hc : c ≠ 0) (hμ : μ.map M = c • ν) {w : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) : ν ≪ (μ.withDensity w).map M := by
  refine (absolutelyContinuous_smul hc).trans ?_
  rw [← hμ]
  exact (withDensity_absolutelyContinuous' hw hw0).map hM

/-! ### Common-fibre kernels -/

variable {F : Type*} [MeasurableSpace F]

/-- **The common-fibre kernel** of a chart `Θ : Y × F → X` with fibre measure `λ`:
`K y = λ.map (Θ (y, ·))` (RS5 `kernels.md` (4.8)). -/
noncomputable def fibreKernel (Θ : Y × F → X) (lam : Measure F) [SFinite lam] : Kernel Y X :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const Y lam).map Θ

theorem fibreKernel_apply {Θ : Y × F → X} (hΘ : Measurable Θ) (lam : Measure F) [SFinite lam]
    (y : Y) : fibreKernel Θ lam y = lam.map fun ξ ↦ Θ (y, ξ) := by
  rw [fibreKernel, Kernel.map_apply _ hΘ, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, id, dirac_prod, map_map hΘ measurable_prodMk_left]
  rfl

/-- **Every fibre measure has the mass of the skeleton.** -/
theorem fibreKernel_apply_univ {Θ : Y × F → X} (hΘ : Measurable Θ) (lam : Measure F)
    [SFinite lam] (y : Y) : fibreKernel Θ lam y univ = lam univ := by
  have hm : Measurable fun ξ ↦ Θ (y, ξ) := hΘ.comp measurable_prodMk_left
  rw [fibreKernel_apply hΘ, map_apply hm MeasurableSet.univ, preimage_univ]

/-- **Every fibre measure lives on its exact fibre** (RS5 `kernels.md` (4.9)): if
`M (Θ (y, ξ)) = y`, the kernel at `y` gives the fibre `M⁻¹{y}` the full mass `λ(F)`, for every
`y`, not only almost every `y`. -/
theorem fibreKernel_apply_preimage_singleton [MeasurableSingletonClass Y] {Θ : Y × F → X}
    (hΘ : Measurable Θ) (lam : Measure F) [SFinite lam] {M : X → Y} (hM : Measurable M)
    (hMΘ : ∀ y ξ, M (Θ (y, ξ)) = y) (y : Y) :
    fibreKernel Θ lam y (M ⁻¹' {y}) = lam univ := by
  have hm : Measurable fun ξ ↦ Θ (y, ξ) := hΘ.comp measurable_prodMk_left
  rw [fibreKernel_apply hΘ, map_apply hm (hM (measurableSet_singleton y))]
  congr 1
  ext ξ
  simp [hMΘ]

/-- **Constrained integrals over the common skeleton** (RS5 `kernels.md` (4.10)): if
`μ = Θ_*(ν ⊗ λ)`, then `∫ h dμ = ∫ ν(dy) ∫ h dK_y = ∫ ν(dy) ∫ λ(dξ) h(Θ(y, ξ))`. -/
theorem lintegral_eq_lintegral_fibreKernel {Θ : Y × F → X} (hΘ : Measurable Θ) (ν : Measure Y)
    [SFinite ν] (lam : Measure F) [SFinite lam] {μ : Measure X} (hμ : μ = (ν.prod lam).map Θ)
    {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂μ = ∫⁻ y, ∫⁻ x, h x ∂fibreKernel Θ lam y ∂ν ∧
      ∫⁻ x, h x ∂μ = ∫⁻ y, ∫⁻ ξ, h (Θ (y, ξ)) ∂lam ∂ν := by
  have h2 : ∫⁻ x, h x ∂μ = ∫⁻ y, ∫⁻ ξ, h (Θ (y, ξ)) ∂lam ∂ν := by
    rw [hμ, lintegral_map hh hΘ, lintegral_prod (fun z ↦ h (Θ z)) (hh.comp hΘ).aemeasurable]
  refine ⟨h2.trans (lintegral_congr fun y ↦ ?_), h2⟩
  have hm : Measurable fun ξ ↦ Θ (y, ξ) := hΘ.comp measurable_prodMk_left
  rw [fibreKernel_apply hΘ, lintegral_map hh hm]

end MeasureTheory.Measure
