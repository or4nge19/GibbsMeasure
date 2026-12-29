/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Order

/-!
# Nonnegativity of a complex function from its set integrals, and at a point

In the order of `ℂ` (`ComplexOrder`: `0 ≤ z` means `z` real and nonnegative):

* `MeasureTheory.ae_restrict_nonneg_of_forall_setIntegral_nonneg`: if `f` is integrable on `s`
  and `0 ≤ ∫_{t ∩ s} f dμ` for every measurable `t`, then `0 ≤ f` almost everywhere on `s` (the
  real part has nonnegative set integrals, the imaginary part zero ones).
* `ContinuousWithinAt.mem_of_ae_restrict_mem`: if `f y ∈ C` for almost every `y ∈ s`, `C` closed,
  `f` continuous within `s` at `x`, and every neighbourhood `U` of `x` has `μ (U ∩ s) ≠ 0`, then
  `f x ∈ C`.
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- **Nonnegative set integrals give an almost everywhere nonnegative complex function**: if `f`
is integrable on `s` and `0 ≤ ∫_{t ∩ s} f dμ` in the order of `ℂ` for every measurable `t`, then
`0 ≤ f y` for `μ`-almost every `y ∈ s`. -/
theorem ae_restrict_nonneg_of_forall_setIntegral_nonneg {f : α → ℂ} (hf : IntegrableOn f s μ)
    (h : ∀ t, MeasurableSet t → 0 ≤ ∫ y in t ∩ s, f y ∂μ) : ∀ᵐ y ∂μ.restrict s, 0 ≤ f y := by
  have hint : ∀ t, Integrable f (μ.restrict (t ∩ s)) := fun t ↦ hf.mono_set Set.inter_subset_right
  have hre_int : Integrable (fun y ↦ (f y).re) (μ.restrict s) := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hf
  have him_int : Integrable (fun y ↦ (f y).im) (μ.restrict s) := by
    simpa only [Complex.imCLM_apply] using Complex.imCLM.integrable_comp hf
  have hre : 0 ≤ᵐ[μ.restrict s] fun y ↦ (f y).re := by
    refine ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter hre_int fun t ht _ ↦ ?_
    have e := Complex.reCLM.integral_comp_comm (hint t)
    simp only [Complex.reCLM_apply] at e
    rw [e]
    exact (Complex.nonneg_iff.1 (h t ht)).1
  have him : 0 ≤ᵐ[μ.restrict s] fun y ↦ (f y).im := by
    refine ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter him_int fun t ht _ ↦ ?_
    have e := Complex.imCLM.integral_comp_comm (hint t)
    simp only [Complex.imCLM_apply] at e
    rw [e]
    exact (Complex.nonneg_iff.1 (h t ht)).2.le
  have him' : 0 ≤ᵐ[μ.restrict s] fun y ↦ -(f y).im := by
    refine ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter him_int.neg fun t ht _ ↦ ?_
    have e := Complex.imCLM.integral_comp_comm (hint t)
    simp only [Complex.imCLM_apply] at e
    rw [integral_neg, e]
    exact neg_nonneg.2 (Complex.nonneg_iff.1 (h t ht)).2.symm.le
  filter_upwards [hre, him, him'] with y h1 h2 h3
  exact Complex.nonneg_iff.2 ⟨h1, le_antisymm h2 (neg_nonneg.1 h3)⟩

end MeasureTheory

open MeasureTheory

/-- **A continuous function at a charged point keeps an almost everywhere closed condition**: if
`f y ∈ C` for `μ`-almost every `y ∈ s`, with `C` closed and `s` measurable, `f` is continuous
within `s` at `x`, and every neighbourhood `U` of `x` has `μ (U ∩ s) ≠ 0`, then `f x ∈ C`. -/
theorem ContinuousWithinAt.mem_of_ae_restrict_mem {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace β] {μ : Measure α} {s : Set α} {C : Set β}
    {f : α → β} {x : α} (hf : ContinuousWithinAt f s x) (hC : IsClosed C)
    (hs : MeasurableSet s) (hpos : ∀ U ∈ 𝓝 x, μ (U ∩ s) ≠ 0)
    (hae : ∀ᵐ y ∂μ.restrict s, f y ∈ C) : f x ∈ C := by
  by_contra hx
  obtain ⟨U, hU, hUs⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (Filter.mem_map.1 (hf (hC.isOpen_compl.mem_nhds hx)))
  have h0 : μ ({y | f y ∉ C} ∩ s) = 0 := by
    rw [← Measure.restrict_apply' hs]
    exact ae_iff.1 hae
  have hsub : U ∩ s ⊆ {y | f y ∉ C} ∩ s := fun y hy ↦ ⟨hUs hy, hy.2⟩
  exact hpos U hU (measure_mono_null hsub h0)
