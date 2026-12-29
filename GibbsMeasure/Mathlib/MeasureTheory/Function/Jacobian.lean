/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Preimages of null sets under local diffeomorphisms

A map of a finite-dimensional real vector space with an invertible strict derivative at every
point of a set `s` pulls back sets of Haar measure zero to sets of measure zero in `s`
(`MeasureTheory.addHaar_inter_preimage_eq_zero_of_hasStrictFDerivAt`): near each point of `s` it
is a partial homeomorphism whose inverse is differentiable (the inverse function theorem), and a
differentiable map sends null sets to null sets
(`MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`). No measurability
is assumed.

Staged for `Mathlib.MeasureTheory.Function.Jacobian`.
-/

@[expose] public section

open Set Filter Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **A local diffeomorphism pulls back null sets to null sets**: if `f` has an invertible strict
derivative at every point of a set `s`, then `s ∩ f ⁻¹' t` is null for every null `t`. -/
theorem addHaar_inter_preimage_eq_zero_of_hasStrictFDerivAt {f : E → E} {s t : Set E}
    (f' : E → E ≃L[ℝ] E) (hf : ∀ x ∈ s, HasStrictFDerivAt f (f' x : E →L[ℝ] E) x)
    (ht : μ t = 0) :
    μ (s ∩ f ⁻¹' t) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  set e := (hf x hx.1).toOpenPartialHomeomorph f with he
  have hd : DifferentiableOn ℝ e.symm (e.target ∩ e.symm ⁻¹' s) := fun y hy ↦
    (e.hasFDerivAt_symm hy.1 (hf _ hy.2).hasFDerivAt).differentiableAt.differentiableWithinAt
  refine ⟨s ∩ f ⁻¹' t ∩ e.source, inter_mem_nhdsWithin _
    (e.open_source.mem_nhds (hf x hx.1).mem_toOpenPartialHomeomorph_source), ?_⟩
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (hd.mono inter_subset_right) (measure_mono_null inter_subset_left ht))
  rintro z ⟨⟨hzs, hzt⟩, hze⟩
  refine ⟨e z, ⟨hzt, e.map_source hze, ?_⟩, e.left_inv hze⟩
  rw [mem_preimage, e.left_inv hze]
  exact hzs

end MeasureTheory
