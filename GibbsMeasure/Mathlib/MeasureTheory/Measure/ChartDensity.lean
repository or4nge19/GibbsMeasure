/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Measures in a chart with the same null sets have a density

Let `e` be an open partial homeomorphism from `G` to `V`, `μ` a measure on `G` and `ν` a measure
on `V`, such that a set of `e.source` is `μ`-null if and only if its image is `ν`-null (for the
unitary groups and Haar measure,
`Unitary.eventually_measure_expChart_source_inter_preimage_eq_zero_iff` and
`Matrix.specialUnitaryGroup.eventually_exists_expChart`). Then:

* the two measures are mutually absolutely continuous in the chart
  (`OpenPartialHomeomorph.restrict_source_absolutelyContinuous_map_symm`,
  `OpenPartialHomeomorph.map_symm_absolutelyContinuous_restrict_source`);
* `μ|_{source} = e.symm_*((ν|_{target}).withDensity ρ)` with `ρ` measurable and `0 < ρ < ∞`
  `ν|_{target}`-a.e. (`OpenPartialHomeomorph.exists_restrict_source_eq_map_symm_withDensity`);
* the same holds for finite products of the chart, with the product density
  (`MeasureTheory.Measure.restrict_pi_eq_map_withDensity`, `ae_pi_prod_ne_zero_ne_top`).
-/

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal

/-- **An image cut out by a left inverse**: if `g ∘ f = id` on `T` and `A ⊆ T`, then
`f '' A = f '' T ∩ g ⁻¹' A`. -/
theorem Set.image_eq_image_inter_preimage_of_leftInvOn {α β : Type*} {f : α → β} {g : β → α}
    {T A : Set α} (hA : A ⊆ T) (h : ∀ x ∈ T, g (f x) = x) : f '' A = f '' T ∩ g ⁻¹' A := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hA hx, rfl⟩, by rw [Set.mem_preimage, h x (hA hx)]; exact hx⟩
  · rintro ⟨⟨x, hx, rfl⟩, hu⟩
    rw [Set.mem_preimage, h x hx] at hu
    exact ⟨x, hu, rfl⟩

/-- **The image of a measurable set under a map with a measurable left inverse** is measurable,
inside a measurable image. -/
theorem MeasurableSet.image_of_leftInvOn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {g : β → α} {T A : Set α} (hT : MeasurableSet (f '' T)) (hg : Measurable g)
    (hAm : MeasurableSet A) (hA : A ⊆ T) (h : ∀ x ∈ T, g (f x) = x) :
    MeasurableSet (f '' A) := by
  rw [Set.image_eq_image_inter_preimage_of_leftInvOn hA h]
  exact hT.inter (hg hAm)

namespace OpenPartialHomeomorph

variable {G V : Type*} [TopologicalSpace G] [MeasurableSpace G] [TopologicalSpace V]
  [MeasurableSpace V] (e : OpenPartialHomeomorph G V) {μ : Measure G} {ν : Measure V}

/-- **The part of the source mapped into a measurable set is measurable.** -/
theorem measurableSet_source_inter_preimage [OpensMeasurableSpace G] [BorelSpace V]
    {B : Set V} (hB : MeasurableSet B) : MeasurableSet (e.source ∩ e ⁻¹' B) := by
  classical
  rcases isEmpty_or_nonempty G with hG | ⟨⟨x₀⟩⟩
  · rw [Set.eq_empty_of_isEmpty (e.source ∩ e ⁻¹' B)]
    exact MeasurableSet.empty
  have hm : Measurable (e.source.piecewise e fun _ ↦ e x₀) :=
    e.continuousOn.measurable_piecewise continuousOn_const e.open_source.measurableSet
  have h : e.source ∩ e ⁻¹' B = e.source ∩ (e.source.piecewise e fun _ ↦ e x₀) ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      exact ⟨hx, by rwa [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ hx]⟩
    · rintro ⟨hx, hxB⟩
      exact ⟨hx, by rwa [Set.mem_preimage, Set.piecewise_eq_of_mem _ _ _ hx] at hxB⟩
  rw [h]
  exact e.open_source.measurableSet.inter (hm hB)

/-- **The measure on the source is absolutely continuous with respect to the image of the chart
measure** when they have the same null sets. -/
theorem restrict_source_absolutelyContinuous_map_symm (he : Measurable e.symm)
    (hnull : ∀ s, μ (e.source ∩ e ⁻¹' s) = 0 ↔ ν (e.target ∩ s) = 0) :
    μ.restrict e.source ≪ (ν.restrict e.target).map e.symm := by
  refine AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
  rw [Measure.map_apply he hA, Measure.restrict_apply (he hA), inter_comm] at h0
  rw [Measure.restrict_apply hA]
  have hsub : A ∩ e.source ⊆ e.source ∩ e ⁻¹' (e.symm ⁻¹' A) := fun g hg ↦
    ⟨hg.2, by change e.symm (e g) ∈ A; rw [e.left_inv hg.2]; exact hg.1⟩
  exact measure_mono_null hsub ((hnull _).2 h0)

/-- **The image of the chart measure is absolutely continuous with respect to the measure on the
source** when they have the same null sets. -/
theorem map_symm_absolutelyContinuous_restrict_source (he : Measurable e.symm)
    (hnull : ∀ s, μ (e.source ∩ e ⁻¹' s) = 0 ↔ ν (e.target ∩ s) = 0) :
    (ν.restrict e.target).map e.symm ≪ μ.restrict e.source := by
  refine AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
  rw [Measure.restrict_apply hA] at h0
  rw [Measure.map_apply he hA, Measure.restrict_apply (he hA), inter_comm]
  have hsub : e.source ∩ e ⁻¹' (e.target ∩ e.symm ⁻¹' A) ⊆ A ∩ e.source := fun g hg ↦
    ⟨by have h := hg.2.2; change e.symm (e g) ∈ A at h; rwa [e.left_inv hg.1] at h, hg.1⟩
  have h1 : μ (e.source ∩ e ⁻¹' (e.target ∩ e.symm ⁻¹' A)) = 0 := measure_mono_null hsub h0
  have h2 := (hnull _).1 h1
  rwa [← inter_assoc, inter_self] at h2

/-- **A density in the chart**: if `μ` on the source and `ν` on the target have the same null
sets, then `μ|_{source} = e.symm_*((ν|_{target}).withDensity ρ)` with `0 < ρ < ∞` a.e. -/
theorem exists_restrict_source_eq_map_symm_withDensity [IsFiniteMeasure μ]
    [IsFiniteMeasure (ν.restrict e.target)] (he : Measurable e.symm)
    (hnull : ∀ s, μ (e.source ∩ e ⁻¹' s) = 0 ↔ ν (e.target ∩ s) = 0) :
    ∃ ρ : V → ℝ≥0∞, Measurable ρ ∧ (∀ᵐ x ∂ν.restrict e.target, ρ x ≠ 0 ∧ ρ x ≠ ∞) ∧
      μ.restrict e.source = ((ν.restrict e.target).withDensity ρ).map e.symm := by
  set m := (ν.restrict e.target).map e.symm
  have h1 := e.restrict_source_absolutelyContinuous_map_symm he hnull
  have h2 := e.map_symm_absolutelyContinuous_restrict_source he hnull
  set f := (μ.restrict e.source).rnDeriv m
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  refine ⟨fun x ↦ f (e.symm x), hf.comp he, ?_, ?_⟩
  · have hpos : ∀ᵐ g ∂m, 0 < f g := h2.ae_le (Measure.rnDeriv_pos h1)
    have hfin : ∀ᵐ g ∂m, f g < ∞ := Measure.rnDeriv_lt_top _ _
    have hmeas : MeasurableSet {g | 0 < f g ∧ f g < ∞} :=
      (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
    filter_upwards [(ae_map_iff he.aemeasurable hmeas).1 (hpos.and hfin)] with x hx
    exact ⟨hx.1.ne', hx.2.ne⟩
  · rw [map_withDensity_comp _ he hf, Measure.withDensity_rnDeriv_eq _ _ h1]

end OpenPartialHomeomorph

namespace MeasureTheory.Measure

variable {ι G V : Type*} [Fintype ι] [MeasurableSpace G] [MeasurableSpace V]

/-- **A density in a product of charts**: if `μ|_S = ex_*((ν|_T).withDensity ρ)` for finite
`μ` and `ν|_T`, then on the product, `μ^ι|_{S^ι} = ex^ι_*((ν^ι|_{T^ι}).withDensity ∏ ρ)`. -/
theorem restrict_pi_eq_map_withDensity {μ : Measure G} [IsFiniteMeasure μ] {ν : Measure V}
    [SigmaFinite ν] {S : Set G} {T : Set V} [IsFiniteMeasure (ν.restrict T)] {ex : V → G}
    (hex : Measurable ex) {ρ : V → ℝ≥0∞} (hρ : Measurable ρ)
    (h : μ.restrict S = ((ν.restrict T).withDensity ρ).map ex) :
    (Measure.pi fun _ : ι ↦ μ).restrict (Set.pi univ fun _ ↦ S) =
      (((Measure.pi fun _ : ι ↦ ν).restrict (Set.pi univ fun _ ↦ T)).withDensity
        fun x ↦ ∏ i, ρ (x i)).map fun x i ↦ ex (x i) := by
  have hfin : IsFiniteMeasure ((ν.restrict T).withDensity ρ) := by
    refine ⟨?_⟩
    have := congrArg (fun m : Measure G ↦ m univ) h
    simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.map_apply hex MeasurableSet.univ, preimage_univ] at this
    rw [← this]
    exact measure_lt_top μ S
  have hfin' : IsFiniteMeasure (((ν.restrict T).withDensity ρ).map ex) := by
    rw [← h]
    infer_instance
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi,
    ← Measure.pi_withDensity (fun _ ↦ ν.restrict T) (fun _ ↦ hρ),
    Measure.pi_map_pi (fun _ ↦ hex.aemeasurable), h]

/-- **A product of a.e. positive finite densities is a.e. positive and finite.** -/
theorem ae_pi_prod_ne_zero_ne_top {m : Measure V} [IsFiniteMeasure m] {ρ : V → ℝ≥0∞}
    (h : ∀ᵐ x ∂m, ρ x ≠ 0 ∧ ρ x ≠ ∞) :
    ∀ᵐ x ∂Measure.pi fun _ : ι ↦ m, ∏ i, ρ (x i) ≠ 0 ∧ ∏ i, ρ (x i) ≠ ∞ := by
  have hall : ∀ᵐ x ∂Measure.pi fun _ : ι ↦ m, ∀ i, ρ (x i) ≠ 0 ∧ ρ (x i) ≠ ∞ :=
    ae_all_iff.2 fun i ↦ (quasiMeasurePreserving_eval (fun _ : ι ↦ m) i).ae h
  filter_upwards [hall] with x hx
  exact ⟨Finset.prod_ne_zero_iff.2 fun i _ ↦ (hx i).1,
    ENNReal.prod_ne_top fun i _ ↦ (hx i).2⟩

end MeasureTheory.Measure
