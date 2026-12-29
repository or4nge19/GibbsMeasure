/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Group.Prod
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Haar measure in a chart

Let `G` be a topological group with a left-invariant measure `μ` positive on open sets, and `e`
a chart of `G` (an open partial homeomorphism) with values in a finite-dimensional real vector
space `E` with a Haar measure `ν`, in which the left translations are differentiable: for every
`g`, the transition map `x ↦ e (g * e.symm x)` is differentiable where it is defined. Then a
subset of the source of `e` is `μ`-null if and only if its image under `e` is `ν`-null
(`OpenPartialHomeomorph.measure_source_inter_preimage_eq_zero_iff`), and this persists on the
translates of the chart (`OpenPartialHomeomorph.measure_preimage_mul_source_inter_eq_zero_iff`).
Equivalently, `μ` on the source and the image of `ν` on the target under `e.symm` are mutually
absolutely continuous (`OpenPartialHomeomorph.map_symm_restrict_absolutelyContinuous`,
`OpenPartialHomeomorph.restrict_absolutelyContinuous_map_symm`). For a Lie group with its Haar
measure and an exponential chart: Haar measure and Lebesgue measure in exponential coordinates
have the same null sets.

The proof compares the two measures by Fubini. For the image `ν'` of `ν` and a measurable `A`,
`∫ ν' (h⁻¹ A) dμ(h) = ∫ μ (A g⁻¹) dν'(g)` (`MeasureTheory.lintegral_measure_preimage_mul_left_eq`).
If `μ A = 0`, the right side vanishes, so `ν' (h⁻¹ A) = 0` for `μ`-almost every `h`, hence for
some `h` in every neighbourhood of `1`; near a given point the transition map of `h` carries the
chart picture of `h⁻¹ A` onto that of `A`, and differentiable maps send null sets to null sets.
If the chart picture of `A` is null, so is that of every `h⁻¹ A`; the left side vanishes, and so
does `μ A`.
-/

@[expose] public section

open Set Filter Topology

namespace MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- **Fubini for translates**: for s-finite measures `μ` and `ν` on a group and a measurable set
`A`, `∫ ν (h⁻¹ A) dμ(h) = ∫ μ (A g⁻¹) dν(g)`. -/
theorem lintegral_measure_preimage_mul_left_eq (μ ν : Measure G) [SFinite μ] [SFinite ν]
    {A : Set G} (hA : MeasurableSet A) :
    ∫⁻ h, ν ((h * ·) ⁻¹' A) ∂μ = ∫⁻ g, μ ((· * g) ⁻¹' A) ∂ν := by
  have hS : MeasurableSet ((fun p : G × G ↦ p.1 * p.2) ⁻¹' A) := measurable_mul hA
  calc ∫⁻ h, ν ((h * ·) ⁻¹' A) ∂μ = μ.prod ν ((fun p : G × G ↦ p.1 * p.2) ⁻¹' A) :=
        (Measure.prod_apply hS).symm
    _ = ∫⁻ g, μ ((· * g) ⁻¹' A) ∂ν := Measure.prod_apply_symm hS

end MeasureTheory

namespace OpenPartialHomeomorph

open MeasureTheory

/-! ### Measures with the same null sets in a chart -/

section NullIff

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
  {e : OpenPartialHomeomorph X Y}

/-- **A measure on the source is absolutely continuous with respect to the image of a measure in
the chart** when a subset of the source is null iff its image is (no group structure). -/
theorem restrict_absolutelyContinuous_map_symm_of_null_iff
    (hnull : ∀ s, μ (e.source ∩ e ⁻¹' s) = 0 ↔ ν (e.target ∩ s) = 0) :
    μ.restrict e.source ≪ (ν.restrict e.target).map e.symm := by
  have hT : MeasurableSet e.target := e.open_target.measurableSet
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (e.continuousOn_symm.aemeasurable hT) hA,
    Measure.restrict_apply' hT, inter_comm] at hA0
  rw [Measure.restrict_apply hA]
  refine measure_mono_null ?_ ((hnull (e.symm ⁻¹' A)).2 hA0)
  rintro g ⟨hgA, hg⟩
  exact ⟨hg, by simpa [e.left_inv hg] using hgA⟩

/-- **The image of a measure in the chart is absolutely continuous with respect to a measure on
the source** when a subset of the source is null iff its image is (no group structure). -/
theorem map_symm_restrict_absolutelyContinuous_of_null_iff
    (hnull : ∀ s, μ (e.source ∩ e ⁻¹' s) = 0 ↔ ν (e.target ∩ s) = 0) :
    (ν.restrict e.target).map e.symm ≪ μ.restrict e.source := by
  have hT : MeasurableSet e.target := e.open_target.measurableSet
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  rw [Measure.restrict_apply hA] at hμA
  rw [Measure.map_apply_of_aemeasurable (e.continuousOn_symm.aemeasurable hT) hA,
    Measure.restrict_apply' hT, inter_comm]
  refine (hnull (e.symm ⁻¹' A)).1 (measure_mono_null ?_ hμA)
  rintro g ⟨hg, hgA⟩
  exact ⟨by simpa [e.left_inv hg] using hgA, hg⟩

/-- **The image of a measure on the source by the chart is absolutely continuous with respect to
the measure on the target** when a subset of the source is null iff its image is. -/
theorem map_restrict_absolutelyContinuous_of_null_iff
    (hnull : ∀ s, μ (e.source ∩ e ⁻¹' s) = 0 ↔ ν (e.target ∩ s) = 0) :
    (μ.restrict e.source).map e ≪ ν.restrict e.target := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [Measure.restrict_apply hB] at hB0
  rw [Measure.map_apply_of_aemeasurable
    (e.continuousOn.aemeasurable e.open_source.measurableSet) hB,
    Measure.restrict_apply' e.open_source.measurableSet, inter_comm]
  have hsub : e.source ∩ e ⁻¹' B ⊆ e.source ∩ e ⁻¹' (e.target ∩ B) :=
    fun h hh ↦ ⟨hh.1, e.map_source hh.1, hh.2⟩
  refine measure_mono_null hsub ((hnull _).2 ?_)
  rwa [← inter_assoc, inter_self, inter_comm]

end NullIff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableMul₂ G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure G) [SFinite μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
  {e : OpenPartialHomeomorph G E}

/-- **Haar measure and Haar measure in a chart have the same null sets.** If the left
translations are differentiable in the chart `e`, a subset of the source of `e` is `μ`-null if
and only if its image is `ν`-null. -/
theorem measure_source_inter_preimage_eq_zero_iff
    (he : ∀ g : G, DifferentiableOn ℝ (fun x ↦ e (g * e.symm x))
      (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))) (s : Set E) :
    μ (e.source ∩ e ⁻¹' s) = 0 ↔ ν (e.target ∩ s) = 0 := by
  have hT : MeasurableSet e.target := e.open_target.measurableSet
  have hmeas : AEMeasurable e.symm (ν.restrict e.target) := e.continuousOn_symm.aemeasurable hT
  set ν' := (ν.restrict e.target).map e.symm with hν'
  have hν'_apply {A : Set G} (hA : MeasurableSet A) :
      ν' A = ν (e.target ∩ e.symm ⁻¹' A) := by
    rw [hν', Measure.map_apply_of_aemeasurable hmeas hA, Measure.restrict_apply' hT, inter_comm]
  -- the transition map of `h` carries null sets in its domain to null sets
  have htrans (h : G) {N : Set E} (hN : ν N = 0) : ν ((fun x ↦ e (h * e.symm x)) ''
      (N ∩ (e.target ∩ e.symm ⁻¹' ((h * ·) ⁻¹' e.source)))) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero ν
      ((he h).mono inter_subset_right) (measure_mono_null inter_subset_left hN)
  constructor
  · intro hs
    set A := toMeasurable μ (e.source ∩ e ⁻¹' s)
    have hA : MeasurableSet A := measurableSet_toMeasurable _ _
    have hμA : μ A = 0 := by rw [measure_toMeasurable]; exact hs
    -- `ν' (h⁻¹ A) = 0` for almost every `h`
    have hae : ∀ᵐ h ∂μ, ν' ((h * ·) ⁻¹' A) = 0 := by
      have h0 : ∫⁻ h, ν' ((h * ·) ⁻¹' A) ∂μ = 0 := by
        have hg (g : G) : μ ((· * g) ⁻¹' A) = 0 := (measure_mul_right_null μ g).2 hμA
        rw [lintegral_measure_preimage_mul_left_eq μ ν' hA]
        simp [hg]
      exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left (measurable_mul hA))).1 h0
    refine measure_mono_null (t := e.target ∩ e.symm ⁻¹' A) (fun x hx ↦ ⟨hx.1,
      subset_toMeasurable _ _ ⟨e.map_target hx.1, by simpa [e.right_inv hx.1] using hx.2⟩⟩) ?_
    refine measure_null_of_locally_null _ fun x₀ hx₀ ↦ ?_
    have hW : IsOpen {h : G | h⁻¹ * e.symm x₀ ∈ e.source} :=
      e.open_source.preimage (continuous_inv.mul continuous_const)
    have hW1 : (1 : G) ∈ {h : G | h⁻¹ * e.symm x₀ ∈ e.source} := by
      simpa using e.map_target hx₀.1
    obtain ⟨h, hhW, hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hW.measure_pos μ ⟨1, hW1⟩).ne' (ae_restrict_of_ae hae)
    rw [hν'_apply (measurable_const_mul h hA)] at hh
    have hU : IsOpen (e.target ∩ e.symm ⁻¹' ((h⁻¹ * ·) ⁻¹' e.source)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (e.open_source.preimage (continuous_const_mul h⁻¹))
    refine ⟨(e.target ∩ e.symm ⁻¹' A) ∩ (e.target ∩ e.symm ⁻¹' ((h⁻¹ * ·) ⁻¹' e.source)),
      inter_mem_nhdsWithin _ (hU.mem_nhds ⟨hx₀.1, hhW⟩), measure_mono_null ?_ (htrans h hh)⟩
    rintro y ⟨⟨hyT, hyA⟩, -, hyS⟩
    have hyS' : h⁻¹ * e.symm y ∈ e.source := hyS
    have hkey : h * e.symm (e (h⁻¹ * e.symm y)) = e.symm y := by
      rw [e.left_inv hyS', mul_inv_cancel_left]
    refine ⟨e (h⁻¹ * e.symm y), ⟨⟨e.map_source hyS', ?_⟩, e.map_source hyS', ?_⟩, ?_⟩
    · change h * e.symm (e (h⁻¹ * e.symm y)) ∈ A
      rw [hkey]
      exact hyA
    · change h * e.symm (e (h⁻¹ * e.symm y)) ∈ e.source
      rw [hkey]
      exact e.map_target hyT
    · change e (h * e.symm (e (h⁻¹ * e.symm y))) = y
      rw [hkey, e.right_inv hyT]
  · intro hs
    set s' := toMeasurable ν (e.target ∩ s)
    have hs'm : MeasurableSet s' := measurableSet_toMeasurable _ _
    have hνs' : ν s' = 0 := by rw [measure_toMeasurable]; exact hs
    set A := e.source ∩ e ⁻¹' s'
    have hA : MeasurableSet A :=
      e.continuousOn.measurableSet_inter_preimage e.open_source.measurableSet hs'm
    -- the chart picture of every translate of `A` is null
    have hzero (h : G) : ν' ((h * ·) ⁻¹' A) = 0 := by
      rw [hν'_apply (measurable_const_mul h hA)]
      refine measure_mono_null ?_ (htrans h⁻¹ hνs')
      rintro x ⟨hxT, hxS, hxs'⟩
      have hxS' : h * e.symm x ∈ e.source := hxS
      have hkey : h⁻¹ * e.symm (e (h * e.symm x)) = e.symm x := by
        rw [e.left_inv hxS', inv_mul_cancel_left]
      refine ⟨e (h * e.symm x), ⟨hxs', e.map_source hxS', ?_⟩, ?_⟩
      · change h⁻¹ * e.symm (e (h * e.symm x)) ∈ e.source
        rw [hkey]
        exact e.map_target hxT
      · change e (h⁻¹ * e.symm (e (h * e.symm x))) = x
        rw [hkey, e.right_inv hxT]
    have h0 : ∫⁻ g, μ ((· * g) ⁻¹' A) ∂ν' = 0 := by
      rw [← lintegral_measure_preimage_mul_left_eq μ ν' hA]
      simp [hzero]
    rcases e.source.eq_empty_or_nonempty with hS | ⟨g₀, hg₀⟩
    · simp [hS]
    have hν'0 : ν' ≠ 0 := by
      intro h0'
      have h1 := congrArg (fun m : Measure G ↦ m univ) h0'
      simp only [Measure.coe_zero, Pi.zero_apply] at h1
      rw [hν'_apply MeasurableSet.univ, preimage_univ, inter_univ] at h1
      exact (e.open_target.measure_pos ν ⟨e g₀, e.map_source hg₀⟩).ne' h1
    have := ae_neBot.2 hν'0
    obtain ⟨g, hg⟩ := ((lintegral_eq_zero_iff
      (measurable_measure_prodMk_right (measurable_mul hA))).1 h0).exists
    refine measure_mono_null ?_ ((measure_mul_right_null (s := A) μ g).1 hg)
    exact fun x hx ↦ ⟨hx.1, subset_toMeasurable _ _ ⟨e.map_source hx.1, hx.2⟩⟩

/-- The null sets of the translates `g⁻¹ · e.source` of the chart: `{x | g x ∈ A}` is `μ`-null
if and only if the chart picture of `A` is `ν`-null, by left invariance. -/
theorem measure_preimage_mul_source_inter_eq_zero_iff
    (he : ∀ g : G, DifferentiableOn ℝ (fun x ↦ e (g * e.symm x))
      (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))) (g : G) (s : Set E) :
    μ ((g * ·) ⁻¹' (e.source ∩ e ⁻¹' s)) = 0 ↔ ν (e.target ∩ s) = 0 := by
  rw [measure_preimage_mul, measure_source_inter_preimage_eq_zero_iff μ ν he]

/-- **Lebesgue measure in the chart is absolutely continuous with respect to Haar measure.** -/
theorem map_symm_restrict_absolutelyContinuous
    (he : ∀ g : G, DifferentiableOn ℝ (fun x ↦ e (g * e.symm x))
      (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))) :
    (ν.restrict e.target).map e.symm ≪ μ :=
  (map_symm_restrict_absolutelyContinuous_of_null_iff
    (measure_source_inter_preimage_eq_zero_iff μ ν he)).trans
      Measure.restrict_le_self.absolutelyContinuous

/-- **Haar measure on the source of the chart is absolutely continuous with respect to Lebesgue
measure in the chart.** -/
theorem restrict_absolutelyContinuous_map_symm
    (he : ∀ g : G, DifferentiableOn ℝ (fun x ↦ e (g * e.symm x))
      (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))) :
    μ.restrict e.source ≪ (ν.restrict e.target).map e.symm :=
  restrict_absolutelyContinuous_map_symm_of_null_iff
    (measure_source_inter_preimage_eq_zero_iff μ ν he)

end OpenPartialHomeomorph
