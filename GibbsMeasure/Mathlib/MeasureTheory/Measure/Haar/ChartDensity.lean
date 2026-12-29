/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Chart
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The density of Haar measure in a chart

Let `G` be a topological group with a left and right invariant finite measure `μ` positive on
open sets (a Haar measure of a compact group), and `e` a chart of `G` with values in a
finite-dimensional real vector space `E` with a Haar measure `ν`. Write
`T g x = e (g * e.symm x)` for the transition map of `g`, on its domain
`D g = e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)`. If the transition maps have derivatives
`T' g x` there and a measurable `J`, positive and finite on the target, is a **cocycle**,
`|det (T' g x)| J (T g x) = J x`, then **`μ` in the chart is a constant multiple of `J ν`**:
`(μ.restrict e.source).map e = c • (ν.restrict e.target).withDensity J` with `0 < c < ∞`
(`OpenPartialHomeomorph.exists_map_restrict_eq_smul_withDensity`). This is local uniqueness of
Haar measure: for the exponential chart of a Lie group, `J` is the Jacobian of the left
trivialised exponential, and the theorem is `dμ (exp X) = σ₀ J (X) dX`.

The proof. The image `m` of `μ` is absolutely continuous with respect to `ν` on the target
(`OpenPartialHomeomorph.restrict_absolutelyContinuous_map_symm`); let `ρ` be its density. Left
invariance and the change of variables formula give `|det (T' g x)| ρ (T g x) = ρ x` for almost
every `x ∈ D g`, so `σ = ρ / J` is invariant under every `T g` almost everywhere. By Fubini on
`G × E`, for almost every `x₀` the function `g ↦ σ (T g x₀)` is `σ x₀` for `μ`-almost every `g`;
by right invariance `g ↦ g * e.symm x₀` preserves `μ`, so `σ = σ x₀` almost everywhere on the
source, hence on the target.

Searched (Mathlib `d13f23b7`): Mathlib has uniqueness of Haar measure for left-invariant measures
on the whole group (`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`) and the change of
variables formula (`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`), but no
density of Haar measure in a chart and no local uniqueness.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace OpenPartialHomeomorph

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableMul₂ G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The transition map of `g` in the chart `e` is injective on its domain. -/
theorem injOn_transition (e : OpenPartialHomeomorph G E) (g : G) :
    InjOn (fun x ↦ e (g * e.symm x)) (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) := by
  intro x hx y hy hxy
  have h : g * e.symm x = g * e.symm y := e.injOn hx.2 hy.2 hxy
  exact e.symm.injOn hx.1 hy.1 (mul_left_cancel h)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The points of the source whose chart picture is in the image of `S ⊆ D g` under the transition
map of `g` are the left translates by `g` of the points of the source with chart picture in
`S`. -/
theorem source_inter_preimage_image_transition (e : OpenPartialHomeomorph G E) (g : G)
    {S : Set E} (hS : S ⊆ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) :
    e.source ∩ e ⁻¹' ((fun x ↦ e (g * e.symm x)) '' S) =
      (g⁻¹ * ·) ⁻¹' (e.source ∩ e ⁻¹' S) := by
  ext h
  constructor
  · rintro ⟨hs, x, hxS, hx⟩
    have hD := hS hxS
    have hh : g * e.symm x = h := e.injOn hD.2 hs hx
    have hx' : g⁻¹ * h = e.symm x := by rw [← hh, inv_mul_cancel_left]
    refine ⟨?_, ?_⟩
    · change g⁻¹ * h ∈ e.source
      rw [hx']
      exact e.map_target hD.1
    · change e (g⁻¹ * h) ∈ S
      rw [hx', e.right_inv hD.1]
      exact hxS
  · rintro ⟨h1, h2⟩
    change g⁻¹ * h ∈ e.source at h1
    change e (g⁻¹ * h) ∈ S at h2
    have hD := hS h2
    have hsymm : e.symm (e (g⁻¹ * h)) = g⁻¹ * h := e.left_inv h1
    have hgh : g * e.symm (e (g⁻¹ * h)) = h := by rw [hsymm, mul_inv_cancel_left]
    refine ⟨?_, e (g⁻¹ * h), h2, ?_⟩
    · have := hD.2
      change g * e.symm (e (g⁻¹ * h)) ∈ e.source at this
      rwa [hgh] at this
    · change e (g * e.symm (e (g⁻¹ * h))) = e h
      rw [hgh]

variable (μ : Measure G) (ν : Measure E) [ν.IsAddHaarMeasure] (e : OpenPartialHomeomorph G E)

omit [Group G] [IsTopologicalGroup G] [MeasurableMul₂ G] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
/-- The image of `μ` on the source of a chart, evaluated on a measurable set. -/
theorem map_restrict_source_apply {B : Set E} (hB : MeasurableSet B) :
    (μ.restrict e.source).map e B = μ (e.source ∩ e ⁻¹' B) := by
  rw [Measure.map_apply_of_aemeasurable
    (e.continuousOn.aemeasurable e.open_source.measurableSet) hB,
    Measure.restrict_apply' e.open_source.measurableSet, inter_comm]

variable [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {e}

/-- **Haar measure in a chart is absolutely continuous with respect to Lebesgue measure on the
target**, if the left translations are differentiable in the chart. -/
theorem map_restrict_source_absolutelyContinuous
    (he : ∀ g : G, DifferentiableOn ℝ (fun x ↦ e (g * e.symm x))
      (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))) :
    (μ.restrict e.source).map e ≪ ν.restrict e.target :=
  map_restrict_absolutelyContinuous_of_null_iff (measure_source_inter_preimage_eq_zero_iff μ ν he)

/-- **The density of Haar measure in a chart** (local uniqueness of Haar measure). Let `μ` be a
left and right invariant finite measure on `G`, positive on open sets, `ν` a Haar measure on `E`,
and `e` a chart with nonempty target. If the transition maps `x ↦ e (g * e.symm x)` have
derivatives `T' g x` on their domains, and the measurable `J`, positive and finite on the target,
satisfies the cocycle identity `|det (T' g x)| J (e (g * e.symm x)) = J x` there, then `μ` in the
chart is `c J ν` on the target for a constant `0 < c < ∞`. -/
theorem exists_map_restrict_eq_smul_withDensity [IsFiniteMeasure μ] [μ.IsMulRightInvariant]
    (hne : e.target.Nonempty) (T' : G → E → E →L[ℝ] E)
    (hT' : ∀ g, ∀ x ∈ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source),
      HasFDerivWithinAt (fun y ↦ e (g * e.symm y)) (T' g x)
        (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) x)
    {J : E → ℝ≥0∞} (hJ : Measurable J) (hJ0 : ∀ x ∈ e.target, J x ≠ 0)
    (hJt : ∀ x ∈ e.target, J x ≠ ∞)
    (hcoc : ∀ g, ∀ x ∈ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source),
      ENNReal.ofReal |(T' g x).det| * J (e (g * e.symm x)) = J x) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (μ.restrict e.source).map e = c • (ν.restrict e.target).withDensity J := by
  classical
  have hTm : MeasurableSet e.target := e.open_target.measurableSet
  have hD (g : G) : IsOpen (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (e.open_source.preimage (continuous_const.mul continuous_id))
  have he (g : G) : DifferentiableOn ℝ (fun x ↦ e (g * e.symm x))
      (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) :=
    fun x hx ↦ (hT' g x hx).differentiableWithinAt
  set ρ := ((μ.restrict e.source).map e).rnDeriv (ν.restrict e.target) with hρdef
  have hm : (ν.restrict e.target).withDensity ρ = (μ.restrict e.source).map e :=
    Measure.withDensity_rnDeriv_eq _ _ (map_restrict_source_absolutelyContinuous μ ν he)
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  -- `ρ` integrates to the image of `μ` on measurable subsets of the target
  have key (B : Set E) (hB : MeasurableSet B) (hBt : B ⊆ e.target) :
      ∫⁻ x in B, ρ x ∂ν = μ (e.source ∩ e ⁻¹' B) := by
    rw [← map_restrict_source_apply μ e hB, ← hm, withDensity_apply _ hB,
      Measure.restrict_restrict hB, inter_eq_left.2 hBt]
  -- the transition maps preserve `ρ ν`
  have hinv (g : G) : (fun x ↦ ENNReal.ofReal |(T' g x).det| * ρ (e (g * e.symm x))) =ᵐ[
      ν.restrict (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))] ρ := by
    have hDm := (hD g).measurableSet
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      ((aemeasurable_ofReal_abs_det_fderivWithin ν hDm (hT' g)).mul
        (hρm.comp_aemeasurable ((he g).continuousOn.aemeasurable hDm))) hρm.aemeasurable
      fun S hS _ ↦ ?_
    rw [Measure.restrict_restrict hS]
    have hS' : MeasurableSet (S ∩ (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))) :=
      hS.inter hDm
    have hsub : S ∩ (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)) ⊆
        e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source) := inter_subset_right
    have hf' : ∀ x ∈ S ∩ (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source)),
        HasFDerivWithinAt (fun y ↦ e (g * e.symm y)) (T' g x)
          (S ∩ (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))) x :=
      fun x hx ↦ (hT' g x hx.2).mono hsub
    have hinj := (injOn_transition e g).mono hsub
    have himg := measurable_image_of_fderivWithin hS' hf' hinj
    have htgt : (fun y ↦ e (g * e.symm y)) ''
        (S ∩ (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))) ⊆ e.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source hx.2.2
    rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul ν hS' hf' hinj ρ,
      key _ himg htgt, key _ hS' (hsub.trans inter_subset_left),
      source_inter_preimage_image_transition e g hsub, measure_preimage_mul]
  -- so `σ = ρ / J` is invariant
  have hσ (g : G) : ∀ᵐ x ∂(ν.restrict (e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source))),
      ρ (e (g * e.symm x)) / J (e (g * e.symm x)) = ρ x / J x := by
    filter_upwards [hinv g, ae_restrict_mem (hD g).measurableSet] with x hx hxD
    have hc := hcoc g x hxD
    have hd0 : ENNReal.ofReal |(T' g x).det| ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc
      exact hJ0 x hxD.1 hc.symm
    rw [← hx, ← hc, ENNReal.mul_div_mul_left _ _ hd0 ENNReal.ofReal_ne_top]
  -- Fubini on `G × E`
  set DD : Set (G × E) := {q | q.2 ∈ e.target ∧ q.1 * e.symm q.2 ∈ e.source} with hDDdef
  have hF : ContinuousOn (fun q : G × E ↦ q.1 * e.symm q.2) (Prod.snd ⁻¹' e.target) :=
    continuous_fst.continuousOn.mul
      (e.continuousOn_symm.comp continuous_snd.continuousOn (mapsTo_preimage _ _))
  have hDD : IsOpen DD := hF.isOpen_inter_preimage (e.open_target.preimage continuous_snd)
    e.open_source
  set H : G × E → E := DD.piecewise (fun q ↦ e (q.1 * e.symm q.2)) Prod.snd with hHdef
  have hHm : Measurable H := ContinuousOn.measurable_piecewise
    (e.continuousOn.comp (hF.mono fun q hq ↦ hq.1) fun q hq ↦ hq.2)
    continuous_snd.continuousOn hDD.measurableSet
  set σ : E → ℝ≥0∞ := fun x ↦ ρ x / J x with hσdef
  have hσm : Measurable σ := hρm.div hJ
  set Bad : Set (G × E) := DD ∩ {q | σ (H q) ≠ σ q.2} with hBaddef
  have hBad : MeasurableSet Bad :=
    hDD.measurableSet.inter
      (measurableSet_eq_fun (hσm.comp hHm) (hσm.comp measurable_snd)).compl
  have hslice (g : G) : ν (Prod.mk g ⁻¹' Bad) = 0 := by
    have h := hσ g
    rw [ae_restrict_iff' (hD g).measurableSet, ae_iff] at h
    refine measure_mono_null (fun x hx ↦ ?_) h
    intro himp
    have hxD : x ∈ e.target ∩ e.symm ⁻¹' ((g * ·) ⁻¹' e.source) := hx.1
    apply hx.2
    change σ (H (g, x)) = σ x
    rw [hHdef, piecewise_eq_of_mem _ _ _ hx.1]
    exact himp hxD
  have hprod : μ.prod ν Bad = 0 :=
    (Measure.measure_prod_null hBad).2 (Eventually.of_forall hslice)
  have hfib : ∀ᵐ x ∂ν, μ ((fun g ↦ (g, x)) ⁻¹' Bad) = 0 := by
    rw [Measure.prod_apply_symm hBad,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hBad)] at hprod
    exact hprod
  -- a good base point in the target
  have hνT : ν e.target ≠ 0 := (e.open_target.measure_pos ν hne).ne'
  have : (ae (ν.restrict e.target)).NeBot :=
    ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
  obtain ⟨x₀, hx₀, hx₀T⟩ := ((ae_restrict_of_ae hfib).and (ae_restrict_mem hTm)).exists
  set c := σ x₀ with hcdef
  have hN : μ (e.source ∩ e ⁻¹' {y | σ y ≠ c}) = 0 := by
    have hfiber : (fun g ↦ (g, x₀)) ⁻¹' Bad =
        (fun g ↦ g * e.symm x₀) ⁻¹' (e.source ∩ e ⁻¹' {y | σ y ≠ c}) := by
      ext g
      constructor
      · rintro ⟨hq, hσq⟩
        refine ⟨hq.2, ?_⟩
        change σ (e (g * e.symm x₀)) ≠ σ x₀
        have : H (g, x₀) = e (g * e.symm x₀) := by rw [hHdef, piecewise_eq_of_mem _ _ _ hq]
        rwa [← this]
      · rintro ⟨hs, hσq⟩
        have hq : (g, x₀) ∈ DD := ⟨hx₀T, hs⟩
        refine ⟨hq, ?_⟩
        change σ (H (g, x₀)) ≠ σ x₀
        rw [hHdef, piecewise_eq_of_mem _ _ _ hq]
        exact hσq
    rw [← measure_preimage_mul_right μ (e.symm x₀) (e.source ∩ e ⁻¹' {y | σ y ≠ c}),
      ← hfiber]
    exact hx₀
  have hNν := (measure_source_inter_preimage_eq_zero_iff μ ν he {y | σ y ≠ c}).1 hN
  have hσc : ∀ᵐ x ∂(ν.restrict e.target), σ x = c := by
    rw [ae_restrict_iff' hTm, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hNν
    obtain ⟨hxT, hxc⟩ := not_imp.1 hx
    exact ⟨hxT, hxc⟩
  have hρc : ρ =ᵐ[ν.restrict e.target] c • J := by
    filter_upwards [hσc, ae_restrict_mem hTm] with x hx hxT
    change ρ x = c * J x
    rw [← hx, hσdef]
    exact (ENNReal.div_mul_cancel (hJ0 x hxT) (hJt x hxT)).symm
  have hmc : (μ.restrict e.source).map e = c • (ν.restrict e.target).withDensity J := by
    rw [← hm, withDensity_congr_ae hρc, withDensity_smul c hJ]
  have hpos : 0 < μ e.source := e.open_source.measure_pos μ ⟨_, e.map_target hx₀T⟩
  have hmT : (μ.restrict e.source).map e e.target = μ e.source := by
    have hsrc : e.source ∩ e ⁻¹' e.target = e.source :=
      inter_eq_left.2 fun h hh ↦ e.map_source hh
    rw [map_restrict_source_apply μ e hTm, hsrc]
  refine ⟨c, fun hc0 ↦ ?_, fun hct ↦ ?_, hmc⟩
  · rw [hmc, hc0, zero_smul, Measure.coe_zero, Pi.zero_apply] at hmT
    exact hpos.ne hmT
  · -- `J ν` charges the target, and `μ` is finite
    have hJT : ∫⁻ x in e.target, J x ∂ν ≠ 0 := by
      rw [Ne, lintegral_eq_zero_iff hJ, Filter.EventuallyEq, ae_restrict_iff' hTm]
      intro h
      refine (e.open_target.measure_pos ν hne).ne' (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 h))
      exact fun hJx ↦ hJ0 x hx (hJx hx)
    rw [hmc, hct, Measure.smul_apply, withDensity_apply _ hTm, Measure.restrict_restrict hTm,
      inter_self, smul_eq_mul, ENNReal.top_mul hJT] at hmT
    exact measure_ne_top μ e.source hmT.symm

end OpenPartialHomeomorph
