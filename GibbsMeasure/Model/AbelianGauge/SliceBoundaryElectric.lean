/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundarySupport
public import GibbsMeasure.Model.AbelianGauge.SliceProjectedHeat
public import GibbsMeasure.Model.AbelianGauge.SliceMagneticCharacter

/-!
# Electric operators on included slice fibres

Zero extension of finite fibres intertwines slice translations, integrable twisted
electric operators and normalized gauge projections with the restricted charges.
The normalized projected operator retains its gauge volume, and magnetic curvature
characters restrict unchanged. All operators act on the existing product L² spaces
with their original quotient measure. Insertion localisation, square roots and cyclic
trace compression remain separate steps toward the source mixed trace.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain Matrix RandomField
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace AbelianGauge

variable {X ι I J : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
  {e : ι → X} {r : ℝ} {k : ℕ}

/-- Spatial translations preserve every included family of finite slice fibres. -/
theorem sliceTranslation_comp_fibreEmbedding (hr : 0 < r) (emb : J ↪ I)
    (y : Configuration e r k) :
    (sliceTranslation I hr y).val ∘L Lp.fibreEmbedding emb =
      Lp.fibreEmbedding emb ∘L (sliceTranslation J hr y).val := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  exact Lp.compMeasurePreserving_comp_fibreEmbedding (measurePreserving_add_right hr y) emb

section Electric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Every integrable electric symbol restricts to the same operator on included fibres,
with the identical twist parameter. -/
theorem twistedOp_sliceElectric_comp_fibreEmbedding (hr : 0 < r) (emb : J ↪ I)
    (L : V →ₗ[ℝ] CubicalCell X ι k → ℝ) {ν : Measure V} {h : V → ℂ}
    (hh : Integrable h ν) (ξ : V) :
    Lp.twistedOp ν h (sliceElectric e I hr L) ξ ∘L Lp.fibreEmbedding emb =
      Lp.fibreEmbedding emb ∘L Lp.twistedOp ν h (sliceElectric e J hr L) ξ := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have hc : Continuous fun v : V ↦ ((Real.fourierChar ⟪v, ξ⟫ : Circle) : ℂ) := by fun_prop
  have hI := Lp.weakIntegrable_smul_twist hh
    (norm_sliceElectric_le (e := e) (I := I) (L := L) hr)
    (stronglyMeasurable_inner_sliceElectric (e := e) (I := I) (L := L) hr)
    hc (fun v ↦ Lp.norm_fourierChar_coe_le _)
  have hJ := Lp.weakIntegrable_smul_twist hh
    (norm_sliceElectric_le (e := e) (I := J) (L := L) hr)
    (stronglyMeasurable_inner_sliceElectric (e := e) (I := J) (L := L) hr)
    hc (fun v ↦ Lp.norm_fourierChar_coe_le _)
  rw [Lp.twistedOp, Lp.twistedOp, ContinuousLinearMap.weakIntegral_comp hI,
    ContinuousLinearMap.comp_weakIntegral hJ]
  congr 1
  funext v
  ext g : 1
  let a : ℂ := h v * ((Real.fourierChar ⟪v, ξ⟫ : Circle) : ℂ)
  change a • (sliceTranslation I hr (realShift e r k (L v))).val
      (Lp.fibreEmbedding emb g) =
    Lp.fibreEmbedding emb (a • (sliceTranslation J hr (realShift e r k (L v))).val g)
  exact (congrArg (a • ·) (DFunLike.congr_fun
    (sliceTranslation_comp_fibreEmbedding hr emb (realShift e r k (L v))) g)).trans
      ((Lp.fibreEmbedding emb).map_smul a _).symm

end Electric

/-- The actual magnetic curvature character restricts unchanged on every included fibre,
in every flux sector and for every real magnetic cochain. -/
theorem mul_char_fieldStrength_comp_fibreEmbedding (hr : 0 < r) (emb : J ↪ I)
    (β : CubicalCell X ι (k + 1) →₀ ℝ) :
    Lp.mulOfMemLpTop 2 (sliceMeasure e r k I)
      (fun p ↦ char β (fieldStrength e r k p.1)) (memLp_top_char_fieldStrength β _) ∘L
        Lp.fibreEmbedding emb =
      Lp.fibreEmbedding emb ∘L Lp.mulOfMemLpTop 2 (sliceMeasure e r k J)
        (fun p ↦ char β (fieldStrength e r k p.1)) (memLp_top_char_fieldStrength β _) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have hm : MemLp (fun c ↦ char β (fieldStrength e r k c)) ∞
      (volume : Measure (Configuration e r k)) :=
    Lp.memLp_top_of_norm_le
      ((char β).continuous.measurable.comp measurable_fieldStrength).aestronglyMeasurable
      (fun c ↦ (norm_char_apply β _).le)
  exact Lp.mulOfMemLpTop_comp_fst_comp_fibreEmbedding emb _ hm

variable [DecidableEq I] [DecidableEq J]

/-- The normalized gauge projection restricts to the same compact gauge average with
the included occupation charges. The factor `r⁻ᵛ` is unchanged. -/
theorem sliceGaugeProjection_comp_fibreEmbedding (hr : 0 < r) (emb : J ↪ I)
    (ζ : I → CubicalCell X ι k → ℤ) :
    sliceGaugeProjection e r k I hr ζ ∘L Lp.fibreEmbedding emb =
      Lp.fibreEmbedding emb ∘L sliceGaugeProjection e r k J hr (ζ ∘ emb) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  let ν := volume.restrict (Set.univ.pi fun _ : CubicalCell X ι k ↦ Set.Ico (0 : ℝ) r)
  let w := fun i a ↦ (((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) *
    gaugeCharacter r (ζ i) a
  let A := fun a ↦ Lp.fibreMatrix (E := ℂ) (μ :=
      (volume : Measure (Configuration e r (k + 1)))) (diagonal fun i ↦ w i a) ∘L
    (sliceTranslation I hr (-realShift e r (k + 1) (coboundary e k a))).val
  let B := fun a ↦ Lp.fibreMatrix (E := ℂ) (μ :=
      (volume : Measure (Configuration e r (k + 1)))) (diagonal fun j ↦ w (emb j) a) ∘L
    (sliceTranslation J hr (-realShift e r (k + 1) (coboundary e k a))).val
  have hA : ContinuousLinearMap.WeakIntegrable A ν :=
    weakIntegrable_fibreMatrix_diagonal_sliceTranslation hr
      (measurable_neg_realShift_coboundary (e := e) hr)
      (fun i ↦ integrable_inv_mul_gaugeCharacter hr (ζ i))
  have hB : ContinuousLinearMap.WeakIntegrable B ν :=
    weakIntegrable_fibreMatrix_diagonal_sliceTranslation hr
      (measurable_neg_realShift_coboundary (e := e) hr)
      (fun j ↦ integrable_inv_mul_gaugeCharacter hr (ζ (emb j)))
  change ContinuousLinearMap.weakIntegral ν A ∘L Lp.fibreEmbedding emb =
    Lp.fibreEmbedding emb ∘L ContinuousLinearMap.weakIntegral ν B
  rw [ContinuousLinearMap.weakIntegral_comp hA, ContinuousLinearMap.comp_weakIntegral hB]
  congr 1
  funext a
  ext g : 1
  let y := -realShift e r (k + 1) (coboundary e k a)
  let D := Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e r (k + 1))))
    (diagonal fun i ↦ w i a)
  change D ((sliceTranslation I hr y).val (Lp.fibreEmbedding emb g)) =
    Lp.fibreEmbedding emb (Lp.fibreMatrix (E := ℂ)
      (diagonal fun j ↦ w (emb j) a) ((sliceTranslation J hr y).val g))
  exact (congrArg D (DFunLike.congr_fun
    (sliceTranslation_comp_fibreEmbedding hr emb y) g)).trans
      (DFunLike.congr_fun (Lp.fibreMatrix_diagonal_comp_fibreEmbedding
        (μ := (volume : Measure (Configuration e r (k + 1)))) emb (fun i ↦ w i a))
          ((sliceTranslation J hr y).val g))

/-- The normalized projected electric operator restricts to the identical symbol and
gauge-volume factor on included occupations. Gaussian choices give `K_{β,S}`. -/
theorem normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection_comp_fibreEmbedding
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hr : 0 < r) (emb : J ↪ I) (L : V →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ)
    {ν : Measure V} {h : V → ℂ} (hh : Integrable h ν) (ξ : V)
    (ζ : I → CubicalCell X ι k → ℤ) :
    (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) •
      (Lp.twistedOp ν h (sliceElectric e I hr L) ξ ∘L
        sliceGaugeProjection e r k I hr ζ)) ∘L Lp.fibreEmbedding emb =
      Lp.fibreEmbedding emb ∘L
        (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) •
          (Lp.twistedOp ν h (sliceElectric e J hr L) ξ ∘L
            sliceGaugeProjection e r k J hr (ζ ∘ emb))) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  let a : ℂ := ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ)
  let G := Lp.twistedOp ν h (sliceElectric e I hr L) ξ
  let P := sliceGaugeProjection e r k J hr (ζ ∘ emb)
  ext g : 1
  change a • G (sliceGaugeProjection e r k I hr ζ (Lp.fibreEmbedding emb g)) =
    Lp.fibreEmbedding emb (a • Lp.twistedOp ν h (sliceElectric e J hr L) ξ (P g))
  exact (congrArg (fun z ↦ a • G z) (DFunLike.congr_fun
    (sliceGaugeProjection_comp_fibreEmbedding hr emb ζ) g)).trans
      ((congrArg (a • ·) (DFunLike.congr_fun
        (twistedOp_sliceElectric_comp_fibreEmbedding hr emb L hh ξ) (P g))).trans
          ((Lp.fibreEmbedding emb).map_smul a _).symm)

end AbelianGauge
