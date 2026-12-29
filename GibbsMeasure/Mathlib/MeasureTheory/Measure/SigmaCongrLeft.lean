/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.SigmaCongr

/-!
# Disjoint unions reindexed along a bijection of the index

`Equiv.sigmaCongrLeft κ : (Σ i', β (κ i')) ≃ Σ i, β i` is measurable both ways
(`MeasurableEquiv.sigmaCongrLeft`) and carries the disjoint-union measure of `ζ ∘ κ` to that of
`ζ` (`MeasureTheory.MeasurePreserving.sigmaCongrLeft`). With the fibrewise equivalences
`MeasurableEquiv.sigmaCongrRight` it relabels both the pieces of a disjoint union and their points
(`MeasurableEquiv.sigmaCongr`, `MeasureTheory.MeasurePreserving.sigmaCongr`): the class bijection
of two class systems of mirrors, each class carried to its image by a measure-preserving map.
-/

@[expose] public section

open MeasureTheory

namespace MeasurableEquiv

variable {ι ι' : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]

/-- **A disjoint union reindexed along a bijection of the index**: `⟨i', x⟩ ↦ ⟨κ i', x⟩`. -/
def sigmaCongrLeft (κ : ι' ≃ ι) : (Σ i', β (κ i')) ≃ᵐ Σ i, β i where
  toEquiv := Equiv.sigmaCongrLeft κ
  measurable_toFun := measurable_sigma_iff.2 fun i' ↦ measurable_sigmaMk (κ i')
  measurable_invFun := by
    refine measurable_sigma_iff.2 fun i ↦ ?_
    obtain ⟨i', rfl⟩ := κ.surjective i
    convert measurable_sigmaMk (β := fun i' ↦ β (κ i')) i' using 1
    funext x
    exact (Equiv.sigmaCongrLeft κ).symm_apply_apply ⟨i', x⟩

@[simp]
theorem sigmaCongrLeft_apply (κ : ι' ≃ ι) (z : Σ i', β (κ i')) :
    sigmaCongrLeft κ z = ⟨κ z.1, z.2⟩ :=
  rfl

variable {β' : ι' → Type*} [∀ i', MeasurableSpace (β' i')]

/-- **A disjoint union relabeled along a bijection of the index and of the pieces**:
`⟨i', x⟩ ↦ ⟨κ i', e i' x⟩`. -/
def sigmaCongr (κ : ι' ≃ ι) (e : ∀ i', β' i' ≃ᵐ β (κ i')) : (Σ i', β' i') ≃ᵐ Σ i, β i :=
  (sigmaCongrRight e).trans (sigmaCongrLeft κ)

@[simp]
theorem sigmaCongr_apply (κ : ι' ≃ ι) (e : ∀ i', β' i' ≃ᵐ β (κ i')) (z : Σ i', β' i') :
    sigmaCongr κ e z = ⟨κ z.1, e z.1 z.2⟩ :=
  rfl

end MeasurableEquiv

namespace MeasureTheory.MeasurePreserving

variable {ι ι' : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]

/-- **Reindexing a disjoint union preserves the disjoint-union measure**: the measure of `ζ ∘ κ`
is carried to that of `ζ` (`Measure.sum_comp_equiv`). -/
theorem sigmaCongrLeft (ζ : ∀ i, Measure (β i)) (κ : ι' ≃ ι) :
    MeasurePreserving (MeasurableEquiv.sigmaCongrLeft (β := β) κ)
      (Measure.sigma fun i' ↦ ζ (κ i')) (Measure.sigma ζ) := by
  refine ⟨(MeasurableEquiv.sigmaCongrLeft κ).measurable, ?_⟩
  rw [Measure.sigma, Measure.sigma,
    Measure.map_sum (MeasurableEquiv.sigmaCongrLeft κ).measurable.aemeasurable]
  conv_rhs => rw [← Measure.sum_comp_equiv κ]
  congr 1
  funext i'
  rw [Measure.map_map (MeasurableEquiv.sigmaCongrLeft κ).measurable (measurable_sigmaMk i')]
  rfl

variable {β' : ι' → Type*} [∀ i', MeasurableSpace (β' i')]

/-- **Relabeling a disjoint union by measure-preserving pieces preserves the disjoint-union
measure** (`sigmaCongrRight`, `sigmaCongrLeft`). -/
theorem sigmaCongr {ζ' : ∀ i', Measure (β' i')} {ζ : ∀ i, Measure (β i)} (κ : ι' ≃ ι)
    (e : ∀ i', β' i' ≃ᵐ β (κ i')) (he : ∀ i', MeasurePreserving (e i') (ζ' i') (ζ (κ i'))) :
    MeasurePreserving (MeasurableEquiv.sigmaCongr κ e) (Measure.sigma ζ') (Measure.sigma ζ) :=
  (sigmaCongrLeft ζ κ).comp (MeasurePreserving.sigmaCongrRight e he)

end MeasureTheory.MeasurePreserving
