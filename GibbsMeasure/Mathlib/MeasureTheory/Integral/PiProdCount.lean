/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Kernel.CountableMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over finite products of a measure times counting measure

On `(G × J)^ι`, `J` finite with counting measure, an integrable function integrates to the
integral over `G^ι` of its sum over the discrete coordinates `j : ι → J`
(`integral_pi_prod_count`; `lintegral_pi_prod_count` for `ℝ≥0∞`-valued functions); and an
integral over `G^ι` is invariant under a reindexing of the factors by an equivalence `ι ≃ κ`
(`integral_pi_comp_equiv`, `lintegral_pi_comp_equiv`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {G E : Type*} [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- **An integral over `(G × J)^ι` is an integral over `G^ι` of a sum over `J^ι`.** -/
theorem integral_pi_prod_count [SigmaFinite μ] {J ι : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Fintype ι] [DecidableEq ι] {F : (ι → G × J) → E}
    (hF : Integrable F (Measure.pi fun _ ↦ μ.prod Measure.count)) :
    ∫ x, F x ∂(Measure.pi fun _ ↦ μ.prod Measure.count) =
      ∫ y, ∑ j : ι → J, F (fun i ↦ (y i, j i)) ∂(Measure.pi fun _ ↦ μ) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow G J ι (fun _ ↦ μ) (fun _ ↦ Measure.count)
  rw [Measure.pi_count] at hmp
  have hint : Integrable (fun p ↦ F ((MeasurableEquiv.arrowProdEquivProdArrow G J ι).symm p))
      ((Measure.pi fun _ ↦ μ).prod Measure.count) :=
    (hmp.symm.integrable_comp_emb
      (MeasurableEquiv.arrowProdEquivProdArrow G J ι).symm.measurableEmbedding).2 hF
  rw [← hmp.symm.integral_comp
    (MeasurableEquiv.arrowProdEquivProdArrow G J ι).symm.measurableEmbedding,
    integral_prod_symm _ hint,
    integral_fintype (μ := Measure.count) hint.integral_prod_right]
  have hj : ∀ j : ι → J, Integrable (fun y : ι → G ↦ F fun i ↦ (y i, j i))
      (Measure.pi fun _ ↦ μ) :=
    Measure.ae_count_iff.1 ((integrable_prod_iff' hint.aestronglyMeasurable).1 hint).1
  rw [integral_finsetSum _ fun j _ ↦ hj j]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- **A lower integral over `(G × J)^ι` is a lower integral over `G^ι` of a sum over `J^ι`.** -/
theorem lintegral_pi_prod_count [SigmaFinite μ] {J ι : Type*} [Fintype J] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Fintype ι] [DecidableEq ι] {F : (ι → G × J) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ ↦ μ.prod Measure.count) =
      ∫⁻ y, ∑ j : ι → J, F (fun i ↦ (y i, j i)) ∂(Measure.pi fun _ ↦ μ) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow G J ι (fun _ ↦ μ) (fun _ ↦ Measure.count)
  rw [Measure.pi_count] at hmp
  rw [← hmp.symm.lintegral_comp_emb
    (MeasurableEquiv.arrowProdEquivProdArrow G J ι).symm.measurableEmbedding,
    lintegral_prod (fun a ↦ F ((MeasurableEquiv.arrowProdEquivProdArrow G J ι).symm a))
      (hF.comp (MeasurableEquiv.arrowProdEquivProdArrow G J ι).symm.measurable).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [lintegral_count, tsum_fintype]
  rfl

omit [CompleteSpace E] in
/-- **Reindexing the factors of a power of a measure**:
`∫ f(y) dμ^ι(y) = ∫ f(i ↦ s (σ i)) dμ^κ(s)` for an equivalence `σ : ι ≃ κ`. -/
theorem integral_pi_comp_equiv [SigmaFinite μ] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι ≃ κ) (f : (ι → G) → E) :
    ∫ y, f y ∂(Measure.pi fun _ : ι ↦ μ) =
      ∫ s, f (fun i ↦ s (σ i)) ∂(Measure.pi fun _ : κ ↦ μ) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : κ ↦ μ) σ
  rw [← hmp.integral_comp']
  congr 1
  funext y
  congr 1
  funext i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- **Reindexing the factors of a power of a measure**, for lower integrals:
`∫⁻ f(y) dμ^ι(y) = ∫⁻ f(i ↦ s (σ i)) dμ^κ(s)` for an equivalence `σ : ι ≃ κ`. -/
theorem lintegral_pi_comp_equiv [SigmaFinite μ] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι ≃ κ) (f : (ι → G) → ℝ≥0∞) :
    ∫⁻ y, f y ∂(Measure.pi fun _ : ι ↦ μ) =
      ∫⁻ s, f (fun i ↦ s (σ i)) ∂(Measure.pi fun _ : κ ↦ μ) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : κ ↦ μ) σ
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft _ σ).measurableEmbedding]
  congr 1
  funext y
  congr 1
  funext i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

end MeasureTheory
