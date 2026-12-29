/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Kernel.ExponentialMoment
public import GibbsMeasure.Model.LatticeGauge.LargeField.ReferenceLaw
public import GibbsMeasure.Model.LatticeGauge.SmearedAction
public import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Source insertions in the frozen large-field step

The existing `largeFieldStep` restricts the fine field before applying the block average.
Its bounded test integrals are finite sums of fixed-kernel expectations. Exponential source
insertions in these expectations are entire, and their complex mass is preserved when the
frozen fine-field outcomes partition the input space. At real sources the same expression is
the test integral of the original step applied to the ordinary positive tilted input measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LatticeGauge.LargeField

variable {Y X F O ι : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace F]
  [Fintype ι] {μ : Measure Y}

/-- A normalized product resampling is a Markov kernel on the existing field space. -/
theorem isMarkovKernel_productKernel (lam : Measure F) [SFinite lam]
    {r : X → F → ℝ≥0∞} (hr : Measurable (Function.uncurry r)) {θ : X → F → X}
    (hθ : Measurable (Function.uncurry θ)) (hnorm : ∀ x, ∫⁻ ξ, r x ξ ∂lam = 1) :
    IsMarkovKernel (productKernel lam r θ) :=
  ⟨fun x ↦ ⟨productKernel_apply_univ lam hr hθ (hnorm x)⟩⟩

/-- Bounded test integrals of the complete step, with outcomes in the fine input variable. -/
theorem integral_largeFieldStep [IsFiniteMeasure μ] {M : Y → X} (hM : Measurable M)
    (os : Finset O) (E : O → Set Y) (lam : O → Measure F) [∀ o, SFinite (lam o)]
    {r : O → X → F → ℝ≥0∞} (hr : ∀ o, Measurable (Function.uncurry (r o)))
    {θ : O → X → F → X} (hθ : ∀ o, Measurable (Function.uncurry (θ o)))
    (hnorm : ∀ o ∈ os, ∀ x, ∫⁻ ξ, r o x ξ ∂lam o = 1)
    {f : X → ℂ} (hfm : StronglyMeasurable f) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, f x ∂largeFieldStep M os E lam r θ μ) =
      ∑ o ∈ os, ∫ y in E o, ∫ x, f x ∂productKernel (lam o) (r o) (θ o) (M y) ∂μ := by
  have hFi (o : O) (ho : o ∈ os) :
      Integrable f (((μ.restrict (E o)).map M).bind (productKernel (lam o) (r o) (θ o))) := by
    have := isMarkovKernel_productKernel (lam o) (hr o) (hθ o) (hnorm o ho)
    exact Integrable.of_bound hfm.aestronglyMeasurable C (ae_of_all _ hf)
  rw [largeFieldStep, integral_finsetSum_measure hFi]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [Measure.integral_bind (hFi o ho),
    integral_map hM.aemeasurable hfm.integral_kernel.aestronglyMeasurable]

/-- A positive real tilt commutes with the test-integral formula for the same frozen step. -/
theorem integral_largeFieldStep_withDensity_ofReal {M : Y → X} (hM : Measurable M)
    (os : Finset O) {E : O → Set Y} (hE : ∀ o ∈ os, MeasurableSet (E o))
    (lam : O → Measure F) [∀ o, SFinite (lam o)]
    {r : O → X → F → ℝ≥0∞} (hr : ∀ o, Measurable (Function.uncurry (r o)))
    {θ : O → X → F → X} (hθ : ∀ o, Measurable (Function.uncurry (θ o)))
    (hnorm : ∀ o ∈ os, ∀ x, ∫⁻ ξ, r o x ξ ∂lam o = 1)
    {w : Y → ℝ} (hw : Integrable w μ) (hw0 : ∀ᵐ y ∂μ, 0 ≤ w y)
    {f : X → ℂ} (hfm : StronglyMeasurable f) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, f x ∂largeFieldStep M os E lam r θ
      (μ.withDensity (fun y ↦ ENNReal.ofReal (w y)))) =
      ∑ o ∈ os, ∫ y in E o,
        (w y : ℂ) * ∫ x, f x ∂productKernel (lam o) (r o) (θ o) (M y) ∂μ := by
  have : IsFiniteMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (w y))) :=
    isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  rw [integral_largeFieldStep hM os E lam hr hθ hnorm hfm hf]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [restrict_withDensity (hE o ho)]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun y ↦ ENNReal.ofReal (w y))
    (ENNReal.measurable_ofReal.comp_aemeasurable hw.restrict.aemeasurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae ((ae_restrict_of_ae hw0).mono fun y hy ↦ by
    simp [ENNReal.toReal_ofReal hy, Complex.real_smul])

/-- The frozen complete step is entire in arbitrary exponentially integrable complex sources. -/
theorem analyticOnNhd_integral_exp_largeFieldStep {M : Y → X} (hM : Measurable M)
    (os : Finset O) (E : O → Set Y) (lam : O → Measure F) [∀ o, SFinite (lam o)]
    {r : O → X → F → ℝ≥0∞} (hr : ∀ o, Measurable (Function.uncurry (r o)))
    {θ : O → X → F → X} (hθ : ∀ o, Measurable (Function.uncurry (θ o)))
    (hnorm : ∀ o ∈ os, ∀ x, ∫⁻ ξ, r o x ξ ∂lam o = 1)
    {V : ι → Y → ℂ} (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun y ↦ Real.exp (R * ∑ i, ‖V i y‖)) μ)
    {f : X → ℂ} (hfm : StronglyMeasurable f) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ ∑ o ∈ os, ∫ y in E o,
      (∫ x, f x ∂productKernel (lam o) (r o) (θ o) (M y)) *
        Complex.exp (∑ i, z i * V i y) ∂μ) univ := by
  refine Finset.analyticOnNhd_fun_sum _ fun o ho ↦ ?_
  have := isMarkovKernel_productKernel (lam o) (hr o) (hθ o) (hnorm o ho)
  exact Kernel.analyticOnNhd_integral_exp_apply
    ((productKernel (lam o) (r o) (θ o)).comap M hM)
    (fun i ↦ (hV i).restrict) (fun R hR ↦ (hi R hR).restrict) hfm hf

/-- Every mixed derivative of a sourced frozen step has the exact product insertion. -/
theorem iteratedFDeriv_integral_exp_largeFieldStep {M : Y → X} (hM : Measurable M)
    (os : Finset O) (E : O → Set Y) (lam : O → Measure F) [∀ o, SFinite (lam o)]
    {r : O → X → F → ℝ≥0∞} (hr : ∀ o, Measurable (Function.uncurry (r o)))
    {θ : O → X → F → X} (hθ : ∀ o, Measurable (Function.uncurry (θ o)))
    (hnorm : ∀ o ∈ os, ∀ x, ∫⁻ ξ, r o x ξ ∂lam o = 1)
    {V : ι → Y → ℂ} (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun y ↦ Real.exp (R * ∑ i, ‖V i y‖)) μ)
    {f : X → ℂ} (hfm : StronglyMeasurable f) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C)
    (n : ℕ) (z : ι → ℂ) (m : Fin n → ι → ℂ) :
    iteratedFDeriv ℂ n (fun z : ι → ℂ ↦ ∑ o ∈ os, ∫ y in E o,
      (∫ x, f x ∂productKernel (lam o) (r o) (θ o) (M y)) *
        Complex.exp (∑ i, z i * V i y) ∂μ) z m =
      ∑ o ∈ os, ∫ y in E o,
        ((∫ x, f x ∂productKernel (lam o) (r o) (θ o) (M y)) *
          ∏ j, ∑ i, m j i * V i y) * Complex.exp (∑ i, z i * V i y) ∂μ := by
  have ha (o : O) (ho : o ∈ os) :=
    isMarkovKernel_productKernel (lam o) (hr o) (hθ o) (hnorm o ho)
  rw [iteratedFDeriv_fun_sum_apply (fun o ho ↦ ?_)]
  · simp only [sum_apply]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    have := ha o ho
    exact Kernel.iteratedFDeriv_integral_exp_apply
        ((productKernel (lam o) (r o) (θ o)).comap M hM)
        (fun i ↦ (hV i).restrict) (fun R hR ↦ (hi R hR).restrict) hfm hf n z m
  · have := ha o ho
    exact (Kernel.analyticOnNhd_integral_exp_apply
      ((productKernel (lam o) (r o) (θ o)).comap M hM)
      (fun i ↦ (hV i).restrict) (fun R hR ↦ (hi R hR).restrict) hfm hf z
      (mem_univ z)).contDiffAt

/-- The entire sourced mass is preserved by the same frozen outcome decomposition. -/
theorem integral_exp_largeFieldStep_one {M : Y → X} (os : Finset O) {E : O → Set Y}
    (hE : ∀ o ∈ os, MeasurableSet (E o))
    (hdisj : (os : Set O).PairwiseDisjoint E) (hcover : ∀ y, ∃ o ∈ os, y ∈ E o)
    (lam : O → Measure F) [∀ o, SFinite (lam o)]
    {r : O → X → F → ℝ≥0∞} (hr : ∀ o, Measurable (Function.uncurry (r o)))
    {θ : O → X → F → X} (hθ : ∀ o, Measurable (Function.uncurry (θ o)))
    (hnorm : ∀ o ∈ os, ∀ x, ∫⁻ ξ, r o x ξ ∂lam o = 1)
    {V : ι → Y → ℂ} (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun y ↦ Real.exp (R * ∑ i, ‖V i y‖)) μ)
    (z : ι → ℂ) :
    (∑ o ∈ os, ∫ y in E o,
      (∫ _x, (1 : ℂ) ∂productKernel (lam o) (r o) (θ o) (M y)) *
        Complex.exp (∑ i, z i * V i y) ∂μ) =
      ∫ y, Complex.exp (∑ i, z i * V i y) ∂μ := by
  have he := integrable_mul_exp_sum_of_integrable_exp_norm
    (w := fun _ : Y ↦ (1 : ℂ)) aestronglyMeasurable_const hV
    (fun R hR ↦ by simpa using hi R hR) z
  have hmass (o : O) (ho : o ∈ os) : ∀ y,
      (∫ _x, (1 : ℂ) ∂productKernel (lam o) (r o) (θ o) (M y)) = 1 := by
    have := isMarkovKernel_productKernel (lam o) (hr o) (hθ o) (hnorm o ho)
    intro y
    simp
  have hU : (⋃ o ∈ os, E o) = univ := eq_univ_of_forall fun y ↦ by
    obtain ⟨o, ho, hy⟩ := hcover y
    exact mem_iUnion₂.mpr ⟨o, ho, hy⟩
  calc
    _ = ∑ o ∈ os, ∫ y in E o, Complex.exp (∑ i, z i * V i y) ∂μ := by
      exact Finset.sum_congr rfl fun o ho ↦ by simp only [hmass o ho, one_mul]
    _ = _ := by
      rw [← integral_biUnion_finset os hE hdisj
        (fun o _ ↦ by simpa only [one_mul] using he.integrableOn), hU, setIntegral_univ]

section NormalizedReference

variable {G K : Type*} [One G] [MeasurableSpace G] [Fintype K] [DecidableEq K]
  (ν : Measure G)
  {M : Y → (K → G)} (hM : Measurable M) (os : Finset O) (E : O → Set Y)
  (Λ T : O → Finset K) [∀ o, SFinite (islandSlice ν (Λ o) (T o))]
  {C : Set G} (hC : MeasurableSet C)
  {S : O → (K → G) → (K → G) → ℝ} (hSm : ∀ o, Measurable (Function.uncurry (S o)))
  (hZ0 : ∀ o ∈ os, ∀ x, referenceNormalizer ν (Λ o) (T o) C (S o x) ≠ 0)
  (hZt : ∀ o ∈ os, ∀ x, referenceNormalizer ν (Λ o) (T o) C (S o x) ≠ ∞)

include hM hC hSm hZ0 hZt in
/-- Entire complex source insertion in the actual normalized reference resampling. -/
theorem analyticOnNhd_integral_exp_referenceStep_of_normalizer {V : ι → Y → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun y ↦ Real.exp (R * ∑ i, ‖V i y‖)) μ)
    {f : (K → G) → ℂ} (hfm : StronglyMeasurable f) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ ∑ o ∈ os, ∫ y in E o,
      (∫ x, f x ∂productKernel (islandSlice ν (Λ o) (T o))
        (fun x ξ ↦ referenceWeight (Λ o) C (S o x) ξ /
          referenceNormalizer ν (Λ o) (T o) C (S o x)) (islandPlace (Λ o)) (M y)) *
        Complex.exp (∑ i, z i * V i y) ∂μ) univ :=
  analyticOnNhd_integral_exp_largeFieldStep hM os E _
    (fun o ↦ measurable_referenceWeight_div_of_measurableSet ν hC (hSm o))
    (fun o ↦ measurable_islandPlace (Λ o))
    (fun o ho x ↦ lintegral_referenceWeight_div_of_normalizer ν (Λ o) (T o) C
      (S o x) (hZ0 o ho x) (hZt o ho x)) hV hi hfm hf

include hM hC hSm hZ0 hZt in
/-- For real sources the same reference-step integral is the ordinary positive tilted step. -/
theorem integral_referenceStep_withDensity_ofReal_of_normalizer
    [IsProbabilityMeasure ν] (hE : ∀ o ∈ os, MeasurableSet (E o))
    {w : Y → ℝ} (hw : Integrable w μ) (hw0 : ∀ᵐ y ∂μ, 0 ≤ w y)
    {f : (K → G) → ℂ} (hfm : StronglyMeasurable f) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, f x ∂referenceStep ν M os E Λ T C S
      (μ.withDensity (fun y ↦ ENNReal.ofReal (w y)))) =
      ∑ o ∈ os, ∫ y in E o, (w y : ℂ) *
        ∫ x, f x ∂productKernel (islandSlice ν (Λ o) (T o))
          (fun x ξ ↦ referenceWeight (Λ o) C (S o x) ξ /
            referenceNormalizer ν (Λ o) (T o) C (S o x)) (islandPlace (Λ o)) (M y) ∂μ :=
  integral_largeFieldStep_withDensity_ofReal hM os hE _
    (fun o ↦ measurable_referenceWeight_div_of_measurableSet ν hC (hSm o))
    (fun o ↦ measurable_islandPlace (Λ o))
    (fun o ho x ↦ lintegral_referenceWeight_div_of_normalizer ν (Λ o) (T o) C
      (S o x) (hZ0 o ho x) (hZt o ho x)) hw hw0 hfm hf

end NormalizedReference

section Reference

variable {G K : Type*} [One G] [MeasurableSpace G] [TopologicalSpace G]
  [OpensMeasurableSpace G] [Fintype K] [DecidableEq K]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
  {M : Y → (K → G)} (hM : Measurable M) (os : Finset O) (E : O → Set Y)
  (Λ T : O → Finset K) {C : Set G} (hC : IsOpen C) (h1 : (1 : G) ∈ C)
  {S : O → (K → G) → (K → G) → ℝ} (hSm : ∀ o, Measurable (Function.uncurry (S o)))
  (hS : ∀ o x ξ, 0 ≤ S o x ξ)

include hM hC h1 hSm hS in
/-- Entire complex source insertion in the actual normalized reference resampling. -/
theorem analyticOnNhd_integral_exp_referenceStep {V : ι → Y → ℂ}
    (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hi : ∀ R : ℝ, 0 ≤ R → Integrable (fun y ↦ Real.exp (R * ∑ i, ‖V i y‖)) μ)
    {f : (K → G) → ℂ} (hfm : StronglyMeasurable f) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ ∑ o ∈ os, ∫ y in E o,
      (∫ x, f x ∂productKernel (islandSlice ν (Λ o) (T o))
        (fun x ξ ↦ referenceWeight (Λ o) C (S o x) ξ /
          referenceNormalizer ν (Λ o) (T o) C (S o x)) (islandPlace (Λ o)) (M y)) *
        Complex.exp (∑ i, z i * V i y) ∂μ) univ :=
  analyticOnNhd_integral_exp_referenceStep_of_normalizer ν hM os E Λ T hC.measurableSet hSm
    (fun o _ _ ↦ (referenceNormalizer_pos ν (Λ o) (T o) hC h1
      ((hSm o).comp measurable_prodMk_left)).ne')
    (fun o _ x ↦ ((referenceNormalizer_le_one ν (Λ o) (T o) C (hS o x)).trans_lt
      ENNReal.one_lt_top).ne) hV hi hfm hf

include hM hC h1 hSm hS in
/-- For real sources the same reference-step integral is the ordinary positive tilted step. -/
theorem integral_referenceStep_withDensity_ofReal (hE : ∀ o ∈ os, MeasurableSet (E o))
    {w : Y → ℝ} (hw : Integrable w μ) (hw0 : ∀ᵐ y ∂μ, 0 ≤ w y)
    {f : (K → G) → ℂ} (hfm : StronglyMeasurable f) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    (∫ x, f x ∂referenceStep ν M os E Λ T C S
      (μ.withDensity (fun y ↦ ENNReal.ofReal (w y)))) =
      ∑ o ∈ os, ∫ y in E o, (w y : ℂ) *
        ∫ x, f x ∂productKernel (islandSlice ν (Λ o) (T o))
          (fun x ξ ↦ referenceWeight (Λ o) C (S o x) ξ /
            referenceNormalizer ν (Λ o) (T o) C (S o x)) (islandPlace (Λ o)) (M y) ∂μ :=
  integral_referenceStep_withDensity_ofReal_of_normalizer ν hM os E Λ T hC.measurableSet hSm
    (fun o _ _ ↦ (referenceNormalizer_pos ν (Λ o) (T o) hC h1
      ((hSm o).comp measurable_prodMk_left)).ne')
    (fun o _ x ↦ ((referenceNormalizer_le_one ν (Λ o) (T o) C (hS o x)).trans_lt
      ENNReal.one_lt_top).ne) hE hw hw0 hfm hf

end Reference

end LatticeGauge.LargeField

namespace LatticeGauge

variable {G n ι : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] [Fintype n] [DecidableEq n] [Fintype ι] {d N : ℕ} [NeZero N]
  (ρ : G →* Matrix.unitaryGroup n ℂ)
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)

include hρ in
/-- The existing Wilson action observables have every absolute exponential moment on a
finite input measure. The bound uses the source's plaquette costs and barycentres. -/
theorem integrable_exp_sum_norm_smearedAction
    {μ : Measure (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G)}
    [IsFiniteMeasure μ] (ε : ℝ) (v : ι → (Fin (d + 1) → ℝ) → ℝ)
    (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun U ↦ Real.exp (R * ∑ i, ‖(smearedAction ρ ε N (v i) U : ℂ)‖)) μ := by
  let B (i : ι) := ∑ p : LatticePlaquette (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)),
    |periodise (ε * (2 * N)) (v i) (rectBarycentre (𝔫 := fun _ ↦ 2 * N) ε p)| *
      (2 * Fintype.card n)
  have hB (i : ι) (U) : ‖(smearedAction ρ ε N (v i) U : ℂ)‖ ≤ B i := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_smearedAction_le ρ ε (v i) U
  refine Integrable.of_bound
    (Real.continuous_exp.comp_aestronglyMeasurable
      ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_smearedAction ρ hρ ε (v i))).aestronglyMeasurable).norm).const_mul R))
    (Real.exp (R * ∑ i, B i)) (ae_of_all _ fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hB i U) hR)

include hρ in
/-- The printed Wilson sources can be inserted through any frozen Markov transition,
including the normalized reference kernels, without a new observable or partition function. -/
theorem analyticOnNhd_integral_exp_smearedAction {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G)}
    [IsFiniteMeasure μ]
    (P : Kernel (LatticeLink (Fin (d + 1) → ZMod (2 * N)) (Fin (d + 1)) → G) Z)
    [IsMarkovKernel P] (ε : ℝ) (v : ι → (Fin (d + 1) → ℝ) → ℝ)
    {f : Z → ℂ} (hfm : StronglyMeasurable f) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ ↦ ∫ U,
      (∫ x, f x ∂P U) * Complex.exp (∑ i, z i * smearedAction ρ ε N (v i) U) ∂μ) univ :=
  Kernel.analyticOnNhd_integral_exp_apply P
    (fun i ↦ (Complex.continuous_ofReal.measurable.comp
      (measurable_smearedAction ρ hρ ε (v i))).aestronglyMeasurable)
    (integrable_exp_sum_norm_smearedAction ρ hρ ε v) hfm hf

end LatticeGauge
