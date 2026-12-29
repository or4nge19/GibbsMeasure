/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.CommonFibre
public import GibbsMeasure.Model.LatticeGauge.LargeField.Representation
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# The complete step `ρ_{k+1} = 𝐑 𝐓 ρ_k` on fixed-skeleton representations

The step of T. Bałaban's large-field renormalisation (CMP 119 (1988) 243, (2.18), §3;
CMP 122 (1989) 175, (0.3), (1.100)) maps the effective measure `ρ_k`
by the block average (`𝐓`), splits it by the outcomes of the decompositions of unity of the
step, and resamples, outcome by outcome, the variables of the islands with a normalised
reference law (`𝐑`). This file proves that the step preserves the fixed-skeleton
representations (CMP 119 (2.18) in measure form, `IsSkeletonRepresentation`) and the mass. The
small-field half, read from the small-field step on domains, is
`SmallFieldStepOnDomains.smallFieldDensity` (`…LargeField.DomainStepStatement`).

* `productKernel λ r θ`: the kernel `y ↦ (λ.withDensity (r y)).map (θ y)` of a resampling with
  fibre measure `λ`, density `r` and placement `θ` (`productKernel_apply`).
* `largeFieldStep`: `∑_o ((ρ.restrict A_o).map M).bind (productKernel λ_o r_o θ_o)`. The outcomes
  `A_o` are tests on the fine field, as the characteristic functions of CMP 119 (3.2)–(3.16):
  the step restricts before it averages (research note rs20 (R7.8)–(R7.11): a fine test need
  not be a function of the average, R20-27). Coarse tests are `A_o = M⁻¹ E_o`
  (`largeFieldStep_preimage`).
* **The step on representations** (`IsSkeletonRepresentation.largeFieldStep`): if `ρ z` has a
  fixed-skeleton representation with labels `h ∈ s`, the step has one with labels
  `(h, o) ∈ s ×ˢ os`, skeletons `κ_h|_{π_h⁻¹ A_o} ⊗ λ_o`, weights `w_h ⊗ r_o` and placements
  `θ_o ∘ M ∘ π_h`; the parts are `IsSkeletonRepresentation.restrict` (the outcomes),
  `IsSkeletonRepresentation.map` (`𝐓`) and `IsSkeletonRepresentation.bind`
  (`𝐑`, by `MeasureTheory.Measure.bind_map_withDensity_eq`). It is again a fixed-skeleton
  representation, so the positivity dichotomy holds after the step
  (`IsSkeletonRepresentation.pos_or_eq_zero`).
* **Mass** (`largeFieldStep_apply_univ`): if the outcomes partition the fine fields and every
  resampling is normalised, the step preserves the mass (CMP 122a (0.4), (1.102)).
* **A log-density gives the density** (`rnDeriv_eq_ofReal_exp_of_log_eq`), the step from the
  small-field step on domains to its density form (`SmallFieldStepOnDomains.smallFieldDensity`,
  `…LargeField.DomainStepStatement`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LatticeGauge.LargeField

variable {Y X F : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace F]

/-! ### Resampling kernels -/

/-- **The kernel of a resampling** with fibre measure `λ`, density `r` and placement `θ`:
`y ↦ (λ.withDensity (r y)).map (θ y)` when `r` and `θ` are jointly measurable, `0` otherwise. -/
noncomputable def productKernel (lam : Measure F) [SFinite lam] (r : Y → F → ℝ≥0∞)
    (θ : Y → F → X) : Kernel Y X :=
  @dite _ (Measurable (Function.uncurry r) ∧ Measurable (Function.uncurry θ)) (Classical.dec _)
    (fun h ↦ ⟨fun y ↦ (lam.withDensity (r y)).map (θ y), by
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      have hθA : MeasurableSet (Function.uncurry θ ⁻¹' A) := h.2 hA
      have hf : Measurable ((Function.uncurry θ ⁻¹' A).indicator (Function.uncurry r)) :=
        h.1.indicator hθA
      have hmeas : Measurable fun y ↦ ∫⁻ ξ,
          (Function.uncurry θ ⁻¹' A).indicator (Function.uncurry r) (y, ξ) ∂lam :=
        hf.lintegral_prod_right'
      convert hmeas using 1
      funext y
      have hθy : Measurable (θ y) := h.2.comp measurable_prodMk_left
      rw [Measure.map_apply hθy hA, withDensity_apply _ (hθy hA), ← lintegral_indicator (hθy hA)]
      rfl⟩) fun _ ↦ 0

theorem productKernel_apply (lam : Measure F) [SFinite lam] {r : Y → F → ℝ≥0∞}
    (hr : Measurable (Function.uncurry r)) {θ : Y → F → X} (hθ : Measurable (Function.uncurry θ))
    (y : Y) : productKernel lam r θ y = (lam.withDensity (r y)).map (θ y) := by
  rw [productKernel, dite_eq_left_of_eq_true (eq_true ⟨hr, hθ⟩)]
  rfl

/-- **A normalised resampling is Markov**: if `∫ r y dλ = 1`, the kernel has mass one at `y`. -/
theorem productKernel_apply_univ (lam : Measure F) [SFinite lam] {r : Y → F → ℝ≥0∞}
    (hr : Measurable (Function.uncurry r)) {θ : Y → F → X} (hθ : Measurable (Function.uncurry θ))
    {y : Y} (hy : ∫⁻ ξ, r y ξ ∂lam = 1) : productKernel lam r θ y univ = 1 := by
  have hm : Measurable (θ y) := hθ.comp measurable_prodMk_left
  rw [productKernel_apply lam hr hθ, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, hy]

/-! ### The three operations on representations -/

variable {H Ξ Z : Type*} [MeasurableSpace Ξ] {s : Finset H} {κ : H → Measure Ξ}
  {w : H → Z → Ξ → ℝ≥0∞} {π : H → Ξ → Y} {ρ : Z → Measure Y}

/-- **The block average `𝐓` on a representation**: the skeleton and weights are kept, the
placements composed with the block average. -/
theorem IsSkeletonRepresentation.map (hρ : IsSkeletonRepresentation s κ w π ρ) {M : Y → X}
    (hM : Measurable M) :
    IsSkeletonRepresentation s κ w (fun h ↦ M ∘ π h) (fun z ↦ (ρ z).map M) := by
  refine ⟨fun h hh ↦ hM.comp (hρ.1 h hh), hρ.2.1, hρ.2.2.1, fun z ↦ ?_⟩
  ext A hA
  dsimp only
  rw [hρ.2.2.2 z, Measure.map_apply hM hA, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Measure.map_apply (hρ.1 h hh) (hM hA), Measure.map_apply (hM.comp (hρ.1 h hh)) hA]
  rfl

/-- **An outcome of a decomposition of unity on a representation**: restricting to a
measurable event `E` restricts every skeleton to the preimage of `E`. -/
theorem IsSkeletonRepresentation.restrict (hρ : IsSkeletonRepresentation s κ w π ρ)
    {E : Set Y} (hE : MeasurableSet E) :
    IsSkeletonRepresentation s (fun h ↦ (κ h).restrict (π h ⁻¹' E)) w π
      (fun z ↦ (ρ z).restrict E) := by
  refine ⟨hρ.1, fun h hh z ↦ (hρ.2.1 h hh z).restrict,
    fun h hh z ↦ ae_restrict_of_ae (hρ.2.2.1 h hh z), fun z ↦ ?_⟩
  dsimp only
  rw [hρ.2.2.2 z]
  ext A hA
  rw [Measure.restrict_apply hA, Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Measure.map_apply (hρ.1 h hh) (hA.inter hE), Measure.map_apply (hρ.1 h hh) hA,
    preimage_inter, withDensity_apply _ (hρ.1 h hh hA |>.inter (hρ.1 h hh hE)),
    withDensity_apply _ (hρ.1 h hh hA), Measure.restrict_restrict (hρ.1 h hh hA)]

/-- **The resampling `𝐑` on a representation** (one kernel per label): binding every term with
the resampling kernel of fibre measure `λ_h`, density `r_h z` (a.e. nonzero) and placement `θ_h`
gives a representation with the product skeletons `κ_h ⊗ λ_h`, the product weights and the
placements `θ_h ∘ π_h`. -/
theorem IsSkeletonRepresentation.bind [∀ h, SFinite (κ h)]
    (hρ : IsSkeletonRepresentation s κ w π ρ) (hw : ∀ h ∈ s, ∀ z, Measurable (w h z))
    (lam : H → Measure F) [∀ h, SFinite (lam h)]
    {r : H → Z → Y → F → ℝ≥0∞} (hr : ∀ h z, Measurable (Function.uncurry (r h z)))
    (hr0 : ∀ h ∈ s, ∀ z y, ∀ᵐ ξ ∂lam h, r h z y ξ ≠ 0) {θ : H → Y → F → X}
    (hθ : ∀ h, Measurable (Function.uncurry (θ h))) :
    IsSkeletonRepresentation s (fun h ↦ (κ h).prod (lam h))
      (fun h z p ↦ w h z p.1 * r h z (π h p.1) p.2) (fun h p ↦ θ h (π h p.1) p.2)
      (fun z ↦ ∑ h ∈ s, (((κ h).withDensity (w h z)).map (π h)).bind
        (productKernel (lam h) (r h z) (θ h))) := by
  have hR (h : H) (hh : h ∈ s) (z : Z) :
      Measurable fun p : Ξ × F ↦ w h z p.1 * r h z (π h p.1) p.2 :=
    ((hw h hh z).comp measurable_fst).mul
      ((hr h z).comp (((hρ.1 h hh).comp measurable_fst).prodMk measurable_snd))
  refine ⟨fun h hh ↦ (hθ h).comp (((hρ.1 h hh).comp measurable_fst).prodMk measurable_snd),
    fun h hh z ↦ (hR h hh z).aemeasurable, fun h hh z ↦ ?_, fun z ↦ ?_⟩
  · have hmeas : MeasurableSet {p : Ξ × F | w h z p.1 * r h z (π h p.1) p.2 ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage (hR h hh z)
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [hρ.2.2.1 h hh z] with x hx
    filter_upwards [hr0 h hh z (π h x)] with ξ hξ
    exact mul_ne_zero hx hξ
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    exact Measure.bind_map_withDensity_eq (κ h) (lam h) (hw h hh z) (hρ.1 h hh) (hr h z) (hθ h)
      _ fun y ↦ productKernel_apply (lam h) (hr h z) (hθ h) y

/-! ### The complete step -/

variable {O : Type*}

/-- **The complete large-field step** `𝐑 𝐓`: the split by the outcomes `A_o` of the
decompositions of unity, tests on the fine field (CMP 119 (3.2)–(3.16)), the block average `M`,
and the resampling of outcome `o` with fibre measure `λ_o`, density `r_o` and placement `θ_o`. -/
noncomputable def largeFieldStep (M : Y → X) (os : Finset O) (A : O → Set Y)
    (lam : O → Measure F) [∀ o, SFinite (lam o)] (r : O → X → F → ℝ≥0∞) (θ : O → X → F → X)
    (μ : Measure Y) : Measure X :=
  ∑ o ∈ os, ((μ.restrict (A o)).map M).bind (productKernel (lam o) (r o) (θ o))

/-- **Coarse outcomes**: for tests `A_o = M⁻¹ E_o` of the average alone, the step averages first
and restricts after. -/
theorem largeFieldStep_preimage {M : Y → X} (hM : Measurable M) {os : Finset O} {E : O → Set X}
    (hE : ∀ o ∈ os, MeasurableSet (E o)) (lam : O → Measure F) [∀ o, SFinite (lam o)]
    (r : O → X → F → ℝ≥0∞) (θ : O → X → F → X) (μ : Measure Y) :
    largeFieldStep M os (fun o ↦ M ⁻¹' E o) lam r θ μ =
      ∑ o ∈ os, ((μ.map M).restrict (E o)).bind (productKernel (lam o) (r o) (θ o)) :=
  Finset.sum_congr rfl fun o ho ↦ by rw [Measure.restrict_map hM (hE o ho)]

/-- **The step preserves the mass** (CMP 122 (1989) 175, (0.4), (1.102)): if the outcomes are
pairwise disjoint and cover the fine fields and every resampling is normalised, the mass of
`𝐑 𝐓 μ` is the mass of `μ`. -/
theorem largeFieldStep_apply_univ {M : Y → X} (hM : Measurable M) {os : Finset O}
    {E : O → Set Y} (hE : ∀ o ∈ os, MeasurableSet (E o))
    (hdisj : (os : Set O).PairwiseDisjoint E) (hcover : ∀ y, ∃ o ∈ os, y ∈ E o)
    (lam : O → Measure F) [∀ o, SFinite (lam o)] {r : O → X → F → ℝ≥0∞}
    (hr : ∀ o, Measurable (Function.uncurry (r o))) {θ : O → X → F → X}
    (hθ : ∀ o, Measurable (Function.uncurry (θ o)))
    (hnorm : ∀ o ∈ os, ∀ x, ∫⁻ ξ, r o x ξ ∂lam o = 1)
    (μ : Measure Y) : largeFieldStep M os E lam r θ μ univ = μ univ := by
  rw [largeFieldStep, Measure.finsetSum_apply]
  have hterm : ∀ o ∈ os, (((μ.restrict (E o)).map M).bind
      (productKernel (lam o) (r o) (θ o))) univ = μ (E o) := by
    intro o ho
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.measurable _).aemeasurable]
    rw [lintegral_congr fun x ↦ productKernel_apply_univ (lam o) (hr o) (hθ o) (hnorm o ho x),
      lintegral_one, Measure.map_apply hM MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  rw [Finset.sum_congr rfl hterm, ← measure_biUnion_finset hdisj hE]
  have hU : (⋃ o ∈ os, E o) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨o, ho, hx⟩ := hcover x
    exact mem_iUnion₂.2 ⟨o, ho, hx⟩
  rw [hU]

/-- **The complete step on representations**: if `μ z` has a fixed-skeleton representation, so
has `𝐑 𝐓 μ z`, with labels `(h, o)`, skeletons `κ_h|_{π_h⁻¹ A_o} ⊗ λ_o`, weights `w_h ⊗ r_o` and
placements `θ_o ∘ M ∘ π_h`; the label `o` of the fine test is kept. -/
theorem IsSkeletonRepresentation.largeFieldStep [∀ h, SFinite (κ h)]
    (hρ : IsSkeletonRepresentation s κ w π ρ)
    (hw : ∀ h ∈ s, ∀ z, Measurable (w h z)) {M : Y → X} (hM : Measurable M) {os : Finset O}
    {E : O → Set Y} (hE : ∀ o ∈ os, MeasurableSet (E o)) (lam : O → Measure F)
    [∀ o, SFinite (lam o)] {r : O → Z → X → F → ℝ≥0∞}
    (hr : ∀ o z, Measurable (Function.uncurry (r o z)))
    (hr0 : ∀ o ∈ os, ∀ z x, ∀ᵐ ξ ∂lam o, r o z x ξ ≠ 0) {θ : O → X → F → X}
    (hθ : ∀ o, Measurable (Function.uncurry (θ o))) :
    IsSkeletonRepresentation (s ×ˢ os)
      (fun p ↦ ((κ p.1).restrict (π p.1 ⁻¹' E p.2)).prod (lam p.2))
      (fun p z q ↦ w p.1 z q.1 * r p.2 z (M (π p.1 q.1)) q.2)
      (fun p q ↦ θ p.2 (M (π p.1 q.1)) q.2)
      (fun z ↦ LargeField.largeFieldStep M os E lam (r · z) θ (ρ z)) := by
  have hπ' (h : H) (hh : h ∈ s) : Measurable (M ∘ π h) := hM.comp (hρ.1 h hh)
  have hR (p : H × O) (hp : p ∈ s ×ˢ os) (z : Z) :
      Measurable fun q : Ξ × F ↦ w p.1 z q.1 * r p.2 z (M (π p.1 q.1)) q.2 :=
    ((hw p.1 (Finset.mem_product.1 hp).1 z).comp measurable_fst).mul ((hr p.2 z).comp
      (((hπ' p.1 (Finset.mem_product.1 hp).1).comp measurable_fst).prodMk measurable_snd))
  refine ⟨fun p hp ↦ (hθ p.2).comp (((hπ' p.1 (Finset.mem_product.1 hp).1).comp
      measurable_fst).prodMk measurable_snd), fun p hp z ↦ (hR p hp z).aemeasurable,
    fun p hp z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨hh, ho⟩ := Finset.mem_product.1 hp
    have hmeas : MeasurableSet {q : Ξ × F | w p.1 z q.1 * r p.2 z (M (π p.1 q.1)) q.2 ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage (hR p hp z)
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [ae_restrict_of_ae (hρ.2.2.1 p.1 hh z)] with x hx
    filter_upwards [hr0 p.2 ho z (M (π p.1 x))] with ξ hξ
    exact mul_ne_zero hx hξ
  · have hsplit : ∀ o ∈ os, ((ρ z).restrict (E o)).map M =
        ∑ h ∈ s, (((κ h).restrict (π h ⁻¹' E o)).withDensity (w h z)).map (M ∘ π h) :=
      fun o ho ↦ ((hρ.restrict (hE o ho)).map hM).2.2.2 z
    simp only [LargeField.largeFieldStep]
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    rw [hsplit o ho, Measure.bind_finset_sum _ _ _ (Kernel.measurable _)]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    exact Measure.bind_map_withDensity_eq _ (lam o) (hw h hh z) (hπ' h hh) (hr o z) (hθ o) _
      fun y ↦ productKernel_apply (lam o) (hr o z) (hθ o) y

/-! ### The small-field half -/

section SmallField

/-- **A log-density gives the density**: if `log (dμ/dν) = t` with `t` real, then
`dμ/dν = e^t`. -/
theorem rnDeriv_eq_ofReal_exp_of_log_eq {μ ν : Measure Y} {y : Y} {t : ℝ}
    (h : ENNReal.log (μ.rnDeriv ν y) = (t : EReal)) :
    μ.rnDeriv ν y = ENNReal.ofReal (Real.exp t) := by
  rw [← ENNReal.exp_log (μ.rnDeriv ν y), h, EReal.exp_coe]

end SmallField

end LatticeGauge.LargeField
