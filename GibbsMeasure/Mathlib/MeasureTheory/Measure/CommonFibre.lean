/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Constrained integrals: push-forward equivalence and common-fibre kernels

A constraint `δ(M(x) - y)` of Bałaban's renormalisation operations (CMP 119 (1988) 243, (2.21);
review E8, the paper is not on disk) is a kernel, not a density. Two measure-theoretic facts
decide when its fibres are usable (research note RS5 §2, `kernels.md` §4).

* **Push-forward equivalence** (RS5 (2.2)): if `M_* μ = c ν` with `0 < c < ∞` and the weight
  `w` is a.e. nonzero, then `η = M_*(w μ)` has the same null sets as `ν`
  (`map_withDensity_absolutelyContinuous`, `absolutelyContinuous_map_withDensity`). This is an
  almost-everywhere statement: it says nothing about a given fibre.
* **Common-fibre kernels** (RS5 `kernels.md` Theorem 4.2): if `Θ : Y × F → X` is measurable,
  `M (Θ (y, ξ)) = y` and `μ = Θ_*(ν ⊗ λ)`, then `K y = λ.map (Θ (y, ·))` (`fibreKernel`) is a
  kernel with mass `λ(F)` on **every** fibre `M⁻¹{y}` (`fibreKernel_apply_univ`,
  `fibreKernel_apply_preimage_singleton`), and integrals against `μ` are iterated integrals over
  the common skeleton `(F, λ)` (`lintegral_eq_lintegral_fibreKernel`). A fixed cutoff `S ⊆ F`
  replaces `λ` by `λ|_S`, a fixed skeleton in the sense of the positivity dichotomy
  (`MeasureTheory.Measure.sum_withDensity_apply_univ_pos_or_forall_eq_zero`). The hypothesis
  `μ = Θ_*(ν ⊗ λ)` is global in `y`: it holds for triangular averages
  (`MeasureTheory.measurePreserving_triangularChart`), not for the nonlinear block average.
* **Local charts with a Jacobian** (`setLIntegral_eq_of_chart`,
  `setLIntegral_mul_comp_eq_of_chart`, `map_withDensity_apply_compl_fibre_eq_zero`): if
  `μ|_Ω = Θ_*((ν|_A ⊗ λ).withDensity J)` and `M ∘ Θ = fst` on `A`, the constrained kernel at every
  `y ∈ A` is `(λ.withDensity J(y, ·)).map Θ(y, ·)`, carried by the fibre `M⁻¹{y}`, over the fixed
  skeleton `λ`; and `ν|_A ≪ M_* μ` when `J ≠ 0` a.e. and `λ ≠ 0`
  (`restrict_absolutelyContinuous_map_of_chart`); the hypotheses together are
  `IsLocalFibreChart`. This is the form in which the actual
  `SU(n)` block average has a chart (research note RS12 `notes_measure_bridge.md`): no chart into
  the small-plaquette support is global in `y` and reverse absolute continuity fails globally
  (Theorem 2.1), while one regular step has a local chart with a positive Jacobian
  (Theorem 3.2, (3.35)).
* **Resampling a weighted push-forward with a product kernel**
  (`bind_map_withDensity_eq`): binding `(κ.withDensity w).map π` with the kernel
  `y ↦ (λ.withDensity (r y)).map (θ y)` gives `((κ ⊗ λ).withDensity (w ⊗ r)).map θ`: the skeleton
  becomes the product `κ ⊗ λ`, the weights multiply. This is how the operation `𝐑` acts on a
  fixed-skeleton representation.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Push-forward equivalence -/

/-- **The weighted push-forward is absolutely continuous** with respect to `ν` when
`M_* μ = c ν`. -/
theorem map_withDensity_absolutelyContinuous {μ : Measure X} {ν : Measure Y} {M : X → Y}
    (hM : Measurable M) {c : ℝ≥0∞} (hμ : μ.map M = c • ν) (w : X → ℝ≥0∞) :
    (μ.withDensity w).map M ≪ ν :=
  ((withDensity_absolutelyContinuous μ w).map hM).trans (hμ ▸ smul_absolutelyContinuous)

/-- **`ν` is absolutely continuous with respect to the weighted push-forward** (RS5 (2.2)) when
`M_* μ = c ν`, `c ≠ 0`, and the weight is a.e. nonzero: a weighted push-forward has no new null
sets. -/
theorem absolutelyContinuous_map_withDensity {μ : Measure X} {ν : Measure Y} {M : X → Y}
    (hM : Measurable M) {c : ℝ≥0∞} (hc : c ≠ 0) (hμ : μ.map M = c • ν) {w : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, w x ≠ 0) : ν ≪ (μ.withDensity w).map M := by
  refine (absolutelyContinuous_smul hc).trans ?_
  rw [← hμ]
  exact (withDensity_absolutelyContinuous' hw hw0).map hM

/-! ### Common-fibre kernels -/

variable {F : Type*} [MeasurableSpace F]

/-- **The common-fibre kernel** of a chart `Θ : Y × F → X` with fibre measure `λ`:
`K y = λ.map (Θ (y, ·))` (RS5 `kernels.md` (4.8)). -/
noncomputable def fibreKernel (Θ : Y × F → X) (lam : Measure F) [SFinite lam] : Kernel Y X :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const Y lam).map Θ

theorem fibreKernel_apply {Θ : Y × F → X} (hΘ : Measurable Θ) (lam : Measure F) [SFinite lam]
    (y : Y) : fibreKernel Θ lam y = lam.map fun ξ ↦ Θ (y, ξ) := by
  rw [fibreKernel, Kernel.map_apply _ hΘ, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, id, dirac_prod, map_map hΘ measurable_prodMk_left]
  rfl

/-- **Every fibre measure has the mass of the skeleton.** -/
theorem fibreKernel_apply_univ {Θ : Y × F → X} (hΘ : Measurable Θ) (lam : Measure F)
    [SFinite lam] (y : Y) : fibreKernel Θ lam y univ = lam univ := by
  have hm : Measurable fun ξ ↦ Θ (y, ξ) := hΘ.comp measurable_prodMk_left
  rw [fibreKernel_apply hΘ, map_apply hm MeasurableSet.univ, preimage_univ]

/-- **Every fibre measure lives on its exact fibre** (RS5 `kernels.md` (4.9)): if
`M (Θ (y, ξ)) = y`, the kernel at `y` gives the fibre `M⁻¹{y}` the full mass `λ(F)`, for every
`y`, not only almost every `y`. -/
theorem fibreKernel_apply_preimage_singleton [MeasurableSingletonClass Y] {Θ : Y × F → X}
    (hΘ : Measurable Θ) (lam : Measure F) [SFinite lam] {M : X → Y} (hM : Measurable M)
    (hMΘ : ∀ y ξ, M (Θ (y, ξ)) = y) (y : Y) :
    fibreKernel Θ lam y (M ⁻¹' {y}) = lam univ := by
  have hm : Measurable fun ξ ↦ Θ (y, ξ) := hΘ.comp measurable_prodMk_left
  rw [fibreKernel_apply hΘ, map_apply hm (hM (measurableSet_singleton y))]
  congr 1
  ext ξ
  simp [hMΘ]

/-- **Constrained integrals over the common skeleton** (RS5 `kernels.md` (4.10)): if
`μ = Θ_*(ν ⊗ λ)`, then `∫ h dμ = ∫ ν(dy) ∫ h dK_y = ∫ ν(dy) ∫ λ(dξ) h(Θ(y, ξ))`. -/
theorem lintegral_eq_lintegral_fibreKernel {Θ : Y × F → X} (hΘ : Measurable Θ) (ν : Measure Y)
    [SFinite ν] (lam : Measure F) [SFinite lam] {μ : Measure X} (hμ : μ = (ν.prod lam).map Θ)
    {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂μ = ∫⁻ y, ∫⁻ x, h x ∂fibreKernel Θ lam y ∂ν ∧
      ∫⁻ x, h x ∂μ = ∫⁻ y, ∫⁻ ξ, h (Θ (y, ξ)) ∂lam ∂ν := by
  have h2 : ∫⁻ x, h x ∂μ = ∫⁻ y, ∫⁻ ξ, h (Θ (y, ξ)) ∂lam ∂ν := by
    rw [hμ, lintegral_map hh hΘ, lintegral_prod (fun z ↦ h (Θ z)) (hh.comp hΘ).aemeasurable]
  refine ⟨h2.trans (lintegral_congr fun y ↦ ?_), h2⟩
  have hm : Measurable fun ξ ↦ Θ (y, ξ) := hΘ.comp measurable_prodMk_left
  rw [fibreKernel_apply hΘ, lintegral_map hh hm]

/-! ### Local charts with a Jacobian -/

/-- **Constrained integrals through a local chart** (research note RS12
`notes_measure_bridge.md` (1.6), (3.40)): if on a measurable region `Ω` the measure `μ` is the
push-forward under a chart `Θ` of `(ν|_A ⊗ λ)` with a density `J` (the Jacobian times the weight),
then `∫_Ω h dμ = ∫_A ν(dy) ∫ λ(dξ) h(Θ(y, ξ)) J(y, ξ)`. The skeleton `(F, λ)` does not depend on
`y`; the Jacobian is part of the weight. -/
theorem setLIntegral_eq_of_chart {Θ : Y × F → X} (hΘ : Measurable Θ) {ν : Measure Y} [SFinite ν]
    {lam : Measure F} [SFinite lam] {A : Set Y} {J : Y × F → ℝ≥0∞} (hJ : Measurable J)
    {μ : Measure X} {Ω : Set X}
    (hμ : μ.restrict Ω = (((ν.restrict A).prod lam).withDensity J).map Θ)
    {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in Ω, h x ∂μ = ∫⁻ y in A, ∫⁻ ξ, h (Θ (y, ξ)) * J (y, ξ) ∂lam ∂ν := by
  rw [hμ, lintegral_map hh hΘ,
    lintegral_withDensity_eq_lintegral_mul _ hJ (g := fun p ↦ h (Θ p)) (hh.comp hΘ),
    lintegral_prod (J * fun p ↦ h (Θ p)) (hJ.mul (hh.comp hΘ)).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun ξ ↦ ?_
  simp only [Pi.mul_apply, mul_comm]

/-- **The coarse field factors out of a local chart integral**: if `M (Θ (y, ξ)) = y` on `A`, then
`∫_Ω f · g(M) dμ = ∫_A g(y) [∫ f(Θ(y, ξ)) J(y, ξ) λ(dξ)] ν(dy)`: the bracket is the constrained
kernel at **every** `y ∈ A`, not an almost-everywhere conditional distribution
(RS12 `notes_measure_bridge.md` (3.40)). -/
theorem setLIntegral_mul_comp_eq_of_chart {Θ : Y × F → X} (hΘ : Measurable Θ) {ν : Measure Y}
    [SFinite ν] {lam : Measure F} [SFinite lam] {A : Set Y} (hA : MeasurableSet A)
    {J : Y × F → ℝ≥0∞} (hJ : Measurable J) {μ : Measure X} {Ω : Set X}
    (hμ : μ.restrict Ω = (((ν.restrict A).prod lam).withDensity J).map Θ) {M : X → Y}
    (hMΘ : ∀ y ∈ A, ∀ ξ, M (Θ (y, ξ)) = y) {f : X → ℝ≥0∞} (hf : Measurable f) {g : Y → ℝ≥0∞}
    (hg : Measurable g) (hM : Measurable M) :
    ∫⁻ x in Ω, f x * g (M x) ∂μ = ∫⁻ y in A, g y * ∫⁻ ξ, f (Θ (y, ξ)) * J (y, ξ) ∂lam ∂ν := by
  rw [setLIntegral_eq_of_chart hΘ hJ hμ (h := fun x ↦ f x * g (M x)) (hf.mul (hg.comp hM))]
  refine setLIntegral_congr_fun hA fun y hy ↦ ?_
  have hm : Measurable fun ξ ↦ f (Θ (y, ξ)) * J (y, ξ) :=
    (hf.comp (hΘ.comp measurable_prodMk_left)).mul (hJ.comp measurable_prodMk_left)
  rw [← lintegral_const_mul (g y) hm]
  refine lintegral_congr fun ξ ↦ ?_
  simp only [hMΘ y hy ξ]
  ring

/-- **A local chart integral sees only the fibre**: for `y ∈ A`, the constrained kernel
`(λ.withDensity J(y, ·)).map Θ(y, ·)` gives no mass outside the fibre `M⁻¹{y}`. -/
theorem map_withDensity_apply_compl_fibre_eq_zero [MeasurableSingletonClass Y] {Θ : Y × F → X}
    (hΘ : Measurable Θ) (lam : Measure F) {J : Y × F → ℝ≥0∞} {M : X → Y} (hM : Measurable M)
    {y : Y} (hMΘ : ∀ ξ, M (Θ (y, ξ)) = y) :
    ((lam.withDensity fun ξ ↦ J (y, ξ)).map fun ξ ↦ Θ (y, ξ)) (M ⁻¹' {y})ᶜ = 0 := by
  have hm : Measurable fun ξ ↦ Θ (y, ξ) := hΘ.comp measurable_prodMk_left
  rw [map_apply hm (hM (measurableSet_singleton y)).compl]
  have : (fun ξ ↦ Θ (y, ξ)) ⁻¹' (M ⁻¹' {y})ᶜ = ∅ := by
    ext ξ
    simp [hMΘ]
  rw [this, measure_empty]

/-- **Local reverse absolute continuity** (research note RS12 `notes_measure_bridge.md`
Theorem 4.1, its measure-theoretic content): if on a region `Ω` the measure `μ` is the image of
`(ν|_A ⊗ λ).withDensity J` under a chart over `A` (`M ∘ Θ = fst` on `A`), the density `J` is
a.e. nonzero and `λ ≠ 0`, then `ν|_A ≪ M_* μ`. Globally the reverse direction fails (RS12
Theorem 2.1): the conclusion is local to the chart. -/
theorem restrict_absolutelyContinuous_map_of_chart {Θ : Y × F → X} (hΘ : Measurable Θ)
    {ν : Measure Y} [SFinite ν] {lam : Measure F} [SFinite lam] (hlam : lam ≠ 0) {A : Set Y}
    (hA : MeasurableSet A) {J : Y × F → ℝ≥0∞} (hJ : Measurable J)
    (hJ0 : ∀ᵐ p ∂(ν.restrict A).prod lam, J p ≠ 0) {μ : Measure X} {Ω : Set X}
    (hμ : μ.restrict Ω = (((ν.restrict A).prod lam).withDensity J).map Θ)
    {M : X → Y} (hM : Measurable M) (hMΘ : ∀ y ∈ A, ∀ ξ, M (Θ (y, ξ)) = y) :
    ν.restrict A ≪ μ.map M := by
  refine AbsolutelyContinuous.mk fun B hB hμB ↦ ?_
  rw [map_apply hM hB] at hμB
  have h1 : μ.restrict Ω (M ⁻¹' B) = 0 :=
    nonpos_iff_eq_zero.1 ((restrict_apply_le _ _).trans hμB.le)
  rw [hμ, map_apply hΘ (hM hB), withDensity_apply_eq_zero hJ] at h1
  -- `J ≠ 0` a.e., so the preimage itself is null
  have h2 : (ν.restrict A).prod lam (Θ ⁻¹' (M ⁻¹' B)) = 0 := by
    refine measure_mono_null_ae ?_ h1
    filter_upwards [hJ0] with p hp hpB
    exact ⟨hp, hpB⟩
  have h3 : (ν.restrict A).prod lam ((B ∩ A) ×ˢ univ) = 0 :=
    measure_mono_null (fun p hp ↦ by
      simp only [mem_preimage, hMΘ p.1 hp.1.2 p.2]
      exact hp.1.1) h2
  rw [prod_prod, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · rwa [restrict_apply (hB.inter hA), inter_assoc, inter_self, ← restrict_apply hB] at h3
  · exact absurd (measure_univ_eq_zero.1 h3) hlam

/-- **A local common-fibre chart** of `M : X → Y` for the measures `μ` on `X` and `ν` on `Y`
(research note RS12 `notes_measure_bridge.md` (1.5)–(1.6)): over the coarse region `A` and on the
fine region `Ω`, a measurable chart `Θ : Y × F → X` solving the constraint (`M ∘ Θ = fst` on
`A`), with a fixed skeleton `λ` and an a.e. nonzero measurable Jacobian `J`, such that
`μ|_Ω = Θ_*((ν|_A ⊗ λ).withDensity J)`. This is the consumer form of a one-step chart of the block
average; it is local in `y`, never global (RS12 Theorem 2.1). -/
def IsLocalFibreChart (M : X → Y) (μ : Measure X) (ν : Measure Y) (A : Set Y) (Ω : Set X)
    (Θ : Y × F → X) (lam : Measure F) (J : Y × F → ℝ≥0∞) : Prop :=
  Measurable Θ ∧ Measurable J ∧ μ.restrict Ω = (((ν.restrict A).prod lam).withDensity J).map Θ ∧
    (∀ y ∈ A, ∀ ξ, M (Θ (y, ξ)) = y) ∧ ∀ᵐ p ∂(ν.restrict A).prod lam, J p ≠ 0

namespace IsLocalFibreChart

variable {M : X → Y} {μ : Measure X} {ν : Measure Y} [SFinite ν] {A : Set Y} {Ω : Set X}
  {Θ : Y × F → X} {lam : Measure F} [SFinite lam] {J : Y × F → ℝ≥0∞}

/-- **The constrained kernel of a local chart at every coarse point** (RS12
`notes_measure_bridge.md` (3.40)). -/
theorem setLIntegral_mul_comp_eq (hc : IsLocalFibreChart M μ ν A Ω Θ lam J)
    (hA : MeasurableSet A) (hM : Measurable M) {f : X → ℝ≥0∞} (hf : Measurable f)
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Ω, f x * g (M x) ∂μ = ∫⁻ y in A, g y * ∫⁻ ξ, f (Θ (y, ξ)) * J (y, ξ) ∂lam ∂ν :=
  setLIntegral_mul_comp_eq_of_chart hc.1 hA hc.2.1 hc.2.2.1 hc.2.2.2.1 hf hg hM

/-- **Local reverse absolute continuity** (RS12 Theorem 4.1): `ν|_A ≪ M_* μ`. -/
theorem restrict_absolutelyContinuous_map (hc : IsLocalFibreChart M μ ν A Ω Θ lam J)
    (hA : MeasurableSet A) (hM : Measurable M) (hlam : lam ≠ 0) : ν.restrict A ≪ μ.map M :=
  restrict_absolutelyContinuous_map_of_chart hc.1 hlam hA hc.2.1 hc.2.2.2.2 hc.2.2.1 hM
    hc.2.2.2.1

end IsLocalFibreChart

/-! ### Resampling with a product kernel -/

/-- **Resampling a weighted push-forward with a product kernel**: if `K y = (λ.withDensity
(r y)).map (θ y)`, then `((κ.withDensity w).map π).bind K` is the push-forward under
`(x, ξ) ↦ θ (π x) ξ` of `(κ ⊗ λ).withDensity (w(x) r(π x, ξ))`. -/
theorem bind_map_withDensity_eq {Ξ : Type*} [MeasurableSpace Ξ] (κ : Measure Ξ) [SFinite κ]
    (lam : Measure F) [SFinite lam] {w : Ξ → ℝ≥0∞} (hw : Measurable w) {π : Ξ → Y}
    (hπ : Measurable π) {r : Y → F → ℝ≥0∞} (hr : Measurable (Function.uncurry r))
    {θ : Y → F → X} (hθ : Measurable (Function.uncurry θ)) (K : Kernel Y X)
    (hK : ∀ y, K y = (lam.withDensity (r y)).map (θ y)) :
    ((κ.withDensity w).map π).bind K =
      ((κ.prod lam).withDensity fun p ↦ w p.1 * r (π p.1) p.2).map fun p ↦ θ (π p.1) p.2 := by
  have hθy (y : Y) : Measurable (θ y) := hθ.comp measurable_prodMk_left
  have hry (y : Y) : Measurable (r y) := hr.comp measurable_prodMk_left
  have hΦ : Measurable fun p : Ξ × F ↦ θ (π p.1) p.2 :=
    hθ.comp ((hπ.comp measurable_fst).prodMk measurable_snd)
  have hR : Measurable fun p : Ξ × F ↦ w p.1 * r (π p.1) p.2 :=
    (hw.comp measurable_fst).mul (hr.comp ((hπ.comp measurable_fst).prodMk measurable_snd))
  ext A hA
  rw [bind_apply hA K.measurable.aemeasurable, lintegral_map (K.measurable_coe hA) hπ,
    lintegral_withDensity_eq_lintegral_mul _ hw (g := fun a ↦ K (π a) A)
      ((K.measurable_coe hA).comp hπ),
    map_apply hΦ hA, withDensity_apply _ (hΦ hA), ← lintegral_indicator (hΦ hA),
    lintegral_prod _ ((hR.indicator (hΦ hA))).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply]
  rw [hK, map_apply (hθy _) hA, withDensity_apply _ (hθy _ hA), ← lintegral_indicator (hθy _ hA),
    ← lintegral_const_mul _ ((hry _).indicator (hθy _ hA))]
  refine lintegral_congr fun ξ ↦ ?_
  by_cases hmem : θ (π x) ξ ∈ A
  · simp [Set.indicator_of_mem, hmem]
  · simp [Set.indicator_of_notMem, hmem]

end MeasureTheory.Measure
