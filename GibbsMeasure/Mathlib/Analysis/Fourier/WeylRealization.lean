/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.OperatorField
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.MultiplicationOperatorNorm
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.OperatorValued
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Separable
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.LinearImage
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Realisations of the Weyl normal form by twisted unitary groups

Let `T : V → H →L[ℂ] H` be a weakly measurable family of contractions on a Hilbert space `H`
(the electric translations `e^{i⟨t, E⟩}` of a configuration quotient, [LP1, §7.1]). For a finite
measure `ν` and an integrable `h`, the **twisted symbol**

`twistedSymbol ν h T ξ = ∫ h s 𝐞 ⟪s, ξ⟫ T s dν(s)`

is a bounded continuous field of operators (`twistedSymbol`): it is the operator `g(E + 2π ξ)` for
the Fourier–Stieltjes symbol `g = ∫ h e^{i⟨s, ·⟩} dν`. On `L²(V; H)` the weak-operator integral
of the translations twisted by `T` is the Fourier multiplier of this field
(`weakIntegral_translate_mulL_eq_fourierMultiplier`):

`∫ h s τ_{-s} (1 ⊗ T s) dν(s) = 𝓕⁻ ∘ M_{twistedSymbol ν h T} ∘ 𝓕`.

This is the Fourier step of the proof of [LP1, prop:diag-local-norm]: after the two unitaries
`U₁, U₂` of that proof, `g(E')` becomes the direct integral of the fibres `g(E_S + p)`.

**Fell absorption for Weyl presentations.** Let `W : V → H →L[ℂ] H` be a second additive family
of contractions (the phases `e^{i⟨δ, A⟩}` of the configuration quotient, defined for all `δ`
through a lift), covariant with `T` at the exponents `δⱼ` of a presentation
(`T t W δⱼ = e^{i⟨δⱼ, t⟩} W δⱼ T t`), and `ρⱼ` Fock operators commuting with `T` and `W`. The
intertwiner `U = U₂ U₁` (`weylIntertwiner`, `U₁ = 𝓕⁻ M_{W(2π ·)} 𝓕`, `U₂ = M_{T(-·)}`, unitary)
carries the amplified Schrödinger operator `X = ∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E) (1 ⊗ ρⱼ)` on `L²(V; H)` to the
Fourier multiplier of the field `G ξ = ∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ` (`weylIntertwiner_mul_sum`).
Hence (`norm_sum_comp_twistedOp_le`, `norm_sum_weyl_le_iSup`)

`sup_ξ ‖∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ‖ = ‖∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E) (1 ⊗ ρⱼ)‖`,

the identity of the proof of [LP1, prop:diag-local-norm] before the Fock amplification; with it
(`norm_weylPresentation_le_of_parseval`, `norm_weylPresentation_le_of_isometry`) the identity
on `L²(V; F)` is `iSup_norm_weylFibre_eq`, the reduction of the proposition to the covariant pair
of the real slice quotient (the slice instance is `AbelianGauge.iSup_norm_weylFibre_slice_eq`).

Gaussian symbols are Fourier–Stieltjes transforms of Gaussian measures
(`BoundedContinuousFunction.IsGaussianSymbol.exists_eq_integral`), so every element of the
normal-form algebra `(weylPair V F).subalgebra C hC` is a Weyl presentation
(`exists_eq_weylPresentation`).

**The fibres are a `*`-representation.** A Parseval family separates operators on `L²(V; H)`, so
the Fock amplification of presentations respects products and adjoints
(`weylPresentation_mul_of_parseval`, `weylPresentation_star_of_parseval`); the unitary `U`
(`adjoint_weylIntertwiner`) carries them to Fourier multipliers, which determine their fields
(`fourierMultiplier_injective`). Hence `x₁ x₂ = x₃` gives `G₁(ξ) G₂(ξ) = G₃(ξ)` and `x₁⋆ = x₂` gives
`G₁(ξ)⋆ = G₂(ξ)` at every `ξ` (`weylFibre_mul_of_weylPresentation_mul`,
`weylFibre_star_of_weylPresentation_star`).

## Main results

* `twistedSymbol`, `weakIntegral_translate_mulL_eq_fourierMultiplier`.
* `norm_fourierMultiplier`: `‖𝓕⁻ M_G 𝓕‖ = ‖G‖`.
* `weylIntertwiner`, `weylIntertwinerInv` (inverse, contractions), `weylIntertwiner_mul_weyl`,
  `weylIntertwiner_mul_translate_neg`, `weylIntertwiner_mul_mulL_const`,
  `weylIntertwiner_mul_weakIntegral`, `weylIntertwiner_mul_term`, `weylIntertwiner_mul_sum`.
* `norm_sum_comp_twistedOp_le`, `norm_sum_weyl_le_iSup` (Fell absorption, both bounds).
* `hasSum_norm_sq_compLpL` (Parseval in `L²`), `compLpL_comp_weylPresentation`,
  `norm_weylPresentation_le_of_parseval`, `norm_weylPresentation_le_of_isometry`
  (Fock amplification).
* `weylPresentation`, `weylFibre`, `weylFibre_zero`, `weylPresentation_eq_sum_weyl_mul_momentum`
  (the realisation is the `𝔚(S, Λ)` element `∑ e^{i⟨δ, A⟩} (g Υ)(E)`), `iSup_norm_weylFibre_eq`,
  `norm_weylFibre_le`.
* `twistedOp_mul_exp`, `weyl_mul_translate_neg_mul_weyl_neg`,
  `weyl_mul_weylPresentation_mul_weyl_neg` (conjugation by `e^{i⟨β, A⟩}` translates the symbols,
  [LP1, eq:diag-alpha]), `weylFibre_mul_exp`.
* `BoundedContinuousFunction.IsGaussianSymbol.exists_eq_integral`, `weylPresentation_smul`,
  `weylPresentation_neg`, `weylPresentation_append`, `weylPresentation_sumElim`, `weylFibre_smul`,
  `weylFibre_neg`, `weylFibre_sumElim`, `exists_eq_weylPresentation`,
  `weylFibre_eq_of_weylPresentation_eq` (presentation independence of the fibres).
* `hasSum_inner_of_hasSum_norm_sq` (Parseval polarised), `eq_of_forall_compLpL_comp_eq`,
  `adjoint_weylIntertwiner` (`U` is unitary), `fourierMultiplier_injective`,
  `fourierMultiplier_eq_weylIntertwiner_mul`, `weylPresentation_mul_of_parseval`,
  `weylPresentation_star_of_parseval`, `weylFibre_mul_of_weylPresentation_mul`,
  `weylFibre_star_of_weylPresentation_star` (the fibres are a `*`-representation),
  `weylPresentation_const`, `weylFibre_const` (the scalars).
* `twistedOp_map`, `weylFibre_map` (presentations pushed forward along an embedding).
* `momentum_gaussian_smul_const_one`, `fourierMultiplier_heatSymbol`, `weylPresentation_heat`: the
  heat operator `e^{-s|E|²}` as a momentum and as a translation integral with the heat kernel;
  `fourierMultiplier_eq_weakIntegral_gaussianKernel` (a Gaussian multiplier is a translation
  integral); `heat_mul_weyl_mul_heat`, `heat_mul_sum_mul_heat_eq_weylPresentation`: the heat
  sandwich of a sum of normal-form terms is the presentation with the regularized densities
  ([LP1, eq:diag-regularized-kernel] on `L²(ℝ^ι; F)`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.1, proof of prop:diag-local-norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory BoundedContinuousFunction FourierTransform Complex Filter Topology
open scoped ENNReal RealInnerProductSpace InnerProductSpace

namespace MeasureTheory.Lp

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Joint measurability of matrix coefficients -/

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [CompleteSpace H] in
/-- **Carathéodory**: the matrix coefficients `⟪v, T s w⟫` of a weakly measurable family are
jointly measurable in `((v, w), s)`. -/
theorem stronglyMeasurable_inner_uncurry [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {T : V → H →L[ℂ] H}
    (hT : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) :
    StronglyMeasurable fun q : (H × H) × V ↦ ⟪q.1.1, T q.2 q.1.2⟫_ℂ :=
  stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (q : H × H) s ↦ ⟪q.1, T s q.2⟫_ℂ)
    (fun s ↦ continuous_fst.inner ((T s).continuous.comp continuous_snd)) fun q ↦ hT q.1 q.2

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [CompleteSpace H] in
/-- The matrix coefficients `⟪a ξ, T s (b ξ)⟫` along two measurable functions are jointly
measurable in `(ξ, s)`. -/
theorem aestronglyMeasurable_inner_apply_prod [SecondCountableTopology H] {T : V → H →L[ℂ] H}
    (hT : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) {μ ν : Measure V} [SFinite ν]
    {a b : V → H} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun p : V × V ↦ ⟪a p.1, T p.2 (b p.1)⟫_ℂ) (μ.prod ν) := by
  borelize H
  have hm : Measurable fun p : V × V ↦ ((ha.mk a p.1, hb.mk b p.1), p.2) :=
    ((ha.stronglyMeasurable_mk.measurable.comp measurable_fst).prodMk
      (hb.stronglyMeasurable_mk.measurable.comp measurable_fst)).prodMk measurable_snd
  refine ⟨(fun q : (H × H) × V ↦ ⟪q.1.1, T q.2 q.1.2⟫_ℂ) ∘
    (fun p : V × V ↦ ((ha.mk a p.1, hb.mk b p.1), p.2)),
    (stronglyMeasurable_inner_uncurry hT).comp_measurable hm, ?_⟩
  filter_upwards [Measure.QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst
      ha.ae_eq_mk, Measure.QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst
      hb.ae_eq_mk] with p h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-! ### The twisted symbol -/

section Symbol

variable {ν : Measure V} {h : V → ℂ} {T : V → H →L[ℂ] H}

theorem norm_smul_twist_le {A : H →L[ℂ] H} (hA : ‖A‖ ≤ 1) {a c : ℂ} {C : ℝ} (hc : ‖c‖ ≤ C) :
    ‖(a * c) • A‖ ≤ C * ‖a‖ := by
  rw [norm_smul, norm_mul, mul_comm C]
  calc ‖a‖ * ‖c‖ * ‖A‖ ≤ ‖a‖ * ‖c‖ * 1 := mul_le_mul_of_nonneg_left hA (by positivity)
    _ ≤ ‖a‖ * C * 1 := by gcongr
    _ = ‖a‖ * C := mul_one _

omit [InnerProductSpace ℝ V] in
theorem weakIntegrable_smul_twist (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) {c : V → ℂ} (hcm : Continuous c)
    {C : ℝ} (hc : ∀ s, ‖c s‖ ≤ C) :
    ContinuousLinearMap.WeakIntegrable (fun s ↦ (h s * c s) • T s) ν := by
  refine .of_bound (hh.norm.const_mul C)
    (ae_of_all _ fun s ↦ norm_smul_twist_le (hT1 s) (hc s)) fun v w ↦ ?_
  simp only [_root_.smul_apply, inner_smul_right]
  exact (hh.aestronglyMeasurable.mul hcm.aestronglyMeasurable).mul
    (hTm v w).aestronglyMeasurable

omit [InnerProductSpace ℝ V] in
theorem integrable_mul_inner_twist (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) {c : V → ℂ} (hcm : Continuous c)
    {C : ℝ} (hc : ∀ s, ‖c s‖ ≤ C) (v w : H) :
    Integrable (fun s ↦ h s * c s * ⟪v, T s w⟫_ℂ) ν := by
  have := (weakIntegrable_smul_twist hh hT1 hTm hcm hc).integrable_inner v w
  simpa only [_root_.smul_apply, inner_smul_right] using this

theorem norm_fourierChar_coe_le (x : ℝ) : ‖((Real.fourierChar x : Circle) : ℂ)‖ ≤ 1 := by
  rw [Circle.norm_coe]

variable (ν h T) in
/-- The twisted operator `∫ h s 𝐞 ⟪s, ξ⟫ T s dν(s)` at the frequency `ξ`. -/
def twistedOp (ξ : V) : H →L[ℂ] H :=
  ContinuousLinearMap.weakIntegral ν fun s ↦
    (h s * ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ)) • T s

theorem inner_twistedOp (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (ξ : V) (v w : H) :
    ⟪v, twistedOp ν h T ξ w⟫_ℂ =
      ∫ s, h s * ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) * ⟪v, T s w⟫_ℂ ∂ν := by
  rw [twistedOp, ContinuousLinearMap.inner_weakIntegral (weakIntegrable_smul_twist hh hT1 hTm
    (by fun_prop) fun s ↦ norm_fourierChar_coe_le _)]
  simp only [_root_.smul_apply, inner_smul_right]

theorem norm_twistedOp_le (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (ξ : V) :
    ‖twistedOp ν h T ξ‖ ≤ ∫ s, ‖h s‖ ∂ν := by
  have h1 := ContinuousLinearMap.norm_weakIntegral_le (weakIntegrable_smul_twist hh hT1 hTm
    (by fun_prop : Continuous fun s ↦ ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ))
    fun s ↦ norm_fourierChar_coe_le _) (hh.norm.const_mul 1)
    (ae_of_all _ fun s ↦ norm_smul_twist_le (hT1 s) (norm_fourierChar_coe_le _))
  simp only [one_mul] at h1
  rw [twistedOp]
  exact h1

theorem norm_twistedOp_sub_le (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (ξ ξ' : V) :
    ‖twistedOp ν h T ξ - twistedOp ν h T ξ'‖ ≤
      ∫ s, ‖((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) -
        ((Real.fourierChar ⟪s, ξ'⟫ : Circle) : ℂ)‖ * ‖h s‖ ∂ν := by
  set c : V → ℂ := fun s ↦ ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) -
    ((Real.fourierChar ⟪s, ξ'⟫ : Circle) : ℂ) with hcdef
  have hcm : Continuous c := by fun_prop
  have hc2 (s : V) : ‖c s‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)
  have hW := weakIntegrable_smul_twist (ν := ν) hh hT1 hTm hcm hc2
  have he : twistedOp ν h T ξ - twistedOp ν h T ξ' =
      ContinuousLinearMap.weakIntegral ν fun s ↦ (h s * c s) • T s := by
    refine ContinuousLinearMap.eq_weakIntegral_of_inner hW fun v w ↦ ?_
    rw [_root_.sub_apply, inner_sub_right, inner_twistedOp hh hT1 hTm,
      inner_twistedOp hh hT1 hTm, ← integral_sub
        (integrable_mul_inner_twist hh hT1 hTm (by fun_prop) (fun s ↦ norm_fourierChar_coe_le _)
          v w)
        (integrable_mul_inner_twist hh hT1 hTm (by fun_prop) (fun s ↦ norm_fourierChar_coe_le _)
          v w)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [hcdef, _root_.smul_apply, inner_smul_right]
    ring
  rw [he]
  refine ContinuousLinearMap.norm_weakIntegral_le hW ?_
    (ae_of_all _ fun s ↦ norm_smul_twist_le (hT1 s) le_rfl)
  refine (hh.norm.const_mul 2).mono'
    (hcm.norm.aestronglyMeasurable.mul hh.norm.aestronglyMeasurable)
    (ae_of_all _ fun s ↦ ?_)
  rw [norm_mul, norm_norm, norm_norm]
  exact mul_le_mul_of_nonneg_right (hc2 s) (norm_nonneg _)

theorem continuous_twistedOp (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) : Continuous (twistedOp ν h T) := by
  refine continuous_iff_continuousAt.2 fun ξ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ξ' ↦ norm_twistedOp_sub_le hh hT1 hTm ξ' ξ) ?_
  have hc : Continuous fun ξ' : V ↦ ∫ s, ‖((Real.fourierChar ⟪s, ξ'⟫ : Circle) : ℂ) -
      ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ)‖ * ‖h s‖ ∂ν := by
    refine continuous_of_dominated (bound := fun s ↦ 2 * ‖h s‖)
      (fun ξ' ↦ ((by fun_prop : Continuous fun s : V ↦ ‖((Real.fourierChar ⟪s, ξ'⟫ : Circle) : ℂ) -
        ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ)‖).aestronglyMeasurable.mul
          hh.norm.aestronglyMeasurable))
      (fun ξ' ↦ ae_of_all _ fun s ↦ ?_) (hh.norm.const_mul 2) (ae_of_all _ fun s ↦ by fun_prop)
    rw [norm_mul, norm_norm, norm_norm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)) (norm_nonneg _)
  simpa using hc.tendsto ξ

/-- **An operator commuting with the family commutes with the twisted operator**: if
`T s P = P T s` for every `s`, then `(∫ h s 𝐞 ⟪s, ξ⟫ T s dν) P = P (∫ h s 𝐞 ⟪s, ξ⟫ T s dν)`. -/
theorem twistedOp_comp_eq_comp_twistedOp (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) {P : H →L[ℂ] H}
    (hP : ∀ s, T s ∘L P = P ∘L T s) (ξ : V) :
    twistedOp ν h T ξ ∘L P = P ∘L twistedOp ν h T ξ := by
  have hW := weakIntegrable_smul_twist hh hT1 hTm
    (by fun_prop : Continuous fun s ↦ ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ))
    fun s ↦ norm_fourierChar_coe_le _
  rw [twistedOp, ContinuousLinearMap.weakIntegral_comp hW,
    ContinuousLinearMap.comp_weakIntegral hW]
  congr 1
  funext s
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hP s]

variable (ν h T) in
/-- **The twisted symbol** `ξ ↦ ∫ h s 𝐞 ⟪s, ξ⟫ T s dν(s)`, a bounded continuous field of operators
(bounded by `∫ ‖h‖ dν`). -/
def twistedSymbol (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) : V →ᵇ (H →L[ℂ] H) :=
  ofNormedAddCommGroup (twistedOp ν h T) (continuous_twistedOp hh hT1 hTm) (∫ s, ‖h s‖ ∂ν)
    (norm_twistedOp_le hh hT1 hTm)

theorem twistedSymbol_apply (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (ξ : V) :
    twistedSymbol ν h T hh hT1 hTm ξ = twistedOp ν h T ξ := rfl

/-! ### The twisted translations are a Fourier multiplier -/

variable [FiniteDimensional ℝ V] [SecondCountableTopology H]

/-! ### The norm of a Fourier multiplier -/

omit [SecondCountableTopology H] in
/-- **The norm of a Fourier multiplier is the sup norm of its field**: conjugation by the Fourier
transform is an isometric star automorphism. -/
theorem norm_fourierMultiplier (G : V →ᵇ (H →L[ℂ] H)) : ‖fourierMultiplierStarAlgHom H G‖ =
    ‖G‖ := by
  rw [← norm_mulL_eq (p := 2) (μ := (volume : Measure V)) G]
  exact NonUnitalStarAlgHom.norm_map (fourierTransformₗᵢ V H).symm.conjStarAlgEquiv
    (fourierTransformₗᵢ V H).symm.conjStarAlgEquiv.injective (mulL 2 volume G)

/-! ### Bounded fields from weakly measurable families -/

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- A weakly measurable family of contractions of a separable Hilbert space is a bounded field
(Pettis, `HilbertBasis.aestronglyMeasurable_of_inner`). -/
theorem isBoundedField_of_weak {A : V → H →L[ℂ] H}
    (hAm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, A s w⟫_ℂ) (hA1 : ∀ s, ‖A s‖ ≤ 1)
    (μ : Measure V) : IsBoundedField A μ := by
  obtain ⟨w, _, ⟨b⟩⟩ := exists_countable_hilbertBasis ℂ H
  exact ⟨fun v ↦ b.aestronglyMeasurable_of_inner fun i ↦ (hAm (b i) v).aestronglyMeasurable, 1,
    ae_of_all _ hA1⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V]
  [CompleteSpace H] [SecondCountableTopology H] in
theorem stronglyMeasurable_inner_comp {A : V → H →L[ℂ] H}
    (hAm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, A s w⟫_ℂ) {f : V → V} (hf : Measurable f) :
    ∀ v w, StronglyMeasurable fun s ↦ ⟪v, A (f s) w⟫_ℂ :=
  fun v w ↦ (hAm v w).comp_measurable hf

omit [SecondCountableTopology H] in
/-- The matrix coefficients of a twisted translation in Fourier variables. -/
theorem inner_smul_translate_mulL (Φ Ψ : Lp H 2 (volume : Measure V)) (s : V) :
    ⟪Φ, (h s • (translate H (-s) ∘L mulL 2 volume (const V (T s)))) Ψ⟫_ℂ =
      ∫ ξ, h s * ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) * ⟪(𝓕 Φ) ξ, T s ((𝓕 Ψ) ξ)⟫_ℂ := by
  rw [_root_.smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply, inner_translate_neg,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL (const V (T s)) (𝓕 Ψ)] with ξ hξ
  rw [fourier_mulL_const, hξ, const_apply, mul_assoc]

/-- The joint integrand of the twisted translations is integrable on `volume × ν`. -/
theorem integrable_uncurry_twist [SFinite ν] (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (Φ Ψ : Lp H 2 (volume : Measure V)) :
    Integrable (Function.uncurry fun ξ s ↦
      h s * ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) * ⟪(𝓕 Φ) ξ, T s ((𝓕 Ψ) ξ)⟫_ℂ)
      ((volume : Measure V).prod ν) := by
  have hab : Integrable fun ξ ↦ ‖(𝓕 Φ) ξ‖ * ‖(𝓕 Ψ) ξ‖ :=
    (Lp.memLp (𝓕 Φ)).norm.integrable_mul (Lp.memLp (𝓕 Ψ)).norm
  refine (hab.mul_prod hh.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · exact ((hh.aestronglyMeasurable.comp_snd).mul
      (by fun_prop : Continuous fun p : V × V ↦
        ((Real.fourierChar ⟪p.2, p.1⟫ : Circle) : ℂ)).aestronglyMeasurable).mul
      (aestronglyMeasurable_inner_apply_prod hTm (Lp.aestronglyMeasurable _)
        (Lp.aestronglyMeasurable _))
  · obtain ⟨ξ, s⟩ := p
    simp only [Function.uncurry_apply_pair, norm_mul, Circle.norm_coe, mul_one]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hTb : ‖T s ((𝓕 Ψ) ξ)‖ ≤ ‖(𝓕 Ψ) ξ‖ :=
      ((T s).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT1 s))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hTb (norm_nonneg _))

/-- The twisted translations `h s τ_{-s} (1 ⊗ T s)` are weakly integrable. -/
theorem weakIntegrable_smul_translate_mulL [SFinite ν] (hh : Integrable h ν)
    (hT1 : ∀ s, ‖T s‖ ≤ 1) (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) :
    ContinuousLinearMap.WeakIntegrable
      (fun s ↦ h s • (translate H (-s) ∘L mulL 2 volume (const V (T s)))) ν := by
  refine .of_bound hh.norm (ae_of_all _ fun s ↦ ?_) fun Φ Ψ ↦ ?_
  · rw [norm_smul]
    refine mul_le_of_le_one_right (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ?_)
    calc ‖translate H (-s)‖ * ‖mulL 2 volume (const V (T s))‖ ≤ 1 * 1 := by
          gcongr
          · exact LinearIsometry.norm_toContinuousLinearMap_le _
          · exact (norm_mulL_le _).trans
              ((BoundedContinuousFunction.norm_const_le _).trans (hT1 s))
      _ = 1 := one_mul 1
  · have he : (fun s ↦ ⟪Φ, (h s • (translate H (-s) ∘L mulL 2 volume (const V (T s)))) Ψ⟫_ℂ) =
        fun s ↦ ∫ ξ, h s * ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) *
          ⟪(𝓕 Φ) ξ, T s ((𝓕 Ψ) ξ)⟫_ℂ := funext (inner_smul_translate_mulL Φ Ψ)
    rw [he]
    exact (integrable_uncurry_twist hh hT1 hTm Φ Ψ).integral_prod_right.aestronglyMeasurable

/-- **The weak-operator integral of the translations twisted by `T` is the Fourier multiplier of
the twisted symbol**: on `L²(V; H)`,
`∫ h s τ_{-s} (1 ⊗ T s) dν(s) = 𝓕⁻ ∘ M_{twistedSymbol ν h T} ∘ 𝓕`, `τ_{-s} f = f (· + s)`. -/
theorem weakIntegral_translate_mulL_eq_fourierMultiplier [SFinite ν] (hh : Integrable h ν)
    (hT1 : ∀ s, ‖T s‖ ≤ 1) (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) :
    ContinuousLinearMap.weakIntegral ν
        (fun s ↦ h s • (translate H (-s) ∘L mulL 2 volume (const V (T s)))) =
      fourierMultiplierStarAlgHom H (twistedSymbol ν h T hh hT1 hTm) := by
  refine (ContinuousLinearMap.eq_weakIntegral_of_inner
    (weakIntegrable_smul_translate_mulL hh hT1 hTm) fun Φ Ψ ↦ ?_).symm
  have hL : ⟪Φ, fourierMultiplierStarAlgHom H (twistedSymbol ν h T hh hT1 hTm) Ψ⟫_ℂ =
      ∫ ξ, ∫ s, h s * ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) *
        ⟪(𝓕 Φ) ξ, T s ((𝓕 Ψ) ξ)⟫_ℂ ∂ν := by
    rw [inner_fourierMultiplier]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ inner_twistedOp hh hT1 hTm ξ _ _)
  have hR : ∫ s, ⟪Φ, (h s • (translate H (-s) ∘L mulL 2 volume (const V (T s)))) Ψ⟫_ℂ ∂ν =
      ∫ s, (∫ ξ, h s * ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) *
        ⟪(𝓕 Φ) ξ, T s ((𝓕 Ψ) ξ)⟫_ℂ) ∂ν :=
    integral_congr_ae (ae_of_all _ (inner_smul_translate_mulL Φ Ψ))
  rw [hL, hR, integral_integral_swap (integrable_uncurry_twist hh hT1 hTm Φ Ψ)]

end Symbol

/-- The translations `h s τ_{-s}` are weakly integrable for integrable `h`. -/
theorem weakIntegrable_smul_translate [FiniteDimensional ℝ V] {ν : Measure V} {h : V → ℂ}
    (hh : Integrable h ν) :
    ContinuousLinearMap.WeakIntegrable (fun s ↦ h s • translate H (-s)) ν := by
  refine .of_bound hh.norm (ae_of_all _ fun t ↦ ?_) fun x y ↦ ?_
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (LinearIsometry.norm_toContinuousLinearMap_le _)
  · simp only [_root_.smul_apply, inner_smul_right]
    exact hh.aestronglyMeasurable.mul (continuous_inner_translate_neg x y).aestronglyMeasurable

/-! ### The unitaries `U₁` and `U₂` -/

section Unitaries

variable [FiniteDimensional ℝ V] [SecondCountableTopology H] {T W : V → H →L[ℂ] H}

/-- The Fourier conjugation `M ↦ 𝓕⁻ ∘ M ∘ 𝓕` on `L²(V; H)`, a star automorphism. -/
local notation "𝓒" =>
  LinearIsometryEquiv.conjStarAlgEquiv (LinearIsometryEquiv.symm (fourierTransformₗᵢ V H))

omit [SecondCountableTopology H] in
theorem norm_conj_le (M : Lp H 2 (volume : Measure V) →L[ℂ] Lp H 2 (volume : Measure V)) :
    ‖𝓒 M‖ ≤ ‖M‖ :=
  (NonUnitalStarAlgHom.norm_map (fourierTransformₗᵢ V H).symm.conjStarAlgEquiv
    (fourierTransformₗᵢ V H).symm.conjStarAlgEquiv.injective M).le

omit [SecondCountableTopology H] in
/-- **The Weyl unitary is the Fourier conjugate of a translation.** -/
theorem weyl_eq_conj (δ : V) : weyl H δ = 𝓒 (translate H ((2 * Real.pi)⁻¹ • δ)) := by
  ext1 f
  rw [weyl, mulL_charField_eq]
  rfl

omit [SecondCountableTopology H] in
theorem fourierMultiplier_eq_conj (G : V →ᵇ (H →L[ℂ] H)) :
    fourierMultiplierStarAlgHom H G = 𝓒 (mulL 2 volume G) := rfl

/-- The field `ξ ↦ W (2π ξ)` of `U₁` (in Fourier variables). -/
def fieldOne (W : V → H →L[ℂ] H) (c : ℝ) (ξ : V) : H →L[ℂ] H := W ((c * (2 * Real.pi)) • ξ)

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem ae_comp_sub (v : V) {Q : V → Prop} (h : ∀ᵐ y, Q y) : ∀ᵐ x, Q (x - v) :=
  (measurePreserving_sub_right volume v).quasiMeasurePreserving.ae h

/-- **`U₁` against a translation in Fourier variables**: with `W` additive,
`M_{W(2π ·)} τ_v = τ_v (1 ⊗ W (2π v)) M_{W(2π ·)}`. -/
theorem mulField_fieldOne_translate (hW_add : ∀ a b, W (a + b) = W a ∘L W b)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1) (v : V) :
    mulField 2 volume (fieldOne W 1) ∘L translate H v =
      translate H v ∘L mulL 2 volume (const V (W ((2 * Real.pi) • v))) ∘L
        mulField 2 volume (fieldOne W 1) := by
  have hb : IsBoundedField (fieldOne W 1) (volume : Measure V) :=
    isBoundedField_of_weak (stronglyMeasurable_inner_comp hWm (by fun_prop)) (fun _ ↦ hW1 _) _
  ext1 f
  refine Lp.ext ?_
  set g := mulField 2 volume (fieldOne W 1) f
  set g' := mulL 2 volume (const V (W ((2 * Real.pi) • v))) g
  filter_upwards [coeFn_mulField hb (translate H v f), coeFn_translate v f, coeFn_translate v g',
    ae_comp_sub v (coeFn_mulL (const V (W ((2 * Real.pi) • v))) g),
    ae_comp_sub v (coeFn_mulField hb f)] with x h₁ h₂ h₃ h₄ h₅
  simp only [ContinuousLinearMap.comp_apply] at h₁ h₃ ⊢
  rw [h₁, h₂, h₃, h₄, const_apply, h₅]
  simp only [fieldOne, one_mul]
  rw [← ContinuousLinearMap.comp_apply, ← hW_add, smul_sub, add_sub_cancel]

/-- **`U₂` against a translation**: with `T` additive,
`M_{T(-·)} τ_{-s} = τ_{-s} (1 ⊗ T s) M_{T(-·)}`. -/
theorem mulField_neg_translate_neg (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1) (s : V) :
    mulField 2 volume (fun z ↦ T (-z)) ∘L translate H (-s) =
      translate H (-s) ∘L mulL 2 volume (const V (T s)) ∘L mulField 2 volume (fun z ↦ T (-z)) := by
  have hb : IsBoundedField (fun z ↦ T (-z)) (volume : Measure V) :=
    isBoundedField_of_weak (stronglyMeasurable_inner_comp hTm measurable_neg) (fun _ ↦ hT1 _) _
  ext1 f
  refine Lp.ext ?_
  set g := mulField 2 volume (fun z ↦ T (-z)) f
  set g' := mulL 2 volume (const V (T s)) g
  filter_upwards [coeFn_mulField hb (translate H (-s) f), coeFn_translate (-s) f,
    coeFn_translate (-s) g', ae_comp_sub (-s) (coeFn_mulL (const V (T s)) g),
    ae_comp_sub (-s) (coeFn_mulField hb f)] with x h₁ h₂ h₃ h₄ h₅
  simp only [ContinuousLinearMap.comp_apply] at h₁ h₃ ⊢
  rw [h₁, h₂, h₃, h₄, const_apply, h₅, ← ContinuousLinearMap.comp_apply, ← hT_add]
  congr 2
  abel

theorem isBoundedField_fieldOne (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ)
    (hW1 : ∀ a, ‖W a‖ ≤ 1) (c : ℝ) : IsBoundedField (fieldOne W c) (volume : Measure V) :=
  isBoundedField_of_weak (stronglyMeasurable_inner_comp hWm (by fun_prop)) (fun _ ↦ hW1 _) _

theorem isBoundedField_comp_neg (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hT1 : ∀ a, ‖T a‖ ≤ 1) : IsBoundedField (fun z ↦ T (-z)) (volume : Measure V) :=
  isBoundedField_of_weak (stronglyMeasurable_inner_comp hTm measurable_neg) (fun _ ↦ hT1 _) _

variable (T W) in
/-- **The intertwiner** `U = U₂ U₁` of the proof of [LP1, prop:diag-local-norm]:
`U₁ = 𝓕⁻ M_{W(2π ·)} 𝓕` and `U₂ = M_{T(-·)}`. -/
def weylIntertwiner : Lp H 2 (volume : Measure V) →L[ℂ] Lp H 2 (volume : Measure V) :=
  mulField 2 volume (fun z ↦ T (-z)) * 𝓒 (mulField 2 volume (fieldOne W 1))

variable (T W) in
/-- The inverse `U₁⁻¹ U₂⁻¹` of `weylIntertwiner`. -/
def weylIntertwinerInv : Lp H 2 (volume : Measure V) →L[ℂ] Lp H 2 (volume : Measure V) :=
  𝓒 (mulField 2 volume (fieldOne W (-1))) * mulField 2 volume T

theorem weylIntertwiner_mul_inv (hT_add : ∀ a b, T (a + b) = T a ∘L T b) (hT_zero : T 0 = 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1) :
    weylIntertwiner T W * weylIntertwinerInv T W = 1 := by
  have hT : IsBoundedField T (volume : Measure V) := isBoundedField_of_weak hTm hT1 _
  rw [weylIntertwiner, weylIntertwinerInv, mul_assoc, ← mul_assoc (𝓒 _), ← map_mul,
    ContinuousLinearMap.mul_def (mulField 2 volume (fieldOne W 1)),
    mulField_comp_mulField (isBoundedField_fieldOne hWm hW1 1)
      (isBoundedField_fieldOne hWm hW1 (-1))]
  have h1 : (fun ξ ↦ fieldOne W 1 ξ ∘L fieldOne W (-1) ξ) = fun _ ↦ (1 : H →L[ℂ] H) := by
    funext ξ
    rw [fieldOne, fieldOne, ← hW_add, neg_mul, neg_smul, add_neg_cancel, hW_zero]
  rw [h1, mulField_one, map_one, one_mul, ContinuousLinearMap.mul_def,
    mulField_comp_mulField (isBoundedField_comp_neg hTm hT1) hT]
  have h2 : (fun z ↦ T (-z) ∘L T z) = fun _ ↦ (1 : H →L[ℂ] H) := by
    funext z
    rw [← hT_add, neg_add_cancel, hT_zero]
  rw [h2, mulField_one]

theorem weylIntertwinerInv_mul (hT_add : ∀ a b, T (a + b) = T a ∘L T b) (hT_zero : T 0 = 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1) :
    weylIntertwinerInv T W * weylIntertwiner T W = 1 := by
  have hT : IsBoundedField T (volume : Measure V) := isBoundedField_of_weak hTm hT1 _
  rw [weylIntertwiner, weylIntertwinerInv, mul_assoc, ← mul_assoc (mulField 2 volume T),
    ContinuousLinearMap.mul_def (mulField 2 volume T),
    mulField_comp_mulField hT (isBoundedField_comp_neg hTm hT1)]
  have h2 : (fun z ↦ T z ∘L T (-z)) = fun _ ↦ (1 : H →L[ℂ] H) := by
    funext z
    rw [← hT_add, add_neg_cancel, hT_zero]
  rw [h2, mulField_one, one_mul, ← map_mul, ContinuousLinearMap.mul_def,
    mulField_comp_mulField (isBoundedField_fieldOne hWm hW1 (-1))
      (isBoundedField_fieldOne hWm hW1 1)]
  have h1 : (fun ξ ↦ fieldOne W (-1) ξ ∘L fieldOne W 1 ξ) = fun _ ↦ (1 : H →L[ℂ] H) := by
    funext ξ
    rw [fieldOne, fieldOne, ← hW_add, neg_mul, neg_smul, neg_add_cancel, hW_zero]
  rw [h1, mulField_one, map_one]

theorem norm_weylIntertwiner_le (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hT1 : ∀ a, ‖T a‖ ≤ 1) (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ)
    (hW1 : ∀ a, ‖W a‖ ≤ 1) : ‖weylIntertwiner T W‖ ≤ 1 := by
  have h1 : ‖mulField 2 (volume : Measure V) (fun z ↦ T (-z))‖ ≤ 1 :=
    norm_mulField_le (isBoundedField_comp_neg hTm hT1) zero_le_one
      (ae_of_all _ fun z ↦ hT1 (-z))
  have h2 : ‖mulField 2 (volume : Measure V) (fieldOne W 1)‖ ≤ 1 :=
    norm_mulField_le (isBoundedField_fieldOne hWm hW1 1) zero_le_one
      (ae_of_all _ fun ξ ↦ hW1 _)
  have h3 := (norm_conj_le (mulField 2 (volume : Measure V) (fieldOne W 1))).trans h2
  calc ‖weylIntertwiner T W‖
      ≤ ‖mulField 2 (volume : Measure V) (fun z ↦ T (-z))‖ *
          ‖𝓒 (mulField 2 (volume : Measure V) (fieldOne W 1))‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h3 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_weylIntertwinerInv_le (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hT1 : ∀ a, ‖T a‖ ≤ 1) (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ)
    (hW1 : ∀ a, ‖W a‖ ≤ 1) : ‖weylIntertwinerInv T W‖ ≤ 1 := by
  have h1 : ‖mulField 2 (volume : Measure V) T‖ ≤ 1 :=
    norm_mulField_le (isBoundedField_of_weak hTm hT1 _) zero_le_one (ae_of_all _ fun z ↦ hT1 z)
  have h2 : ‖mulField 2 (volume : Measure V) (fieldOne W (-1))‖ ≤ 1 :=
    norm_mulField_le (isBoundedField_fieldOne hWm hW1 (-1)) zero_le_one
      (ae_of_all _ fun ξ ↦ hW1 _)
  have h3 := (norm_conj_le (mulField 2 (volume : Measure V) (fieldOne W (-1)))).trans h2
  calc ‖weylIntertwinerInv T W‖
      ≤ ‖𝓒 (mulField 2 (volume : Measure V) (fieldOne W (-1)))‖ *
          ‖mulField 2 (volume : Measure V) T‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul h3 h1 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [CompleteSpace H]
  [SecondCountableTopology H] in
theorem fourierChar_neg_inv_twoPi (δ z : V) :
    ((Real.fourierChar ⟪(2 * Real.pi)⁻¹ • (-δ), z⟫ : Circle) : ℂ) = cexp (⟪δ, -z⟫ * I) := by
  rw [Real.fourierChar_apply, real_inner_smul_left, inner_neg_left, inner_neg_right, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- **`U` against a Weyl unitary**: for `δ` covariant (`T t W δ = e^{i⟨δ, t⟩} W δ T t`),
`U e^{i⟨δ, A⟩} = (1 ⊗ W δ) U`. -/
theorem weylIntertwiner_mul_weyl (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ)
    (hW1 : ∀ a, ‖W a‖ ≤ 1) {δ : V} (hcov : ∀ t, T t ∘L W δ = cexp (⟪δ, t⟫ * I) • (W δ ∘L T t)) :
    weylIntertwiner T W * weyl H δ = mulL 2 volume (const V (W δ)) * weylIntertwiner T W := by
  set U₂ := mulField 2 (volume : Measure V) (fun z ↦ T (-z))
  set M₁ := mulField 2 (volume : Measure V) (fieldOne W 1)
  set MW := mulL 2 (volume : Measure V) (const V (W δ))
  have hv : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • δ) = δ := by
    rw [smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
  have hMW : MW = 𝓒 (mulL 2 volume (const V (W δ))) := (fourierMultiplier_const _).symm
  have h1 : 𝓒 M₁ * weyl H δ = weyl H δ * MW * 𝓒 M₁ := by
    rw [weyl_eq_conj, ← map_mul, hMW, ← map_mul, ← map_mul]
    congr 1
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      mulField_fieldOne_translate hW_add hWm hW1, hv]
    rfl
  have h2 : U₂ * weyl H δ = weyl H δ * U₂ := by
    rw [weyl, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      mulField_comp_mulL (isBoundedField_comp_neg hTm hT1) fun z ↦ ?_]
    ext v
    simp [charField_apply]
  have h3 : U₂ * MW = weyl H (-δ) * MW * U₂ := by
    rw [weyl, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← mulL_mul, mulField_comp_mulL (isBoundedField_comp_neg hTm hT1) fun z ↦ ?_]
    rw [const_apply, hcov (-z)]
    ext v
    simp only [ContinuousLinearMap.smul_comp, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      coe_mul, Pi.mul_apply, charField_apply, const_apply, smul_mul_assoc, one_mul,
      fourierChar_neg_inv_twoPi]
  calc weylIntertwiner T W * weyl H δ = U₂ * (𝓒 M₁ * weyl H δ) := mul_assoc _ _ _
    _ = U₂ * weyl H δ * MW * 𝓒 M₁ := by rw [h1]; simp only [mul_assoc]
    _ = weyl H δ * (U₂ * MW) * 𝓒 M₁ := by rw [h2]; simp only [mul_assoc]
    _ = weyl H δ * weyl H (-δ) * MW * (U₂ * 𝓒 M₁) := by rw [h3]; simp only [mul_assoc]
    _ = MW * weylIntertwiner T W := by rw [← weyl_add, add_neg_cancel, weyl_zero, one_mul]; rfl

/-- **`U₁` commutes with Fourier multipliers** whose field commutes with `W` pointwise. -/
theorem conj_mulField_fieldOne_mul_fourierMultiplier
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    {G : V →ᵇ (H →L[ℂ] H)} (hG : ∀ ξ, fieldOne W 1 ξ ∘L G ξ = G ξ ∘L fieldOne W 1 ξ) :
    𝓒 (mulField 2 volume (fieldOne W 1)) * fourierMultiplierStarAlgHom H G =
      fourierMultiplierStarAlgHom H G * 𝓒 (mulField 2 volume (fieldOne W 1)) := by
  rw [fourierMultiplier_eq_conj, ← map_mul, ← map_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, mulField_comp_mulL (isBoundedField_fieldOne hWm hW1 1) hG]

/-- **`U` against a translation**: `U τ_{-s} = τ_{-s} (1 ⊗ T s) U`. -/
theorem weylIntertwiner_mul_translate_neg (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1) (s : V) :
    weylIntertwiner T W * translate H (-s) =
      translate H (-s) * mulL 2 volume (const V (T s)) * weylIntertwiner T W := by
  have h1 : 𝓒 (mulField 2 volume (fieldOne W 1)) * translate H (-s) =
      translate H (-s) * 𝓒 (mulField 2 volume (fieldOne W 1)) := by
    rw [translate_eq_fourierMultiplier, neg_neg]
    exact conj_mulField_fieldOne_mul_fourierMultiplier hWm hW1 fun ξ ↦ by
      ext v
      simp [charField_apply]
  have h2 : mulField 2 volume (fun z ↦ T (-z)) * translate H (-s) =
      translate H (-s) * mulL 2 volume (const V (T s)) * mulField 2 volume (fun z ↦ T (-z)) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      mulField_neg_translate_neg hT_add hTm hT1]
    rfl
  rw [weylIntertwiner, mul_assoc, h1, ← mul_assoc, h2, mul_assoc _ (mulField _ _ _)]

/-- **`U` commutes with a Fock operator** commuting with `T` and `W`. -/
theorem weylIntertwiner_mul_mulL_const (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hT1 : ∀ a, ‖T a‖ ≤ 1) (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ)
    (hW1 : ∀ a, ‖W a‖ ≤ 1) {ρ : H →L[ℂ] H} (hTρ : ∀ t, T t ∘L ρ = ρ ∘L T t)
    (hWρ : ∀ a, W a ∘L ρ = ρ ∘L W a) :
    weylIntertwiner T W * mulL 2 volume (const V ρ) =
      mulL 2 volume (const V ρ) * weylIntertwiner T W := by
  have h1 : 𝓒 (mulField 2 volume (fieldOne W 1)) * mulL 2 volume (const V ρ) =
      mulL 2 volume (const V ρ) * 𝓒 (mulField 2 volume (fieldOne W 1)) := by
    rw [← fourierMultiplier_const]
    exact conj_mulField_fieldOne_mul_fourierMultiplier hWm hW1 fun ξ ↦ hWρ _
  have h2 : mulField 2 volume (fun z ↦ T (-z)) * mulL 2 volume (const V ρ) =
      mulL 2 volume (const V ρ) * mulField 2 volume (fun z ↦ T (-z)) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      mulField_comp_mulL (G' := const V ρ) (isBoundedField_comp_neg hTm hT1) fun z ↦ by
        rw [const_apply]
        exact hTρ _]
  rw [weylIntertwiner, mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

/-- **`U` against the momentum of a Fourier–Stieltjes symbol**:
`U (∫ h s τ_{-s} dν) = (∫ h s τ_{-s} (1 ⊗ T s) dν) U`. -/
theorem weylIntertwiner_mul_weakIntegral (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    {ν : Measure V} [SFinite ν] {h : V → ℂ} (hh : Integrable h ν) :
    weylIntertwiner T W * ContinuousLinearMap.weakIntegral ν (fun s ↦ h s • translate H (-s)) =
      ContinuousLinearMap.weakIntegral ν
          (fun s ↦ h s • (translate H (-s) ∘L mulL 2 volume (const V (T s)))) *
        weylIntertwiner T W := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_weakIntegral (weakIntegrable_smul_translate hh),
    ContinuousLinearMap.weakIntegral_comp (weakIntegrable_smul_translate_mulL hh hT1 hTm)]
  congr 1
  funext s
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.mul_def,
    weylIntertwiner_mul_translate_neg hT_add hTm hT1 hWm hW1, mul_assoc]
  rfl

/-- **The one-term identity**: `U (e^{i⟨δ, A⟩} g(E) (1 ⊗ ρ)) = 𝓕⁻ M_{W δ · g(E_T + 2π ·) · ρ} 𝓕 U`,
`g = ∫ h e^{i⟨s, ·⟩} dν`. -/
theorem weylIntertwiner_mul_term (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ)
    (hW1 : ∀ a, ‖W a‖ ≤ 1) {δ : V} (hcov : ∀ t, T t ∘L W δ = cexp (⟪δ, t⟫ * I) • (W δ ∘L T t))
    {ν : Measure V} [SFinite ν] {h : V → ℂ} (hh : Integrable h ν) {ρ : H →L[ℂ] H}
    (hTρ : ∀ t, T t ∘L ρ = ρ ∘L T t) (hWρ : ∀ a, W a ∘L ρ = ρ ∘L W a) :
    weylIntertwiner T W * (weyl H δ *
        ContinuousLinearMap.weakIntegral ν (fun s ↦ h s • translate H (-s)) *
          mulL 2 volume (const V ρ)) =
      fourierMultiplierStarAlgHom H (const V (W δ) * twistedSymbol ν h T hh hT1 hTm * const V ρ) *
        weylIntertwiner T W := by
  rw [map_mul, map_mul, fourierMultiplier_const, fourierMultiplier_const,
    ← weakIntegral_translate_mulL_eq_fourierMultiplier hh hT1 hTm]
  calc _ = weylIntertwiner T W * weyl H δ *
        ContinuousLinearMap.weakIntegral ν (fun s ↦ h s • translate H (-s)) *
          mulL 2 volume (const V ρ) := by simp only [mul_assoc]
    _ = mulL 2 volume (const V (W δ)) * (weylIntertwiner T W *
        ContinuousLinearMap.weakIntegral ν (fun s ↦ h s • translate H (-s))) *
          mulL 2 volume (const V ρ) := by
        rw [weylIntertwiner_mul_weyl hT1 hTm hW_add hWm hW1 hcov]
        simp only [mul_assoc]
    _ = mulL 2 volume (const V (W δ)) * ContinuousLinearMap.weakIntegral ν
          (fun s ↦ h s • (translate H (-s) ∘L mulL 2 volume (const V (T s)))) *
          (weylIntertwiner T W * mulL 2 volume (const V ρ)) := by
        rw [weylIntertwiner_mul_weakIntegral hT_add hTm hT1 hWm hW1 hh]
        simp only [mul_assoc]
    _ = _ := by
        rw [weylIntertwiner_mul_mulL_const hTm hT1 hWm hW1 hTρ hWρ]
        simp only [mul_assoc]

variable {J : Type*} [Fintype J] {δ : J → V} {ν : J → Measure V} [∀ j, SFinite (ν j)]
  {h : J → V → ℂ} {ρ : J → H →L[ℂ] H}

/-- **The conjugated presentation** `U X = 𝓕⁻ M_G 𝓕 U`: the amplified Schrödinger operator
`X = ∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E) (1 ⊗ ρⱼ)` on `L²(V; H)` is unitarily equivalent to the Fourier
multiplier of the field `G ξ = ∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ`. -/
theorem weylIntertwiner_mul_sum (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ)
    (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov : ∀ j t, T t ∘L W (δ j) = cexp (⟪δ j, t⟫ * I) • (W (δ j) ∘L T t))
    (hh : ∀ j, Integrable (h j) (ν j)) (hTρ : ∀ j t, T t ∘L ρ j = ρ j ∘L T t)
    (hWρ : ∀ j a, W a ∘L ρ j = ρ j ∘L W a) :
    weylIntertwiner T W * (∑ j, weyl H (δ j) *
        ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate H (-s)) *
          mulL 2 volume (const V (ρ j))) =
      fourierMultiplierStarAlgHom H (∑ j, const V (W (δ j)) *
        twistedSymbol (ν j) (h j) T (hh j) hT1 hTm * const V (ρ j)) * weylIntertwiner T W := by
  rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦
    weylIntertwiner_mul_term hT_add hTm hT1 hW_add hWm hW1 (hcov j) (hh j) (hTρ j) (hWρ j)

omit [FiniteDimensional ℝ V] [SecondCountableTopology H] [∀ j, SFinite (ν j)] in
theorem sum_const_mul_twistedSymbol_apply (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hh : ∀ j, Integrable (h j) (ν j))
    (ξ : V) :
    (∑ j, const V (W (δ j)) * twistedSymbol (ν j) (h j) T (hh j) hT1 hTm * const V (ρ j)) ξ =
      ∑ j, W (δ j) ∘L twistedOp (ν j) (h j) T ξ ∘L ρ j := by
  simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply, coe_mul, Pi.mul_apply,
    const_apply, twistedSymbol_apply, ContinuousLinearMap.mul_def]
  rfl

/-- **Fell absorption, the fibre bound** ([LP1, proof of prop:diag-local-norm]): every fibre
`∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ` of the conjugated presentation has norm at most that of the amplified
Schrödinger operator `∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E) (1 ⊗ ρⱼ)` on `L²(V; H)`. -/
theorem norm_sum_comp_twistedOp_le (hT_add : ∀ a b, T (a + b) = T a ∘L T b) (hT_zero : T 0 = 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov : ∀ j t, T t ∘L W (δ j) = cexp (⟪δ j, t⟫ * I) • (W (δ j) ∘L T t))
    (hh : ∀ j, Integrable (h j) (ν j)) (hTρ : ∀ j t, T t ∘L ρ j = ρ j ∘L T t)
    (hWρ : ∀ j a, W a ∘L ρ j = ρ j ∘L W a) (ξ : V) :
    ‖∑ j, W (δ j) ∘L twistedOp (ν j) (h j) T ξ ∘L ρ j‖ ≤
      ‖∑ j, weyl H (δ j) *
        ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate H (-s)) *
          mulL 2 volume (const V (ρ j))‖ := by
  set Y := ∑ j, weyl H (δ j) *
    ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate H (-s)) *
      mulL 2 volume (const V (ρ j))
  set G := ∑ j, const V (W (δ j)) * twistedSymbol (ν j) (h j) T (hh j) hT1 hTm * const V (ρ j)
  have hG : fourierMultiplierStarAlgHom H G = weylIntertwiner T W * Y * weylIntertwinerInv T W := by
    rw [weylIntertwiner_mul_sum hT_add hTm hT1 hW_add hWm hW1 hcov hh hTρ hWρ, mul_assoc,
      weylIntertwiner_mul_inv hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1, mul_one]
  rw [← sum_const_mul_twistedSymbol_apply hT1 hTm hh ξ]
  calc ‖G ξ‖ ≤ ‖G‖ := G.norm_coe_le_norm ξ
    _ = ‖weylIntertwiner T W * Y * weylIntertwinerInv T W‖ := by
        rw [← norm_fourierMultiplier, hG]
    _ ≤ ‖weylIntertwiner T W‖ * ‖Y‖ * ‖weylIntertwinerInv T W‖ := norm_mul₃_le
    _ ≤ 1 * ‖Y‖ * 1 := by
        gcongr
        · exact norm_weylIntertwiner_le hTm hT1 hWm hW1
        · exact norm_weylIntertwinerInv_le hTm hT1 hWm hW1
    _ = ‖Y‖ := by ring

/-- **Fell absorption, the reverse bound**: the amplified Schrödinger operator has norm at most
the supremum of the norms of the fibres. -/
theorem norm_sum_weyl_le_iSup (hT_add : ∀ a b, T (a + b) = T a ∘L T b) (hT_zero : T 0 = 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov : ∀ j t, T t ∘L W (δ j) = cexp (⟪δ j, t⟫ * I) • (W (δ j) ∘L T t))
    (hh : ∀ j, Integrable (h j) (ν j)) (hTρ : ∀ j t, T t ∘L ρ j = ρ j ∘L T t)
    (hWρ : ∀ j a, W a ∘L ρ j = ρ j ∘L W a) :
    ‖∑ j, weyl H (δ j) *
        ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate H (-s)) *
          mulL 2 volume (const V (ρ j))‖ ≤
      ⨆ ξ, ‖∑ j, W (δ j) ∘L twistedOp (ν j) (h j) T ξ ∘L ρ j‖ := by
  set Y := ∑ j, weyl H (δ j) *
    ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate H (-s)) *
      mulL 2 volume (const V (ρ j))
  set G := ∑ j, const V (W (δ j)) * twistedSymbol (ν j) (h j) T (hh j) hT1 hTm * const V (ρ j)
  have hY : Y = weylIntertwinerInv T W * fourierMultiplierStarAlgHom H G * weylIntertwiner T W := by
    rw [mul_assoc, ← weylIntertwiner_mul_sum hT_add hTm hT1 hW_add hWm hW1 hcov hh hTρ hWρ,
      ← mul_assoc, weylIntertwinerInv_mul hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1, one_mul]
  have hGs : ‖G‖ = ⨆ ξ, ‖∑ j, W (δ j) ∘L twistedOp (ν j) (h j) T ξ ∘L ρ j‖ := by
    rw [BoundedContinuousFunction.norm_eq_iSup_norm]
    exact iSup_congr fun ξ ↦ by rw [sum_const_mul_twistedSymbol_apply hT1 hTm hh ξ]
  rw [← hGs, hY]
  calc ‖weylIntertwinerInv T W * fourierMultiplierStarAlgHom H G * weylIntertwiner T W‖
      ≤ ‖weylIntertwinerInv T W‖ * ‖fourierMultiplierStarAlgHom H G‖ * ‖weylIntertwiner T W‖ :=
        norm_mul₃_le
    _ ≤ 1 * ‖fourierMultiplierStarAlgHom H G‖ * 1 := by
        gcongr
        · exact norm_weylIntertwinerInv_le hTm hT1 hWm hW1
        · exact norm_weylIntertwiner_le hTm hT1 hWm hW1
    _ = ‖G‖ := by rw [norm_fourierMultiplier]; ring

end Unitaries

/-! ### Fock amplification -/

section Amplification

variable [FiniteDimensional ℝ V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [FiniteDimensional ℝ V] [CompleteSpace H] [CompleteSpace F] in
/-- **Parseval in `L²`**: a family `P k : H → F` with `∑ₖ ‖P k v‖² = ‖v‖²` acts on `L²(μ; H)` with
`∑ₖ ‖P k ∘ Φ‖² = ‖Φ‖²`. -/
theorem hasSum_norm_sq_compLpL {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Type*}
    [Countable K] {P : K → H →L[ℂ] F} (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2))
    (Φ : Lp H 2 μ) : HasSum (fun k ↦ ‖(P k).compLpL 2 μ Φ‖ ^ 2) (‖Φ‖ ^ 2) := by
  have hpt (v : H) : ∑' k, ‖P k v‖ₑ ^ 2 = ‖v‖ₑ ^ 2 := by
    have e (w : F) : ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hP v).summable, (hP v).tsum_eq,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have key : ∑' k, ‖(P k).compLpL 2 μ Φ‖ₑ ^ 2 = ‖Φ‖ₑ ^ 2 := by
    simp_rw [Lp.enorm_sq_eq_lintegral_two]
    rw [← lintegral_tsum fun k ↦ (Lp.aestronglyMeasurable _).enorm.pow_const 2]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun k ↦ (P k).coeFn_compLpL (p := 2) (μ := μ) Φ] with x hx
    simp only [hx]
    exact hpt _
  have hfin (k : K) : ‖(P k).compLpL 2 μ Φ‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
  have hsum : ∑' k, ‖(P k).compLpL 2 μ Φ‖ₑ ^ 2 ≠ ⊤ := by
    rw [key]
    exact ENNReal.pow_ne_top enorm_ne_top
  have hs := (ENNReal.summable_toReal hsum).hasSum
  rw [← ENNReal.tsum_toReal_eq hfin, key, ENNReal.toReal_pow, toReal_enorm] at hs
  simpa only [ENNReal.toReal_pow, toReal_enorm] using hs

omit [FiniteDimensional ℝ V] [CompleteSpace H] [CompleteSpace F] in
theorem norm_compLpL_of_isometry {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : F →L[ℂ] H} (hJ : ∀ v, ‖J v‖ = ‖v‖) (Φ : Lp F 2 μ) : ‖J.compLpL 2 μ Φ‖ = ‖Φ‖ := by
  have he : ∀ᵐ x ∂μ, ‖(J.compLpL 2 μ Φ) x‖ = ‖Φ x‖ := by
    filter_upwards [J.coeFn_compLpL (p := 2) (μ := μ) Φ] with x hx
    rw [hx, hJ]
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) he]

omit [CompleteSpace H] [CompleteSpace F] in
theorem compLpL_comp_weyl (A : H →L[ℂ] F) (δ : V) :
    A.compLpL 2 volume ∘L weyl H δ = weyl F δ ∘L A.compLpL 2 volume := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [A.coeFn_compLpL (p := 2) (μ := volume) (weyl H δ f), coeFn_weyl δ f,
    coeFn_weyl δ (A.compLpL 2 volume f), A.coeFn_compLpL (p := 2) (μ := volume) f]
    with x h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁, h₂, h₃, h₄, map_smul]

omit [CompleteSpace H] [CompleteSpace F] in
theorem compLpL_comp_translate (A : H →L[ℂ] F) (v : V) :
    A.compLpL 2 volume ∘L translate H v = translate F v ∘L A.compLpL 2 volume := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [A.coeFn_compLpL (p := 2) (μ := volume) (translate H v f), coeFn_translate v f,
    coeFn_translate v (A.compLpL 2 volume f),
    ae_comp_sub v (A.coeFn_compLpL (p := 2) (μ := volume) f)] with x h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁, h₂, h₃, h₄]

omit [CompleteSpace H] [CompleteSpace F] in
theorem compLpL_comp_mulL_const (A : H →L[ℂ] F) {ρ : H →L[ℂ] H} {Υ : F →L[ℂ] F}
    (hA : A ∘L ρ = Υ ∘L A) :
    A.compLpL 2 volume ∘L mulL 2 volume (const V ρ) =
      mulL 2 volume (const V Υ) ∘L A.compLpL 2 volume := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [A.coeFn_compLpL (p := 2) (μ := volume) (mulL 2 volume (const V ρ) f),
    coeFn_mulL (const V ρ) f, coeFn_mulL (const V Υ) (A.compLpL 2 volume f),
    A.coeFn_compLpL (p := 2) (μ := volume) f] with x h₁ h₂ h₃ h₄
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁, h₂, h₃, h₄, const_apply,
    const_apply, ← ContinuousLinearMap.comp_apply A, hA, ContinuousLinearMap.comp_apply]

variable {J : Type*} [Fintype J] {δ : J → V} {ν : J → Measure V} [∀ j, SFinite (ν j)]
  {h : J → V → ℂ}

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- **The Schrödinger realisation of a Weyl presentation** `∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E) Υⱼ` on
`L²(V; E)`, `gⱼ = ∫ hⱼ e^{i⟨s, ·⟩} dνⱼ` (`momentum_eq_weakIntegral`). -/
def weylPresentation (δ : J → V) (ν : J → Measure V) (h : J → V → ℂ) (Υ : J → E →L[ℂ] E) :
    Lp E 2 (volume : Measure V) →L[ℂ] Lp E 2 (volume : Measure V) :=
  ∑ j, weyl E (δ j) * ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate E (-s)) *
    mulL 2 volume (const V (Υ j))

/-- **The fibre of a Weyl presentation** in a covariant pair `(T, W)`:
`∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ`. -/
def weylFibre (T W : V → H →L[ℂ] H) (δ : J → V) (ν : J → Measure V) (h : J → V → ℂ)
    (ρ : J → H →L[ℂ] H) (ξ : V) : H →L[ℂ] H :=
  ∑ j, W (δ j) ∘L twistedOp (ν j) (h j) T ξ ∘L ρ j

omit [∀ j, SFinite (ν j)] in
/-- **A Fock intertwiner intertwines the Schrödinger realisations**: if `A ρⱼ = Υⱼ A`, then
`(A ∘ ·) X_H = X_F (A ∘ ·)`. -/
theorem compLpL_comp_weylPresentation (A : H →L[ℂ] F) {ρ : J → H →L[ℂ] H}
    {Υ : J → F →L[ℂ] F} (hA : ∀ j, A ∘L ρ j = Υ j ∘L A) (hh : ∀ j, Integrable (h j) (ν j)) :
    A.compLpL 2 volume ∘L weylPresentation H δ ν h ρ =
      weylPresentation F δ ν h Υ ∘L A.compLpL 2 volume := by
  ext1 f
  simp only [weylPresentation, ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum,
    ContinuousLinearMap.mul_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hI : A.compLpL 2 volume ∘L
      ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate H (-s)) =
      ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate F (-s)) ∘L
        A.compLpL 2 volume := by
    rw [ContinuousLinearMap.comp_weakIntegral (weakIntegrable_smul_translate (hh j)),
      ContinuousLinearMap.weakIntegral_comp (weakIntegrable_smul_translate (hh j))]
    congr 1
    funext s
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, compLpL_comp_translate]
  have h1 := DFunLike.congr_fun (compLpL_comp_weyl A (δ j))
    (ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • translate H (-s))
      (mulL 2 volume (const V (ρ j)) f))
  have h2 := DFunLike.congr_fun hI (mulL 2 volume (const V (ρ j)) f)
  have h3 := DFunLike.congr_fun (compLpL_comp_mulL_const A (hA j)) f
  simp only [ContinuousLinearMap.comp_apply] at h1 h2 h3
  rw [h1, h2, h3]

omit [∀ j, SFinite (ν j)] in
/-- **Fock amplification, upper bound**: if `P k : H → F` satisfy Parseval and intertwine
`ρⱼ` with `Υⱼ`, the realisation on `L²(V; H)` is bounded by the one on `L²(V; F)`. -/
theorem norm_weylPresentation_le_of_parseval {K : Type*} [Countable K] {P : K → H →L[ℂ] F}
    (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2)) {ρ : J → H →L[ℂ] H}
    {Υ : J → F →L[ℂ] F} (hPρ : ∀ k j, P k ∘L ρ j = Υ j ∘L P k)
    (hh : ∀ j, Integrable (h j) (ν j)) :
    ‖weylPresentation H δ ν h ρ‖ ≤ ‖weylPresentation F δ ν h Υ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Φ ↦ ?_
  set X := weylPresentation H δ ν h ρ
  set Y := weylPresentation F δ ν h Υ
  have hk (k : K) : ‖(P k).compLpL 2 volume (X Φ)‖ ^ 2 ≤
      ‖Y‖ ^ 2 * ‖(P k).compLpL 2 volume Φ‖ ^ 2 := by
    have he := DFunLike.congr_fun
      (compLpL_comp_weylPresentation (δ := δ) (ν := ν) (P k) (hPρ k) hh) Φ
    simp only [ContinuousLinearMap.comp_apply] at he
    rw [he, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Y.le_opNorm _) 2
  have hsq : ‖X Φ‖ ^ 2 ≤ (‖Y‖ * ‖Φ‖) ^ 2 := by
    rw [mul_pow]
    exact hasSum_le hk (hasSum_norm_sq_compLpL hP (X Φ))
      ((hasSum_norm_sq_compLpL hP Φ).mul_left _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

omit [∀ j, SFinite (ν j)] in
/-- **Fock amplification, lower bound**: an isometry `J : F → H` intertwining `Υⱼ` with `ρⱼ`
bounds the realisation on `L²(V; F)` by the one on `L²(V; H)`. -/
theorem norm_weylPresentation_le_of_isometry {Jm : F →L[ℂ] H} (hJ : ∀ v, ‖Jm v‖ = ‖v‖)
    {ρ : J → H →L[ℂ] H} {Υ : J → F →L[ℂ] F} (hJρ : ∀ j, Jm ∘L Υ j = ρ j ∘L Jm)
    (hh : ∀ j, Integrable (h j) (ν j)) :
    ‖weylPresentation F δ ν h Υ‖ ≤ ‖weylPresentation H δ ν h ρ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun Φ ↦ ?_
  have he := DFunLike.congr_fun (compLpL_comp_weylPresentation (δ := δ) (ν := ν) Jm hJρ hh) Φ
  simp only [ContinuousLinearMap.comp_apply] at he
  rw [← norm_compLpL_of_isometry hJ, he, ← norm_compLpL_of_isometry hJ Φ]
  exact ContinuousLinearMap.le_opNorm _ _

omit [BorelSpace V] [FiniteDimensional ℝ V] [CompleteSpace F] [∀ j, SFinite (ν j)] in
/-- The fibre at `0` is the realisation `∑ⱼ W δⱼ (∫ hⱼ T dνⱼ) ρⱼ`. -/
theorem weylFibre_zero (T W : V → H →L[ℂ] H) (ρ : J → H →L[ℂ] H) :
    weylFibre T W δ ν h ρ 0 =
      ∑ j, W (δ j) ∘L ContinuousLinearMap.weakIntegral (ν j) (fun s ↦ h j s • T s) ∘L ρ j := by
  simp only [weylFibre, twistedOp, inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one,
    mul_one]

omit [BorelSpace V] [FiniteDimensional ℝ V] [CompleteSpace F] [∀ j, SFinite (ν j)] in
/-- **An operator commuting with the matrices enters the fibre**: if `ρⱼ G = G ρⱼ`, then
`(∑ⱼ W δⱼ gⱼ(T + 2πξ) ρⱼ) G = ∑ⱼ W δⱼ (gⱼ(T + 2πξ) G) ρⱼ`. -/
theorem weylFibre_comp (T W : V → H →L[ℂ] H) (ρ : J → H →L[ℂ] H) (ξ : V) {G : H →L[ℂ] H}
    (hG : ∀ j, ρ j ∘L G = G ∘L ρ j) :
    weylFibre T W δ ν h ρ ξ ∘L G = ∑ j, W (δ j) ∘L (twistedOp (ν j) (h j) T ξ ∘L G) ∘L ρ j := by
  rw [weylFibre, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hG j,
    ContinuousLinearMap.comp_assoc]

omit [CompleteSpace F] in
/-- **The Schrödinger realisation is the Weyl-algebra element**: with
`gⱼ ξ = ∫ hⱼ e^{i⟨s, ξ⟩} dνⱼ`, `weylPresentation E δ ν h Υ = ∑ⱼ e^{i⟨δⱼ, A⟩} (gⱼ Υⱼ)(E)`. -/
theorem weylPresentation_eq_sum_weyl_mul_momentum (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {Υ : J → E →L[ℂ] E} (hh : ∀ j, Integrable (h j) (ν j))
    {g : J → V →ᵇ ℂ} (hg : ∀ j ξ, g j ξ = ∫ s, h j s * cexp (⟪s, ξ⟫ * I) ∂(ν j)) :
    weylPresentation E δ ν h Υ = ∑ j, weyl E (δ j) * momentum E (g j • const V (Υ j)) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgΥ : g j • const V (Υ j) = (g j • (1 : V →ᵇ (E →L[ℂ] E))) * const V (Υ j) := by
    ext1 ξ
    change g j ξ • Υ j = (g j ξ • (1 : E →L[ℂ] E)) * Υ j
    rw [smul_mul_assoc, one_mul]
  rw [hgΥ, map_mul, momentum_const, mul_assoc,
    momentum_eq_weakIntegral (hh j) (g := g j • (1 : V →ᵇ (E →L[ℂ] E))) fun ξ ↦ by
      change g j ξ • (1 : E →L[ℂ] E) = _
      rw [hg j ξ], ← mul_assoc]

/-- **Fell absorption with Fock amplification** (the argument of the proof of
[LP1, prop:diag-local-norm]): for a covariant pair `(T, W)` on a separable Hilbert space `H`, Fock
operators `ρⱼ` on `H` that are the amplifications of `Υⱼ` on `F` (a Parseval family `P k : H → F`
and an isometry `J : F → H` intertwining them), the supremum over `ξ` of the fibres equals the
norm of the Weyl-algebra element on `L²(V; F)`:

`⨆ ξ, ‖∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ‖ = ‖∑ⱼ e^{i⟨δⱼ, A⟩} (gⱼ Υⱼ)(E)‖`.

This is the reduction of [LP1, prop:diag-local-norm] to the covariant pair of the real slice
quotient. The instance (`T` the slice translations, `W` the quotient phases, `ρ` the Fock
localisation) is `AbelianGauge.iSup_norm_weylFibre_slice_eq`; presentation independence is
`weylFibre_eq_of_weylPresentation_eq`; the proposition at the realisation on `𝔚(S, Λ)` is
`AbelianGauge.sliceSharpNorm_eq` (from `AbelianGauge.iSup_norm_sliceRealisation_eq`). -/
theorem iSup_norm_weylFibre_eq [SecondCountableTopology H] {T W : V → H →L[ℂ] H}
    (hT_add : ∀ a b, T (a + b) = T a ∘L T b) (hT_zero : T 0 = 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov : ∀ j t, T t ∘L W (δ j) = cexp (⟪δ j, t⟫ * I) • (W (δ j) ∘L T t))
    (hh : ∀ j, Integrable (h j) (ν j)) {ρ : J → H →L[ℂ] H} {Υ : J → F →L[ℂ] F}
    (hTρ : ∀ j t, T t ∘L ρ j = ρ j ∘L T t) (hWρ : ∀ j a, W a ∘L ρ j = ρ j ∘L W a)
    {K : Type*} [Countable K] {P : K → H →L[ℂ] F}
    (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2)) (hPρ : ∀ k j, P k ∘L ρ j = Υ j ∘L P k)
    {Jm : F →L[ℂ] H} (hJ : ∀ v, ‖Jm v‖ = ‖v‖) (hJρ : ∀ j, Jm ∘L Υ j = ρ j ∘L Jm) :
    ⨆ ξ, ‖weylFibre T W δ ν h ρ ξ‖ = ‖weylPresentation F δ ν h Υ‖ := by
  refine le_antisymm (ciSup_le fun ξ ↦ ?_) ?_
  · exact (norm_sum_comp_twistedOp_le hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1 hcov hh hTρ
      hWρ ξ).trans (norm_weylPresentation_le_of_parseval hP hPρ hh)
  · exact (norm_weylPresentation_le_of_isometry hJ hJρ hh).trans
      (norm_sum_weyl_le_iSup hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1 hcov hh hTρ hWρ)

/-- **Every fibre is bounded by the Weyl-algebra norm**, in particular the realisation
(`weylFibre_zero`): `‖∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ‖ ≤ ‖∑ⱼ e^{i⟨δⱼ, A⟩} (gⱼ Υⱼ)(E)‖`. -/
theorem norm_weylFibre_le [SecondCountableTopology H] {T W : V → H →L[ℂ] H}
    (hT_add : ∀ a b, T (a + b) = T a ∘L T b) (hT_zero : T 0 = 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov : ∀ j t, T t ∘L W (δ j) = cexp (⟪δ j, t⟫ * I) • (W (δ j) ∘L T t))
    (hh : ∀ j, Integrable (h j) (ν j)) {ρ : J → H →L[ℂ] H} {Υ : J → F →L[ℂ] F}
    (hTρ : ∀ j t, T t ∘L ρ j = ρ j ∘L T t) (hWρ : ∀ j a, W a ∘L ρ j = ρ j ∘L W a)
    {K : Type*} [Countable K] {P : K → H →L[ℂ] F}
    (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2)) (hPρ : ∀ k j, P k ∘L ρ j = Υ j ∘L P k)
    (ξ : V) : ‖weylFibre T W δ ν h ρ ξ‖ ≤ ‖weylPresentation F δ ν h Υ‖ :=
  (norm_sum_comp_twistedOp_le hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1 hcov hh hTρ hWρ
    ξ).trans (norm_weylPresentation_le_of_parseval hP hPρ hh)

end Amplification


end MeasureTheory.Lp

/-! ### Fourier–Stieltjes presentations of the normal form -/

namespace BoundedContinuousFunction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Gaussian symbols are Fourier–Stieltjes transforms**: a Gaussian symbol
`g ξ = c exp(-⟪Q ξ, ξ⟫ + ⟪Q a, ξ⟫ + i ⟪Q b, ξ⟫)` is `∫ h s e^{i⟪s, ξ⟫} dν(s)` for the Gaussian `ν`
of mean `Q b` and covariance `2 Q` and the bounded `h s = c' e^{-i⟪s, a⟫ / 2}`,
`c' = c exp(⟪Q a, a⟫ / 4 + i ⟪Q b, a⟫ / 2)`. -/
theorem IsGaussianSymbol.exists_eq_integral {g : V →ᵇ ℂ} (hg : IsGaussianSymbol g) :
    ∃ (ν : Measure V) (h : V → ℂ), IsProbabilityMeasure ν ∧ Integrable h ν ∧
      ∀ ξ, g ξ = ∫ s, h s * cexp (⟪s, ξ⟫ * I) ∂ν := by
  obtain ⟨Q, a, b, c, hQ, hg⟩ := hg
  obtain ⟨ν, hν, hνc⟩ :=
    ProbabilityTheory.exists_isProbabilityMeasure_charFun_eq (hQ.smul_of_nonneg zero_le_two)
  set c' : ℂ := c * cexp (⟪Q a, a⟫ / 4 + ⟪Q b, a⟫ / 2 * I) with hc'
  refine ⟨ν.map (· + Q b), fun s ↦ c' * cexp (-(⟪s, a⟫ : ℂ) / 2 * I),
    inferInstance, ?_, fun ξ ↦ ?_⟩
  · refine Integrable.of_bound (by fun_prop) ‖c'‖ (ae_of_all _ fun s ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    simp
  have hint : (fun s ↦ c' * cexp (-(⟪s, a⟫ : ℂ) / 2 * I) * cexp (⟪s, ξ⟫ * I)) =
      fun s ↦ c' * cexp (⟪s, ξ - (1 / 2 : ℝ) • a⟫ * I) := by
    funext s
    rw [mul_assoc, ← Complex.exp_add, inner_sub_right, real_inner_smul_right]
    congr 2
    push_cast
    ring
  rw [hint, integral_const_mul, ← charFun_apply, charFun_map_add_const, hνc, hg, hc', mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have hs (x y : V) : ⟪Q x, y⟫ = ⟪Q y, x⟫ := by rw [hQ.isSymmetric x y, real_inner_comm]
  simp only [gaussianExponent, LinearMap.smul_apply, map_sub, map_smul, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hs ξ a, hs b a,
    hs b ξ]
  push_cast
  ring

end BoundedContinuousFunction

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

theorem weylPresentation_smul {J : Type*} [Fintype J] (δ : J → V) (ν : J → Measure V)
    (h : J → V → ℂ) (Υ : J → F →L[ℂ] F) (c : ℂ) :
    weylPresentation F δ ν h (fun j ↦ c • Υ j) = c • weylPresentation F δ ν h Υ := by
  have hc (j : J) : const V (c • Υ j) = c • const V (Υ j) := by
    ext1
    rfl
  simp only [weylPresentation, Finset.smul_sum, hc, mulL_smul, mul_smul_comm]

theorem weylPresentation_neg {J : Type*} [Fintype J] (δ : J → V) (ν : J → Measure V)
    (h : J → V → ℂ) (Υ : J → F →L[ℂ] F) :
    weylPresentation F δ ν h (fun j ↦ -Υ j) = -weylPresentation F δ ν h Υ := by
  rw [← neg_one_smul ℂ (weylPresentation F δ ν h Υ), ← weylPresentation_smul]
  simp only [neg_one_smul]

theorem weylPresentation_sumElim {J J' : Type*} [Fintype J] [Fintype J'] (δ : J → V)
    (δ' : J' → V) (ν : J → Measure V) (ν' : J' → Measure V) (h : J → V → ℂ) (h' : J' → V → ℂ)
    (Υ : J ⊕ J' → F →L[ℂ] F) :
    weylPresentation F (Sum.elim δ δ') (Sum.elim ν ν') (Sum.elim h h') Υ =
      weylPresentation F δ ν h (Υ ∘ Sum.inl) + weylPresentation F δ' ν' h' (Υ ∘ Sum.inr) := by
  simp only [weylPresentation, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply]

section Fibre

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J J' : Type*} [Fintype J] [Fintype J'] (T W : V → H →L[ℂ] H)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem weylFibre_smul (δ : J → V) (ν : J → Measure V) (h : J → V → ℂ) (ρ : J → H →L[ℂ] H)
    (c : ℂ) (ξ : V) : weylFibre T W δ ν h (fun j ↦ c • ρ j) ξ = c • weylFibre T W δ ν h ρ ξ := by
  simp only [weylFibre, ContinuousLinearMap.comp_smul, Finset.smul_sum]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem weylFibre_neg (δ : J → V) (ν : J → Measure V) (h : J → V → ℂ) (ρ : J → H →L[ℂ] H)
    (ξ : V) : weylFibre T W δ ν h (fun j ↦ -ρ j) ξ = -weylFibre T W δ ν h ρ ξ := by
  simp only [weylFibre, ContinuousLinearMap.comp_neg, Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem weylFibre_sumElim (δ : J → V) (δ' : J' → V) (ν : J → Measure V) (ν' : J' → Measure V)
    (h : J → V → ℂ) (h' : J' → V → ℂ) (ρ : J ⊕ J' → H →L[ℂ] H) (ξ : V) :
    weylFibre T W (Sum.elim δ δ') (Sum.elim ν ν') (Sum.elim h h') ρ ξ =
      weylFibre T W δ ν h (ρ ∘ Sum.inl) ξ + weylFibre T W δ' ν' h' (ρ ∘ Sum.inr) ξ := by
  simp only [weylFibre, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

end Fibre

section Independence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H] {J J' : Type*} [Fintype J] [Fintype J'] {T W : V → H →L[ℂ] H}
  {δ : J → V} {δ' : J' → V} {ν : J → Measure V} {ν' : J' → Measure V} [∀ j, SFinite (ν j)]
  [∀ j, SFinite (ν' j)] {h : J → V → ℂ} {h' : J' → V → ℂ}

/-- **Presentation independence of the fibres** (the uniqueness of the normal form in the proof
of [LP1, prop:diag-local-norm]): for a covariant pair `(T, W)` and Fock operators amplifying
`Υⱼ`, `Υ'ⱼ` through a Parseval family, two presentations of the same element
`∑ⱼ e^{i⟨δⱼ, A⟩} (gⱼ Υⱼ)(E)` on `L²(V; F)` have the same fibres. The difference is a
presentation of `0`, whose fibres vanish by `norm_weylFibre_le`. -/
theorem weylFibre_eq_of_weylPresentation_eq (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hT_zero : T 0 = 1) (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hT1 : ∀ a, ‖T a‖ ≤ 1) (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov : ∀ j t, T t ∘L W (δ j) = cexp (⟪δ j, t⟫ * I) • (W (δ j) ∘L T t))
    (hcov' : ∀ j t, T t ∘L W (δ' j) = cexp (⟪δ' j, t⟫ * I) • (W (δ' j) ∘L T t))
    (hh : ∀ j, Integrable (h j) (ν j)) (hh' : ∀ j, Integrable (h' j) (ν' j))
    {ρ : J → H →L[ℂ] H} {ρ' : J' → H →L[ℂ] H} {Υ : J → F →L[ℂ] F} {Υ' : J' → F →L[ℂ] F}
    (hTρ : ∀ j t, T t ∘L ρ j = ρ j ∘L T t) (hTρ' : ∀ j t, T t ∘L ρ' j = ρ' j ∘L T t)
    (hWρ : ∀ j a, W a ∘L ρ j = ρ j ∘L W a) (hWρ' : ∀ j a, W a ∘L ρ' j = ρ' j ∘L W a)
    {K : Type*} [Countable K] {P : K → H →L[ℂ] F}
    (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2)) (hPρ : ∀ k j, P k ∘L ρ j = Υ j ∘L P k)
    (hPρ' : ∀ k j, P k ∘L ρ' j = Υ' j ∘L P k)
    (hX : weylPresentation F δ ν h Υ = weylPresentation F δ' ν' h' Υ') (ξ : V) :
    weylFibre T W δ ν h ρ ξ = weylFibre T W δ' ν' h' ρ' ξ := by
  have : ∀ j, SFinite (Sum.elim ν ν' j) :=
    Sum.rec (fun j ↦ inferInstanceAs (SFinite (ν j))) fun j ↦ inferInstanceAs (SFinite (ν' j))
  have hle := norm_weylFibre_le (δ := Sum.elim δ δ') (ν := Sum.elim ν ν') (h := Sum.elim h h')
    (ρ := Sum.elim ρ fun j ↦ -ρ' j) (Υ := Sum.elim Υ fun j ↦ -Υ' j) hT_add hT_zero hTm hT1
    hW_add hW_zero hWm hW1 (Sum.forall.2 ⟨hcov, hcov'⟩) (Sum.forall.2 ⟨hh, hh'⟩)
    (Sum.forall.2 ⟨hTρ, fun j t ↦ by
      rw [Sum.elim_inr, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, hTρ']⟩)
    (Sum.forall.2 ⟨hWρ, fun j a ↦ by
      rw [Sum.elim_inr, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, hWρ']⟩)
    hP (fun k ↦ Sum.forall.2 ⟨hPρ k, fun j ↦ by
      rw [Sum.elim_inr, Sum.elim_inr, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.neg_comp, hPρ']⟩) ξ
  rw [weylFibre_sumElim, weylPresentation_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr, weylFibre_neg, weylPresentation_neg, hX,
    add_neg_cancel] at hle
  rw [← sub_eq_zero, sub_eq_add_neg, ← norm_le_zero_iff]
  exact hle.trans_eq _root_.norm_zero

end Independence

section Homomorphism

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [CompleteSpace F] in
/-- **Parseval, polarised**: a family with `∑ₖ ‖P k v‖² = ‖v‖²` has `∑ₖ ⟪P k v, P k w⟫ = ⟪v, w⟫`. -/
theorem hasSum_inner_of_hasSum_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K : Type*} {P : K → E →L[ℂ] F} (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2))
    (v w : E) : HasSum (fun k ↦ ⟪P k v, P k w⟫_ℂ) ⟪v, w⟫_ℂ := by
  have hc (u : E) : HasSum (fun k ↦ ((‖P k u‖ : ℂ) ^ 2)) ((‖u‖ : ℂ) ^ 2) := by
    have := Complex.hasSum_ofReal.2 (hP u)
    push_cast at this
    exact this
  have key : (fun k ↦ ⟪P k v, P k w⟫_ℂ) = fun k ↦
      (((‖P k (v + w)‖ : ℂ) ^ 2 - (‖P k (v - w)‖ : ℂ) ^ 2 +
        ((‖P k (v - (RCLike.I : ℂ) • w)‖ : ℂ) ^ 2 - (‖P k (v + (RCLike.I : ℂ) • w)‖ : ℂ) ^ 2) *
          (RCLike.I : ℂ)) / 4) := by
    funext k
    rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ), map_add, map_sub, map_sub, map_add, map_smul]
    rfl
  rw [key, inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) v w]
  exact (((hc _).sub (hc _)).add (((hc _).sub (hc _)).mul_right _)).div_const 4

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [CompleteSpace F] in
/-- **A Parseval family separates operators on `L²`**: if `(P k ∘ ·) A = (P k ∘ ·) B` for every
`k`, then `A = B`. -/
theorem eq_of_forall_compLpL_comp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Type*} [Countable K]
    {P : K → H →L[ℂ] F} (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2))
    {A B : Lp H 2 μ →L[ℂ] Lp H 2 μ}
    (hAB : ∀ k, (P k).compLpL 2 μ ∘L A = (P k).compLpL 2 μ ∘L B) : A = B := by
  ext1 Φ
  have h := hasSum_norm_sq_compLpL hP (A Φ - B Φ)
  have h0 : (fun k ↦ ‖(P k).compLpL 2 μ (A Φ - B Φ)‖ ^ 2) = 0 := funext fun k ↦ by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, hAB k, ContinuousLinearMap.comp_apply, sub_self,
      _root_.norm_zero]
    norm_num
  rw [h0] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (h.unique hasSum_zero)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H] {T W : V → H →L[ℂ] H}

/-- **The intertwiner is unitary**: `U† = U⁻¹`, `U = U₂ U₁` (`weylIntertwiner`). -/
theorem adjoint_weylIntertwiner (hT_add : ∀ a b, T (a + b) = T a ∘L T b) (hT_zero : T 0 = 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (hT1 : ∀ a, ‖T a‖ ≤ 1)
    (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1) :
    ContinuousLinearMap.adjoint (weylIntertwiner T W) = weylIntertwinerInv T W := by
  set U := weylIntertwiner T W
  set U' := weylIntertwinerInv T W
  have hU'U := weylIntertwinerInv_mul hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1
  have hUU' := weylIntertwiner_mul_inv hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1
  have hiso (v : Lp H 2 (volume : Measure V)) : ‖U v‖ = ‖v‖ := by
    refine le_antisymm ((U.le_opNorm v).trans ?_) ?_
    · exact (mul_le_mul_of_nonneg_right (norm_weylIntertwiner_le hTm hT1 hWm hW1)
        (norm_nonneg v)).trans_eq (one_mul _)
    · calc ‖v‖ = ‖U' (U v)‖ := by
            rw [show U' (U v) = (U' * U) v from rfl, hU'U]
            rfl
        _ ≤ ‖U'‖ * ‖U v‖ := U'.le_opNorm _
        _ ≤ 1 * ‖U v‖ := mul_le_mul_of_nonneg_right
            (norm_weylIntertwinerInv_le hTm hT1 hWm hW1) (norm_nonneg _)
        _ = ‖U v‖ := one_mul _
  have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).1 hiso
  calc ContinuousLinearMap.adjoint U = ContinuousLinearMap.adjoint U * (U * U') := by
        rw [hUU', mul_one]
    _ = U' := by rw [← mul_assoc, show ContinuousLinearMap.adjoint U * U = 1 from h, one_mul]

omit [SecondCountableTopology H] in
/-- **Fourier multipliers determine their fields** (`norm_fourierMultiplier`). -/
theorem fourierMultiplier_injective :
    Function.Injective (fourierMultiplierStarAlgHom H : (V →ᵇ (H →L[ℂ] H)) → _) := by
  intro G G' hG
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_fourierMultiplier, map_sub, hG, sub_self,
    _root_.norm_zero]

section Conjugation

variable {J : Type*} [Fintype J] {δ : J → V} {ν : J → Measure V} [∀ j, SFinite (ν j)]
  {h : J → V → ℂ} {ρ : J → H →L[ℂ] H}

/-- **The intertwiner conjugates the amplified presentation to the Fourier multiplier of its
fibres**: `𝓕⁻ M_G 𝓕 = U X U⁻¹`, `G ξ = ∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ` (`weylIntertwiner_mul_sum`). -/
theorem fourierMultiplier_eq_weylIntertwiner_mul (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hT_zero : T 0 = 1) (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hT1 : ∀ a, ‖T a‖ ≤ 1) (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov : ∀ j t, T t ∘L W (δ j) = cexp (⟪δ j, t⟫ * I) • (W (δ j) ∘L T t))
    (hh : ∀ j, Integrable (h j) (ν j)) (hTρ : ∀ j t, T t ∘L ρ j = ρ j ∘L T t)
    (hWρ : ∀ j a, W a ∘L ρ j = ρ j ∘L W a) :
    fourierMultiplierStarAlgHom H (∑ j, const V (W (δ j)) *
        twistedSymbol (ν j) (h j) T (hh j) hT1 hTm * const V (ρ j)) =
      weylIntertwiner T W * weylPresentation H δ ν h ρ * weylIntertwinerInv T W := by
  rw [weylPresentation, weylIntertwiner_mul_sum hT_add hTm hT1 hW_add hWm hW1 hcov hh hTρ hWρ,
    mul_assoc, weylIntertwiner_mul_inv hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1, mul_one]

end Conjugation

section Multiplicative

variable {J₁ J₂ J₃ : Type*} [Fintype J₁] [Fintype J₂] [Fintype J₃] {δ₁ : J₁ → V} {δ₂ : J₂ → V}
  {δ₃ : J₃ → V} {ν₁ : J₁ → Measure V} {ν₂ : J₂ → Measure V} {ν₃ : J₃ → Measure V}
  [∀ j, SFinite (ν₁ j)] [∀ j, SFinite (ν₂ j)] [∀ j, SFinite (ν₃ j)] {h₁ : J₁ → V → ℂ}
  {h₂ : J₂ → V → ℂ} {h₃ : J₃ → V → ℂ} {ρ₁ : J₁ → H →L[ℂ] H} {ρ₂ : J₂ → H →L[ℂ] H}
  {ρ₃ : J₃ → H →L[ℂ] H} {Υ₁ : J₁ → F →L[ℂ] F} {Υ₂ : J₂ → F →L[ℂ] F} {Υ₃ : J₃ → F →L[ℂ] F}
  {K : Type*} [Countable K] {P : K → H →L[ℂ] F}

omit [SecondCountableTopology H] [∀ j, SFinite (ν₁ j)] [∀ j, SFinite (ν₂ j)]
  [∀ j, SFinite (ν₃ j)] in
/-- **Fock amplification is multiplicative**: if `x₁ x₂ = x₃` on `L²(V; F)` for presentations
amplified through a Parseval family, the amplified presentations on `L²(V; H)` multiply. -/
theorem weylPresentation_mul_of_parseval (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2))
    (hPρ₁ : ∀ k j, P k ∘L ρ₁ j = Υ₁ j ∘L P k) (hPρ₂ : ∀ k j, P k ∘L ρ₂ j = Υ₂ j ∘L P k)
    (hPρ₃ : ∀ k j, P k ∘L ρ₃ j = Υ₃ j ∘L P k) (hh₁ : ∀ j, Integrable (h₁ j) (ν₁ j))
    (hh₂ : ∀ j, Integrable (h₂ j) (ν₂ j)) (hh₃ : ∀ j, Integrable (h₃ j) (ν₃ j))
    (hX : weylPresentation F δ₁ ν₁ h₁ Υ₁ * weylPresentation F δ₂ ν₂ h₂ Υ₂ =
      weylPresentation F δ₃ ν₃ h₃ Υ₃) :
    weylPresentation H δ₁ ν₁ h₁ ρ₁ * weylPresentation H δ₂ ν₂ h₂ ρ₂ =
      weylPresentation H δ₃ ν₃ h₃ ρ₃ :=
  eq_of_forall_compLpL_comp_eq hP fun k ↦ by
    rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
      compLpL_comp_weylPresentation (P k) (hPρ₁ k) hh₁, ContinuousLinearMap.comp_assoc,
      compLpL_comp_weylPresentation (P k) (hPρ₂ k) hh₂, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def, hX, compLpL_comp_weylPresentation (P k) (hPρ₃ k) hh₃]

omit [SecondCountableTopology H] [∀ j, SFinite (ν₁ j)] [∀ j, SFinite (ν₂ j)] in
/-- **Fock amplification preserves adjoints**: if `x₁⋆ = x₂` on `L²(V; F)` for presentations
amplified through a Parseval family, the amplified presentations on `L²(V; H)` are adjoint
(Parseval polarised, `hasSum_inner_of_hasSum_norm_sq`). -/
theorem weylPresentation_star_of_parseval (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2))
    (hPρ₁ : ∀ k j, P k ∘L ρ₁ j = Υ₁ j ∘L P k) (hPρ₂ : ∀ k j, P k ∘L ρ₂ j = Υ₂ j ∘L P k)
    (hh₁ : ∀ j, Integrable (h₁ j) (ν₁ j)) (hh₂ : ∀ j, Integrable (h₂ j) (ν₂ j))
    (hX : star (weylPresentation F δ₁ ν₁ h₁ Υ₁) = weylPresentation F δ₂ ν₂ h₂ Υ₂) :
    star (weylPresentation H δ₁ ν₁ h₁ ρ₁) = weylPresentation H δ₂ ν₂ h₂ ρ₂ := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro Φ Ψ
  have hQ := hasSum_norm_sq_compLpL (μ := (volume : Measure V)) hP
  have h1 := hasSum_inner_of_hasSum_norm_sq hQ (weylPresentation H δ₂ ν₂ h₂ ρ₂ Φ) Ψ
  have h2 := hasSum_inner_of_hasSum_norm_sq hQ Φ (weylPresentation H δ₁ ν₁ h₁ ρ₁ Ψ)
  have heq : (fun k ↦ ⟪(P k).compLpL 2 volume (weylPresentation H δ₂ ν₂ h₂ ρ₂ Φ),
      (P k).compLpL 2 volume Ψ⟫_ℂ) = fun k ↦ ⟪(P k).compLpL 2 volume Φ,
      (P k).compLpL 2 volume (weylPresentation H δ₁ ν₁ h₁ ρ₁ Ψ)⟫_ℂ := by
    funext k
    have e₁ := DFunLike.congr_fun
      (compLpL_comp_weylPresentation (δ := δ₁) (P k) (hPρ₁ k) hh₁) Ψ
    have e₂ := DFunLike.congr_fun
      (compLpL_comp_weylPresentation (δ := δ₂) (P k) (hPρ₂ k) hh₂) Φ
    simp only [ContinuousLinearMap.comp_apply] at e₁ e₂
    rw [e₁, e₂, ← hX, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  rw [heq] at h1
  exact h1.unique h2

/-- **The fibres are multiplicative** ([LP1, §7.1]: the realisation is a representation): if
`x₁ x₂ = x₃` on `L²(V; F)` for presentations amplified through a Parseval family, then
`G₁(ξ) G₂(ξ) = G₃(ξ)` for the fibres `Gᵢ(ξ) = ∑ⱼ W δⱼ gⱼ(E_T + 2π ξ) ρⱼ` of a covariant pair. -/
theorem weylFibre_mul_of_weylPresentation_mul (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hT_zero : T 0 = 1) (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hT1 : ∀ a, ‖T a‖ ≤ 1) (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov₁ : ∀ j t, T t ∘L W (δ₁ j) = cexp (⟪δ₁ j, t⟫ * I) • (W (δ₁ j) ∘L T t))
    (hcov₂ : ∀ j t, T t ∘L W (δ₂ j) = cexp (⟪δ₂ j, t⟫ * I) • (W (δ₂ j) ∘L T t))
    (hcov₃ : ∀ j t, T t ∘L W (δ₃ j) = cexp (⟪δ₃ j, t⟫ * I) • (W (δ₃ j) ∘L T t))
    (hh₁ : ∀ j, Integrable (h₁ j) (ν₁ j)) (hh₂ : ∀ j, Integrable (h₂ j) (ν₂ j))
    (hh₃ : ∀ j, Integrable (h₃ j) (ν₃ j)) (hTρ₁ : ∀ j t, T t ∘L ρ₁ j = ρ₁ j ∘L T t)
    (hTρ₂ : ∀ j t, T t ∘L ρ₂ j = ρ₂ j ∘L T t) (hTρ₃ : ∀ j t, T t ∘L ρ₃ j = ρ₃ j ∘L T t)
    (hWρ₁ : ∀ j a, W a ∘L ρ₁ j = ρ₁ j ∘L W a) (hWρ₂ : ∀ j a, W a ∘L ρ₂ j = ρ₂ j ∘L W a)
    (hWρ₃ : ∀ j a, W a ∘L ρ₃ j = ρ₃ j ∘L W a)
    (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2))
    (hPρ₁ : ∀ k j, P k ∘L ρ₁ j = Υ₁ j ∘L P k) (hPρ₂ : ∀ k j, P k ∘L ρ₂ j = Υ₂ j ∘L P k)
    (hPρ₃ : ∀ k j, P k ∘L ρ₃ j = Υ₃ j ∘L P k)
    (hX : weylPresentation F δ₁ ν₁ h₁ Υ₁ * weylPresentation F δ₂ ν₂ h₂ Υ₂ =
      weylPresentation F δ₃ ν₃ h₃ Υ₃) (ξ : V) :
    weylFibre T W δ₁ ν₁ h₁ ρ₁ ξ * weylFibre T W δ₂ ν₂ h₂ ρ₂ ξ = weylFibre T W δ₃ ν₃ h₃ ρ₃ ξ := by
  have hU'U := weylIntertwinerInv_mul hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1
  have hG : (∑ j, const V (W (δ₁ j)) * twistedSymbol (ν₁ j) (h₁ j) T (hh₁ j) hT1 hTm *
      const V (ρ₁ j)) * (∑ j, const V (W (δ₂ j)) * twistedSymbol (ν₂ j) (h₂ j) T (hh₂ j) hT1 hTm *
      const V (ρ₂ j)) = ∑ j, const V (W (δ₃ j)) * twistedSymbol (ν₃ j) (h₃ j) T (hh₃ j) hT1 hTm *
      const V (ρ₃ j) := by
    refine fourierMultiplier_injective ?_
    rw [map_mul, fourierMultiplier_eq_weylIntertwiner_mul hT_add hT_zero hTm hT1 hW_add hW_zero
        hWm hW1 hcov₁ hh₁ hTρ₁ hWρ₁, fourierMultiplier_eq_weylIntertwiner_mul hT_add hT_zero hTm
        hT1 hW_add hW_zero hWm hW1 hcov₂ hh₂ hTρ₂ hWρ₂,
      fourierMultiplier_eq_weylIntertwiner_mul hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1 hcov₃
        hh₃ hTρ₃ hWρ₃, ← weylPresentation_mul_of_parseval hP hPρ₁ hPρ₂ hPρ₃ hh₁ hh₂ hh₃ hX]
    simp only [mul_assoc]
    rw [← mul_assoc (weylIntertwinerInv T W) (weylIntertwiner T W), hU'U, one_mul]
  have := congrArg (· ξ) hG
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply] at this
  rwa [sum_const_mul_twistedSymbol_apply hT1 hTm hh₁, sum_const_mul_twistedSymbol_apply hT1 hTm hh₂,
    sum_const_mul_twistedSymbol_apply hT1 hTm hh₃] at this

/-- **The fibres preserve adjoints** ([LP1, §7.1]: the realisation is a `*`-representation): if
`x₁⋆ = x₂` on `L²(V; F)` for presentations amplified through a Parseval family, then
`G₁(ξ)⋆ = G₂(ξ)` (the intertwiner is unitary, `adjoint_weylIntertwiner`). -/
theorem weylFibre_star_of_weylPresentation_star (hT_add : ∀ a b, T (a + b) = T a ∘L T b)
    (hT_zero : T 0 = 1) (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ)
    (hT1 : ∀ a, ‖T a‖ ≤ 1) (hW_add : ∀ a b, W (a + b) = W a ∘L W b) (hW_zero : W 0 = 1)
    (hWm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, W s w⟫_ℂ) (hW1 : ∀ a, ‖W a‖ ≤ 1)
    (hcov₁ : ∀ j t, T t ∘L W (δ₁ j) = cexp (⟪δ₁ j, t⟫ * I) • (W (δ₁ j) ∘L T t))
    (hcov₂ : ∀ j t, T t ∘L W (δ₂ j) = cexp (⟪δ₂ j, t⟫ * I) • (W (δ₂ j) ∘L T t))
    (hh₁ : ∀ j, Integrable (h₁ j) (ν₁ j)) (hh₂ : ∀ j, Integrable (h₂ j) (ν₂ j))
    (hTρ₁ : ∀ j t, T t ∘L ρ₁ j = ρ₁ j ∘L T t) (hTρ₂ : ∀ j t, T t ∘L ρ₂ j = ρ₂ j ∘L T t)
    (hWρ₁ : ∀ j a, W a ∘L ρ₁ j = ρ₁ j ∘L W a) (hWρ₂ : ∀ j a, W a ∘L ρ₂ j = ρ₂ j ∘L W a)
    (hP : ∀ v, HasSum (fun k ↦ ‖P k v‖ ^ 2) (‖v‖ ^ 2))
    (hPρ₁ : ∀ k j, P k ∘L ρ₁ j = Υ₁ j ∘L P k) (hPρ₂ : ∀ k j, P k ∘L ρ₂ j = Υ₂ j ∘L P k)
    (hX : star (weylPresentation F δ₁ ν₁ h₁ Υ₁) = weylPresentation F δ₂ ν₂ h₂ Υ₂) (ξ : V) :
    star (weylFibre T W δ₁ ν₁ h₁ ρ₁ ξ) = weylFibre T W δ₂ ν₂ h₂ ρ₂ ξ := by
  have hstar : star (weylIntertwiner T W) = weylIntertwinerInv T W := by
    rw [ContinuousLinearMap.star_eq_adjoint,
      adjoint_weylIntertwiner hT_add hT_zero hTm hT1 hW_add hW_zero hWm hW1]
  have hstar' : star (weylIntertwinerInv T W) = weylIntertwiner T W := by
    rw [← hstar, star_star]
  have hG : star (∑ j, const V (W (δ₁ j)) * twistedSymbol (ν₁ j) (h₁ j) T (hh₁ j) hT1 hTm *
      const V (ρ₁ j)) = ∑ j, const V (W (δ₂ j)) * twistedSymbol (ν₂ j) (h₂ j) T (hh₂ j) hT1 hTm *
      const V (ρ₂ j) := by
    refine fourierMultiplier_injective ?_
    rw [map_star, fourierMultiplier_eq_weylIntertwiner_mul hT_add hT_zero hTm hT1 hW_add hW_zero
        hWm hW1 hcov₁ hh₁ hTρ₁ hWρ₁, fourierMultiplier_eq_weylIntertwiner_mul hT_add hT_zero hTm
        hT1 hW_add hW_zero hWm hW1 hcov₂ hh₂ hTρ₂ hWρ₂,
      ← weylPresentation_star_of_parseval hP hPρ₁ hPρ₂ hh₁ hh₂ hX, star_mul, star_mul, hstar,
      hstar', mul_assoc]
  have := congrArg (· ξ) hG
  simp only [BoundedContinuousFunction.star_apply] at this
  rwa [sum_const_mul_twistedSymbol_apply hT1 hTm hh₁,
    sum_const_mul_twistedSymbol_apply hT1 hTm hh₂] at this

end Multiplicative

end Homomorphism

section Unit

/-- **The scalar presentation**: `e^{i⟨0, A⟩} c(E) 1 = c` on `L²(V; F)`. -/
theorem weylPresentation_const (c : ℂ) :
    weylPresentation F (fun _ : Fin 1 ↦ (0 : V)) (fun _ ↦ Measure.dirac 0) (fun _ _ ↦ c)
      (fun _ ↦ 1) = algebraMap ℂ (Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
        c := by
  have ht : translate F (0 : V) = 1 := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [coeFn_translate (0 : V) f] with x hx
    rw [hx, sub_zero]
    rfl
  rw [weylPresentation, Fin.sum_univ_one, weyl_zero, one_mul,
    ContinuousLinearMap.weakIntegral_dirac, neg_zero, ht,
    show const V (1 : F →L[ℂ] F) = 1 from rfl, mulL_one, Algebra.algebraMap_eq_smul_one]
  rfl

/-- **The heat operator is the momentum of a Gaussian symbol**: `e^{-t|E|²} = (g 1)(E)` for
`g = gaussian (t • id) 0 0`, `g(E) = e^{-t|E|²}` (`t ≥ 0`). -/
theorem momentum_gaussian_smul_const_one {t : ℝ} (ht : 0 ≤ t) :
    momentum F (gaussian (t • LinearMap.id : V →ₗ[ℝ] V) (LinearMap.isPositive_id.smul_of_nonneg ht)
      0 0 • const V (1 : F →L[ℂ] F)) = fourierMultiplierStarAlgHom F (heatSymbol F t ht) := by
  rw [momentum_apply]
  congr 1
  ext1 ξ
  rw [compContinuous_apply, heatSymbol_apply]
  change gaussian (t • LinearMap.id) _ 0 0 (twoPiSMul ξ) • (1 : F →L[ℂ] F) = _
  rw [gaussian_apply]
  congr 1
  simp only [gaussianExponent, map_zero, inner_zero_left, ofReal_zero, zero_mul, add_zero,
    LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    twoPiSMul, ContinuousMap.coe_mk]
  push_cast
  ring_nf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The fibres of the scalar presentation**: `W 0 c(E_T + 2π ξ) ρ₀ = c ρ₀`. -/
theorem weylFibre_const {T W : V → H →L[ℂ] H} (hT_zero : T 0 = 1) (hW_zero : W 0 = 1) (c : ℂ)
    (ρ₀ : H →L[ℂ] H) (ξ : V) :
    weylFibre T W (fun _ : Fin 1 ↦ (0 : V)) (fun _ ↦ Measure.dirac 0) (fun _ _ ↦ c)
      (fun _ ↦ ρ₀) ξ = algebraMap ℂ (H →L[ℂ] H) c * ρ₀ := by
  rw [weylFibre, Fin.sum_univ_one, twistedOp, ContinuousLinearMap.weakIntegral_dirac, hT_zero,
    hW_zero, inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  have hc : algebraMap ℂ (H →L[ℂ] H) c = c • 1 := Algebra.algebraMap_eq_smul_one c
  change (1 : H →L[ℂ] H) * ((c • 1) * ρ₀) = _
  rw [one_mul, hc]

end Unit

theorem weylPresentation_append {n m : ℕ} (δ : Fin n → V) (δ' : Fin m → V)
    (ν : Fin n → Measure V) (ν' : Fin m → Measure V) (h : Fin n → V → ℂ) (h' : Fin m → V → ℂ)
    (Υ : Fin n → F →L[ℂ] F) (Υ' : Fin m → F →L[ℂ] F) :
    weylPresentation F (Fin.append δ δ') (Fin.append ν ν') (Fin.append h h') (Fin.append Υ Υ') =
      weylPresentation F δ ν h Υ + weylPresentation F δ' ν' h' Υ' := by
  simp only [weylPresentation, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **Every element of the normal-form algebra is a Weyl presentation**: an element of
`(weylPair V F).subalgebra C hC` (`𝔚(S, Λ)` of [LP1, eq:diag-operator-normal-form]) is
`∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E) Υⱼ` with Fourier–Stieltjes symbols `gⱼ = ∫ hⱼ e^{i⟨s, ·⟩} dνⱼ` of
probability measures `νⱼ` (`IsGaussianSymbol.exists_eq_integral`) and `Υⱼ ∈ C δⱼ`. -/
theorem exists_eq_weylPresentation {C : V → Submodule ℂ (F →L[ℂ] F)} [SetLike.GradedMonoid C]
    {hC : ∀ δ, ∀ Υ ∈ C δ, star Υ ∈ C (-δ)} {X : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 volume}
    (hX : X ∈ (weylPair V F).subalgebra C hC) :
    ∃ (n : ℕ) (δ : Fin n → V) (ν : Fin n → Measure V) (h : Fin n → V → ℂ)
      (Υ : Fin n → F →L[ℂ] F), (∀ j, IsProbabilityMeasure (ν j)) ∧
      (∀ j, Integrable (h j) (ν j)) ∧ (∀ j, Υ j ∈ C (δ j)) ∧
      X = weylPresentation F δ ν h Υ := by
  rw [WeylPair.mem_subalgebra_iff] at hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨δ, g, Υ, hg, hΥ, rfl⟩ := hX
    obtain ⟨ν, h, hν, hh, hgh⟩ := hg.exists_eq_integral
    refine ⟨1, fun _ ↦ δ, fun _ ↦ ν, fun _ ↦ h, fun _ ↦ Υ, fun _ ↦ hν, fun _ ↦ hh,
      fun _ ↦ hΥ, ?_⟩
    rw [weylPresentation_eq_sum_weyl_mul_momentum F (fun _ ↦ hh) (g := fun _ ↦ g)
      fun _ ↦ hgh, Fin.sum_univ_one]
    rfl
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0, by simp [weylPresentation]⟩
  | add X Y _ _ hX hY =>
    obtain ⟨n, δ, ν, h, Υ, hν, hh, hΥ, rfl⟩ := hX
    obtain ⟨m, δ', ν', h', Υ', hν', hh', hΥ', rfl⟩ := hY
    refine ⟨n + m, Fin.append δ δ', Fin.append ν ν', Fin.append h h', Fin.append Υ Υ',
      Fin.addCases (by simpa using hν) (by simpa using hν'),
      Fin.addCases (by simpa using hh) (by simpa using hh'),
      Fin.addCases (by simpa using hΥ) (by simpa using hΥ'),
      (weylPresentation_append ..).symm⟩
  | smul c X _ hX =>
    obtain ⟨n, δ, ν, h, Υ, hν, hh, hΥ, rfl⟩ := hX
    exact ⟨n, δ, ν, h, fun j ↦ c • Υ j, hν, hh, fun j ↦ (C (δ j)).smul_mem c (hΥ j),
      (weylPresentation_smul ..).symm⟩

/-! ### Translation of the symbols -/

section Translation

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- **A phase translates the frequency of a twisted operator**:
`∫ h s e^{-i⟨s, β⟩} 𝐞⟪s, ξ⟫ T s dν = ∫ h s 𝐞⟪s, ξ - β / 2π⟫ T s dν`. -/
theorem twistedOp_mul_exp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ν : Measure V} {h : V → ℂ} {T : V → H →L[ℂ] H} (β ξ : V) :
    twistedOp ν (fun s ↦ h s * cexp ((-⟪s, β⟫ : ℝ) * I)) T ξ =
      twistedOp ν h T (ξ - (2 * Real.pi)⁻¹ • β) := by
  rw [twistedOp, twistedOp]
  congr 1
  funext s
  have hc : cexp ((-⟪s, β⟫ : ℝ) * I) * ((Real.fourierChar ⟪s, ξ⟫ : Circle) : ℂ) =
      ((Real.fourierChar ⟪s, ξ - (2 * Real.pi)⁻¹ • β⟫ : Circle) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add, inner_sub_right,
      real_inner_smul_right]
    congr 1
    push_cast
    field_simp
    ring
  rw [mul_assoc, hc]

/-- The Weyl unitaries commute. -/
theorem weyl_mul_weyl_comm (β δ : V) : weyl F β * weyl F δ = weyl F δ * weyl F β := by
  rw [← weyl_add, ← weyl_add, add_comm]

omit [CompleteSpace F] in
/-- `e^{i⟨β, A⟩}` commutes with the constant Fock operators. -/
theorem weyl_mul_mulL_const (β : V) (Υ : F →L[ℂ] F) :
    weyl F β * mulL 2 volume (const V Υ) = mulL 2 volume (const V Υ) * weyl F β := by
  rw [weyl, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← mulL_mul, ← mulL_mul]
  congr 1
  ext1 ξ
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, charField_apply, const_apply,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Constant Fock operators multiply every coefficient of a Weyl normal form. -/
theorem fourierMultiplier_const_mul_sum_weyl_mul_mul_const {J : Type*} (s : Finset J)
    (A B : F →L[ℂ] F) (δ : J → V) (u : J → V →ᵇ (F →L[ℂ] F)) :
    fourierMultiplierStarAlgHom F (const V A) *
      (∑ j ∈ s, weyl F (δ j) * fourierMultiplierStarAlgHom F (u j)) *
      fourierMultiplierStarAlgHom F (const V B) =
        ∑ j ∈ s, weyl F (δ j) * fourierMultiplierStarAlgHom F (const V A * u j * const V B) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : fourierMultiplierStarAlgHom F (const V A) * weyl F (δ j) =
      weyl F (δ j) * fourierMultiplierStarAlgHom F (const V A) := by
    simpa only [fourierMultiplier_const] using (weyl_mul_mulL_const (δ j) A).symm
  rw [map_mul, map_mul, ← mul_assoc _ (weyl F (δ j)), hcomm]
  simp only [mul_assoc]


omit [CompleteSpace F] in
/-- **The Weyl relation for a translation**:
`e^{i⟨β, A⟩} e^{i⟨s, E⟩} e^{-i⟨β, A⟩} = e^{-i⟨s, β⟩} e^{i⟨s, E⟩}`. -/
theorem weyl_mul_translate_neg_mul_weyl_neg (β s : V) :
    weyl F β * translate F (-s) * weyl F (-β) = cexp ((-⟪s, β⟫ : ℝ) * I) • translate F (-s) := by
  ext1 f
  change weyl F β (translate F (-s) (weyl F (-β) f)) =
    cexp ((-⟪s, β⟫ : ℝ) * I) • translate F (-s) f
  refine Lp.ext ?_
  have hq := (measurePreserving_add_right (volume : Measure V) s).quasiMeasurePreserving
  filter_upwards [coeFn_weyl β (translate F (-s) (weyl F (-β) f)),
    coeFn_translate (F := F) (-s) (weyl F (-β) f), hq.ae_eq_comp (coeFn_weyl (-β) f),
    Lp.coeFn_smul (cexp ((-⟪s, β⟫ : ℝ) * I)) (translate F (-s) f),
    coeFn_translate (F := F) (-s) f] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₄, Pi.smul_apply, h₅, sub_neg_eq_add]
  simp only [Function.comp_apply] at h₃
  rw [h₃, smul_smul, ← Complex.exp_add, inner_neg_left, inner_add_right, real_inner_comm β s]
  congr 2
  push_cast
  ring

/-- **Translation of a presentation** ([LP1, eq:diag-alpha]): conjugation by `e^{i⟨β, A⟩}`
translates the symbols, `e^{i⟨β, A⟩} X e^{-i⟨β, A⟩} = ∑ⱼ e^{i⟨δⱼ, A⟩} gⱼ(E - β) Υⱼ`, the
presentation with the densities `hⱼ s e^{-i⟨s, β⟩}`. -/
theorem weyl_mul_weylPresentation_mul_weyl_neg {J : Type*} [Fintype J] {δ : J → V}
    {ν : J → Measure V} {h : J → V → ℂ} (hh : ∀ j, Integrable (h j) (ν j))
    (Υ : J → F →L[ℂ] F) (β : V) :
    weyl F β * weylPresentation F δ ν h Υ * weyl F (-β) =
      weylPresentation F δ ν (fun j s ↦ h j s * cexp ((-⟪s, β⟫ : ℝ) * I)) Υ := by
  simp only [weylPresentation, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hW := weakIntegrable_smul_translate (H := F) (hh j)
  have hWI : weyl F β * ContinuousLinearMap.weakIntegral (ν j)
        (fun s ↦ h j s • translate F (-s)) * weyl F (-β) =
      ContinuousLinearMap.weakIntegral (ν j)
        (fun s ↦ (h j s * cexp ((-⟪s, β⟫ : ℝ) * I)) • translate F (-s)) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_weakIntegral hW, ContinuousLinearMap.weakIntegral_comp
        (hW.comp_left _)]
    congr 1
    funext s
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, mul_smul,
      ← weyl_mul_translate_neg_mul_weyl_neg]
    rfl
  rw [← hWI]
  simp only [mul_assoc]
  conv_lhs => rw [← weyl_mul_mulL_const, ← mul_assoc, weyl_mul_weyl_comm, mul_assoc]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The fibres of the translated presentation are the translated fibres. -/
theorem weylFibre_mul_exp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : Type*} [Fintype J] {δ : J → V} {ν : J → Measure V} {h : J → V → ℂ}
    (T W : V → H →L[ℂ] H) (ρ : J → H →L[ℂ] H) (β ξ : V) :
    weylFibre T W δ ν (fun j s ↦ h j s * cexp ((-⟪s, β⟫ : ℝ) * I)) ρ ξ =
      weylFibre T W δ ν h ρ (ξ - (2 * Real.pi)⁻¹ • β) := by
  simp only [weylFibre, twistedOp_mul_exp]

end Translation

section ImageMeasure

variable {V' H : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [MeasurableSpace V']
  [BorelSpace V'] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {f : V → V'}
  {π : V' → V}

omit [FiniteDimensional ℝ V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- **The twisted operator of an image measure**: for an embedding `f` with left inverse `π`
adjoint to it (`⟪f t, ξ⟫ = ⟪t, π ξ⟫`),
`∫ (h ∘ π) 𝐞⟪·, ξ⟫ T d(f₊ν) = ∫ h 𝐞⟪·, π ξ⟫ (T ∘ f) dν`. -/
theorem twistedOp_map {ν : Measure V} {h : V → ℂ} {T : V' → H →L[ℂ] H}
    (hf : MeasurableEmbedding f) (hπf : ∀ t, π (f t) = t) (hinner : ∀ t ξ, ⟪f t, ξ⟫ = ⟪t, π ξ⟫)
    (hh : Integrable h ν) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (ξ : V') :
    twistedOp (ν.map f) (h ∘ π) T ξ = twistedOp ν h (T ∘ f) (π ξ) := by
  have hh' : Integrable (h ∘ π) (ν.map f) := by
    rw [hf.integrable_map_iff]
    simpa only [Function.comp_def, hπf] using hh
  rw [twistedOp, twistedOp, ContinuousLinearMap.weakIntegral_map hf.measurable.aemeasurable
    (weakIntegrable_smul_twist hh' hT1 hTm (by fun_prop) fun s ↦ norm_fourierChar_coe_le _)]
  simp only [Function.comp_apply, hπf, hinner]

omit [FiniteDimensional ℝ V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- **The fibres of an image presentation**: pushing a presentation forward along an embedding `f`
with adjoint left inverse `π` reads the fibres of the pulled-back pair `(T ∘ f, W ∘ f)` at `π ξ`. -/
theorem weylFibre_map {J : Type*} [Fintype J] {T W : V' → H →L[ℂ] H} {δ : J → V}
    {ν : J → Measure V} {h : J → V → ℂ} (ρ : J → H →L[ℂ] H) (hf : MeasurableEmbedding f)
    (hπf : ∀ t, π (f t) = t) (hinner : ∀ t ξ, ⟪f t, ξ⟫ = ⟪t, π ξ⟫)
    (hh : ∀ j, Integrable (h j) (ν j)) (hT1 : ∀ s, ‖T s‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun s ↦ ⟪v, T s w⟫_ℂ) (ξ : V') :
    weylFibre T W (fun j ↦ f (δ j)) (fun j ↦ (ν j).map f) (fun j ↦ h j ∘ π) ρ ξ =
      weylFibre (T ∘ f) (W ∘ f) δ ν h ρ (π ξ) := by
  simp only [weylFibre, twistedOp_map hf hπf hinner (hh _) hT1 hTm]
  rfl

end ImageMeasure

end MeasureTheory.Lp

/-! ### The heat regularisation of normal-form terms -/

namespace MeasureTheory.Lp

open Matrix EuclideanSpace
open scoped Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **A Gaussian Fourier multiplier is a translation integral** with the Gaussian kernel as
density: if `g ξ = c exp(-(2πξ)ᵀ B (2πξ) + Lᵀ (2πξ)) • 1` for a positive definite `B`, then
`𝓕⁻ M_g 𝓕 = ∫ c k(-t) τ_{-t} dt`, `k = gaussianKernel B L`, `τ_{-t} f = f (· + t)`. -/
theorem fourierMultiplier_eq_weakIntegral_gaussianKernel {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (L : ι → ℂ) (c : ℂ) {g : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)}
    (hg : ∀ ξ, g ξ = (c * scaledGaussian B L ξ) • (1 : F →L[ℂ] F)) :
    fourierMultiplierStarAlgHom F g = ContinuousLinearMap.weakIntegral volume
      fun t ↦ (c * gaussianKernel B L (-t).ofLp) • translate F (-t) := by
  set g' : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F) :=
    g.compContinuous ⟨fun E ↦ (2 * π)⁻¹ • E, by fun_prop⟩
  have hgg : g'.compContinuous twoPiSMul = g := by
    ext1 ξ
    simp only [g', compContinuous_apply, twoPiSMul, ContinuousMap.coe_mk, smul_smul,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  have hh : Integrable (fun t : EuclideanSpace ℝ ι ↦ c * gaussianKernel B L (-t).ofLp) :=
    ((integrable_gaussianKernel hB L).comp_neg).const_mul c
  rw [← hgg, ← momentum_apply]
  refine momentum_eq_weakIntegral hh fun E ↦ ?_
  simp only [g', compContinuous_apply, ContinuousMap.coe_mk, hg]
  congr 1
  rw [← integral_gaussianKernel_neg_mul_fourierChar hB L, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [mul_assoc]
  congr 2
  rw [Real.fourierChar_apply, real_inner_smul_right]
  congr 1
  push_cast
  field_simp

/-- **The heat operator is a translation integral**: `e^{-s|E|²} = ∫ k_s(-t) e^{i⟪t, E⟫} dt` with
the heat kernel `k_s = gaussianKernel (sI) 0`, for `s > 0`. -/
theorem fourierMultiplier_heatSymbol {s : ℝ} (hs : 0 < s) :
    fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) = ContinuousLinearMap.weakIntegral volume
      fun t : EuclideanSpace ℝ ι ↦ gaussianKernel (s • 1) 0 (-t).ofLp • translate F (-t) := by
  have h := fourierMultiplier_eq_weakIntegral_gaussianKernel (F := F)
    ((Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).smul hs) 0 1
    (heatSymbol_apply_eq_scaledGaussian hs.le)
  simpa only [one_mul] using h

/-- **[LP1, eq:diag-regularized-kernel] as an operator identity**: for `s > 0`, `Q ≥ 0`, the heat
sandwich of the normal-form term `X = e^{i⟪δ, A⟫} c e^{-⟪E, QE⟫ + ⟪λ, E⟫} Υ₀` on `L²(ℝ^ι; F)` is
the translation integral of the regularized density:
`e^{-s|E|²} X e^{-s|E|²} = e^{i⟪δ, A⟫} (∫ κ(t) e^{i⟪t, E⟫} dt) Υ₀`, `κ = regularizedDensity`
(Weyl rule, product symbol and Fourier inversion of the Gaussian). -/
theorem heat_mul_weyl_mul_heat {s : ℝ} (hs : 0 < s) {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι) (Υ₀ : F →L[ℂ] F)
    {u : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)} (hu : ∀ ξ, u ξ = (c * scaledGaussian Q lam ξ) • Υ₀) :
    fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) *
        (weyl F δ * fourierMultiplierStarAlgHom F u) *
        fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) =
      weyl F δ * ContinuousLinearMap.weakIntegral volume
          (fun t ↦ regularizedDensity s Q lam c δ t • translate F (-t)) *
        mulL 2 volume (const (EuclideanSpace ℝ ι) Υ₀) := by
  set B : Matrix ι ι ℝ := (2 * s) • 1 + Q
  set L : ι → ℂ := lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)
  have hB : B.PosDef := (Matrix.PosDef.one.smul (by positivity)).add_posSemidef hQ
  set e : ℂ := c * ((Real.exp (-s * ‖δ‖ ^ 2) : ℝ) : ℂ)
  -- the scalar Gaussian symbol, bounded by the `L¹` norm of its density
  have hb (ξ : EuclideanSpace ℝ ι) : ‖(e * scaledGaussian B L ξ) • (1 : F →L[ℂ] F)‖ ≤
      ‖e‖ * (∫ t : EuclideanSpace ℝ ι, ‖gaussianKernel B L (-t).ofLp‖) * ‖(1 : F →L[ℂ] F)‖ := by
    rw [norm_smul, norm_mul]
    gcongr
    rw [← integral_gaussianKernel_neg_mul_fourierChar hB L ξ]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
    simp only [norm_mul, Circle.norm_coe, mul_one]
  have hc : Continuous fun ξ : EuclideanSpace ℝ ι ↦
      (e * scaledGaussian B L ξ) • (1 : F →L[ℂ] F) := by
    unfold scaledGaussian
    fun_prop
  set g₁ : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F) := ofNormedAddCommGroup _ hc _ hb
  have hprod : (heatSymbol F s hs.le).compContinuous (ContinuousMap.addRight ((2 * π)⁻¹ • δ)) *
      u * heatSymbol F s hs.le = g₁ * const (EuclideanSpace ℝ ι) Υ₀ := by
    ext1 ξ
    rw [heatSymbol_compContinuous_mul_mul_heatSymbol_apply hs.le Q lam c δ Υ₀ hu ξ,
      BoundedContinuousFunction.mul_apply, const_apply]
    simp only [g₁, ofNormedAddCommGroup, BoundedContinuousFunction.coe_mk, smul_mul_assoc,
      one_mul]
    rfl
  have hM : fourierMultiplierStarAlgHom F g₁ = ContinuousLinearMap.weakIntegral volume
      (fun t ↦ regularizedDensity s Q lam c δ t • translate F (-t)) :=
    fourierMultiplier_eq_weakIntegral_gaussianKernel hB L e (g := g₁) fun ξ ↦ rfl
  calc _ = mulL 2 volume (charField F ((2 * π)⁻¹ • δ)) * fourierMultiplierStarAlgHom F
        ((heatSymbol F s hs.le).compContinuous (ContinuousMap.addRight ((2 * π)⁻¹ • δ)) *
          u * heatSymbol F s hs.le) :=
        fourierMultiplier_mul_mulL_charField_mul _ _ _
    _ = mulL 2 volume (charField F ((2 * π)⁻¹ • δ)) * (fourierMultiplierStarAlgHom F g₁ *
          fourierMultiplierStarAlgHom F (const (EuclideanSpace ℝ ι) Υ₀)) :=
        congrArg (mulL 2 volume (charField F ((2 * π)⁻¹ • δ)) * ·)
          ((congrArg (fourierMultiplierStarAlgHom F) hprod).trans (map_mul _ _ _))
    _ = mulL 2 volume (charField F ((2 * π)⁻¹ • δ)) * (ContinuousLinearMap.weakIntegral volume
          (fun t ↦ regularizedDensity s Q lam c δ t • translate F (-t)) *
            mulL 2 volume (const (EuclideanSpace ℝ ι) Υ₀)) := by
        rw [fourierMultiplier_const, hM]
    _ = _ := (mul_assoc _ _ _).symm

/-- **The heat operator as a presentation**: `e^{-s|E|²} = e^{i⟨0, A⟩} (∫ k_s(-t) e^{i⟨t, E⟩} dt) 1`
with the heat kernel `k_s = gaussianKernel (sI) 0`. -/
theorem weylPresentation_heat {s : ℝ} (hs : 0 < s) :
    weylPresentation F (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ ι)) (fun _ ↦ volume)
      (fun _ t ↦ gaussianKernel (s • 1) 0 (-t).ofLp) (fun _ ↦ 1) =
        fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) := by
  rw [weylPresentation, Fin.sum_univ_one, weyl_zero, one_mul,
    show const (EuclideanSpace ℝ ι) (1 : F →L[ℂ] F) = 1 from rfl, mulL_one]
  exact (mul_one _).trans (fourierMultiplier_heatSymbol hs).symm

/-- **The heat sandwich of a sum of normal-form terms is a presentation**
([LP1, eq:diag-regularized-kernel], `heat_mul_weyl_mul_heat` on each term): for
`X = ∑ⱼ e^{i⟨δⱼ, A⟩} cⱼ e^{-⟨E, Qⱼ E⟩ + ⟨λⱼ, E⟩} Υⱼ` with `Qⱼ ≥ 0` and `s > 0`,
`e^{-s|E|²} X e^{-s|E|²} = ∑ⱼ e^{i⟨δⱼ, A⟩} (∫ κⱼ(t) e^{i⟨t, E⟩} dt) Υⱼ`,
`κⱼ = regularizedDensity s Qⱼ λⱼ cⱼ δⱼ`. -/
theorem heat_mul_sum_mul_heat_eq_weylPresentation {J : Type*} [Fintype J] {s : ℝ} (hs : 0 < s)
    {Q : J → Matrix ι ι ℝ} (hQ : ∀ j, (Q j).PosSemidef) (lam : J → ι → ℂ) (c : J → ℂ)
    (δ : J → EuclideanSpace ℝ ι) (Υ : J → F →L[ℂ] F)
    {u : J → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F)}
    (hu : ∀ j ξ, u j ξ = (c j * scaledGaussian (Q j) (lam j) ξ) • Υ j) :
    fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) *
        (∑ j, weyl F (δ j) * fourierMultiplierStarAlgHom F (u j)) *
        fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) =
      weylPresentation F δ (fun _ ↦ volume)
        (fun j ↦ regularizedDensity s (Q j) (lam j) (c j) (δ j)) Υ := by
  rw [Finset.mul_sum, Finset.sum_mul, weylPresentation]
  exact Finset.sum_congr rfl fun j _ ↦
    heat_mul_weyl_mul_heat hs (hQ j) (lam j) (c j) (δ j) (Υ j) (hu j)

omit [CompleteSpace F] in
/-- The regularised kernel of a gauge-graded coefficient is gauge covariant under the
same translation of both potentials. No covariance hypothesis on the kernel is needed. -/
theorem regularizedKernel_mul_gauge {G : Type*} [AddCommGroup G]
    {u : G → F →L[ℂ] F} {d : G →+ EuclideanSpace ℝ ι} {δ : EuclideanSpace ℝ ι}
    {Υ : F →L[ℂ] F} (hΥ : Υ ∈ gaugeGrading u d δ)
    (s : ℝ) (Q : Matrix ι ι ℝ) (lam : ι → ℂ) (c : ℂ)
    (x y : EuclideanSpace ℝ ι) (a : G) :
    regularizedKernel s Q lam c δ Υ (x + d a) (y + d a) * u a =
      u a * regularizedKernel s Q lam c δ Υ x y := by
  rw [regularizedKernel_add_add, regularizedKernel, smul_mul_assoc, mul_smul_comm,
    hΥ a, smul_smul, smul_mul_assoc, smul_smul]
  congr 1
  ring


end MeasureTheory.Lp
