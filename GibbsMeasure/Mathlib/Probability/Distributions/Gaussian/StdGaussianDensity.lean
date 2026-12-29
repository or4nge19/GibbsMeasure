/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The density of the standard Gaussian and the Gaussian change of variables

On a finite-dimensional real inner product space `E` the standard Gaussian `stdGaussian E`
(Mathlib's, defined through an orthonormal basis) has the Lebesgue density proportional to
`e^{-‖x‖²/2}`:

* `ProbabilityTheory.withDensity_exp_neg_norm_sq_div_two`:
  `volume.withDensity (e^{-‖x‖²/2}) = (∫ e^{-‖x‖²/2}) • stdGaussian E`, by the characteristic
  function (`GaussianFourier.integral_cexp_neg_mul_sq_norm_add`) and `Measure.ext_of_charFun`.

Consequently a linear change of variables carries the Gaussian weight of a linear image to the
standard Gaussian of the image, with no integrability hypothesis (both sides are integrals
against measures that are equal up to a positive factor):

* `ProbabilityTheory.integral_exp_neg_norm_sq_div_two_smul_comp`: for a continuous linear
  equivalence `T : F ≃L[ℝ] E` and every `G : E → V`,
  `∫ e^{-‖T y‖²/2} • G (T y) dy = (∫ e^{-‖T y‖²/2} dy) • ∫ G dγ_E`;
* `ProbabilityTheory.integral_exp_neg_norm_sq_div_two_smul_comp_of_injective`: the same for an
  injective linear map `T : F →ₗ[ℝ] E'` onto a subspace `K`, with `γ_K` read in `E'`
  (`(stdGaussian K).map K.subtypeL`);
* `ProbabilityTheory.map_withDensity_exp_neg_norm_sq_div_two_of_injective`: **the law** of `T y`
  under the probability measure `𝒢⁻¹ e^{-‖T y‖²/2} dy`, `𝒢 = ∫ e^{-‖T y‖²/2} dy`, is the
  standard Gaussian of `K`.

The Haar factor of `T` (`Measure.addHaarScalarFactor`, the inverse of the absolute determinant)
appears only in `integral_exp_neg_norm_sq_div_two_smul_comp_eq_smul` and cancels.

Searched (pin `d13f23b7`, declaration grep `(theorem|lemma|def|…) +[^ ]*X`): `X` in
`stdGaussian_eq_withDensity`, `withDensity_stdGaussian`, `stdGaussian_withDensity`,
`integral_stdGaussian`, `lintegral_stdGaussian`: no hits in Mathlib; `Multivariate.lean` has the
characteristic function and the images of `stdGaussian` under isometries only.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian weight `e^{-‖x‖²/2}` is integrable. -/
theorem integrable_exp_neg_norm_sq_div_two :
    Integrable fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2) := by
  have hb : 0 < (1 / 2 : ℂ).re := by norm_num
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hb 0 0).re.congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.re_to_complex, zero_mul, add_zero]
  rw [← Complex.exp_ofReal_re]
  congr 2
  push_cast
  ring

/-- The integral of the Gaussian weight `e^{-‖x‖²/2}` is positive. -/
theorem integral_exp_neg_norm_sq_div_two_pos :
    0 < ∫ x : E, Real.exp (-‖x‖ ^ 2 / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1 / 2) (by norm_num)
  have he : (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) = fun x ↦ Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
    funext x
    congr 1
    ring
  rw [he, h]
  positivity

/-- **The density of the standard Gaussian**: on a finite-dimensional real inner product space,
`volume.withDensity (e^{-‖x‖²/2}) = (∫ e^{-‖x‖²/2}) • stdGaussian E`. -/
theorem withDensity_exp_neg_norm_sq_div_two :
    (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))) =
      ENNReal.ofReal (∫ x : E, Real.exp (-‖x‖ ^ 2 / 2)) • stdGaussian E := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hb : 0 < (1 / 2 : ℂ).re := by norm_num
  have hm : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have := isFiniteMeasure_withDensity_ofReal (μ := (volume : Measure E))
    (integrable_exp_neg_norm_sq_div_two (E := E)).hasFiniteIntegral
  have : IsFiniteMeasure (ENNReal.ofReal (∫ x : E, Real.exp (-‖x‖ ^ 2 / 2)) • stdGaussian E) :=
    ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hZ : ((∫ x : E, Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ) =
      ∫ x : E, cexp (-(1 / 2) * (‖x‖ : ℂ) ^ 2) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hL : ∫ x : E, (ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))).toReal •
      cexp (⟪x, t⟫ * I) = ∫ x : E, cexp (-(1 / 2) * (‖x‖ : ℂ) ^ 2 + I * ⟪t, x⟫) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp,
      ← Complex.exp_add]
    rw [real_inner_comm]
    congr 1
    push_cast
    ring
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), hL,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb, charFun_apply, integral_smul_measure,
    ← charFun_apply, charFun_stdGaussian,
    ENNReal.toReal_ofReal integral_exp_neg_norm_sq_div_two_pos.le, Complex.real_smul, hZ,
    GaussianFourier.integral_cexp_neg_mul_sq_norm hb]
  congr 2
  rw [Complex.I_sq]
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Gaussian change of variables along a linear equivalence, with its Haar factor**:
`∫ e^{-‖T y‖²/2} • G (T y) dy = (c ∫ e^{-‖x‖²/2} dx) • ∫ G dγ_E`, `c` the Haar factor of `T`
(`volume.map T = c • volume`), for every `G`. -/
theorem integral_exp_neg_norm_sq_div_two_smul_comp_eq_smul (T : F ≃L[ℝ] E) (G : E → V) :
    ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) • G (T y) =
      ((Measure.addHaarScalarFactor ((volume : Measure F).map T) (volume : Measure E) : ℝ) *
        ∫ x : E, Real.exp (-‖x‖ ^ 2 / 2)) • ∫ u, G u ∂stdGaussian E := by
  set c := Measure.addHaarScalarFactor ((volume : Measure F).map T) (volume : Measure E)
    with hcdef
  have hc : (volume : Measure F).map T = c • (volume : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hm : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have h1 : ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) • G (T y) =
      ∫ u, Real.exp (-‖u‖ ^ 2 / 2) • G u ∂((volume : Measure F).map T) :=
    (T.toHomeomorph.measurableEmbedding.integral_map
      (fun u ↦ Real.exp (-‖u‖ ^ 2 / 2) • G u)).symm
  have h2 : ∫ u, Real.exp (-‖u‖ ^ 2 / 2) • G u =
      ∫ u, G u ∂((volume : Measure E).withDensity
        fun x ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))) := by
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [h1, hc, integral_smul_nnreal_measure, h2, withDensity_exp_neg_norm_sq_div_two,
    integral_smul_measure, ENNReal.toReal_ofReal integral_exp_neg_norm_sq_div_two_pos.le,
    NNReal.smul_def, smul_smul]

/-- The Gaussian weight of a linear image has the integral `c ∫ e^{-‖x‖²/2}`, `c` the Haar factor
of `T`. -/
theorem integral_exp_neg_norm_sq_div_two_comp_eq (T : F ≃L[ℝ] E) :
    ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) =
      (Measure.addHaarScalarFactor ((volume : Measure F).map T) (volume : Measure E) : ℝ) *
        ∫ x : E, Real.exp (-‖x‖ ^ 2 / 2) := by
  have h := integral_exp_neg_norm_sq_div_two_smul_comp_eq_smul T (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  exact h

/-- The Gaussian weight of a linear image has a positive integral. -/
theorem integral_exp_neg_norm_sq_div_two_comp_pos (T : F ≃L[ℝ] E) :
    0 < ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) := by
  rw [integral_exp_neg_norm_sq_div_two_comp_eq T]
  exact mul_pos (NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _))
    integral_exp_neg_norm_sq_div_two_pos

/-- **The Gaussian change of variables along a linear equivalence**: for `T : F ≃L[ℝ] E` and
every `G : E → V`, `∫ e^{-‖T y‖²/2} • G (T y) dy = (∫ e^{-‖T y‖²/2} dy) • ∫ G dγ_E`. -/
theorem integral_exp_neg_norm_sq_div_two_smul_comp (T : F ≃L[ℝ] E) (G : E → V) :
    ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) • G (T y) =
      (∫ y, Real.exp (-‖T y‖ ^ 2 / 2)) • ∫ u, G u ∂stdGaussian E := by
  rw [integral_exp_neg_norm_sq_div_two_smul_comp_eq_smul T G,
    integral_exp_neg_norm_sq_div_two_comp_eq T]

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- **The Gaussian change of variables along an injective linear map**: for an injective
`T : F →ₗ[ℝ] E'` with range `K` and every `G : E' → V`,
`∫ e^{-‖T y‖²/2} • G (T y) dy = (∫ e^{-‖T y‖²/2} dy) • ∫ G dγ_K`, `γ_K` the standard Gaussian of
`K` read in `E'`. -/
theorem integral_exp_neg_norm_sq_div_two_smul_comp_of_injective {T : F →ₗ[ℝ] E'}
    (hT : Function.Injective T) {K : Submodule ℝ E'} (hK : LinearMap.range T = K)
    (G : E' → V) :
    ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) • G (T y) =
      (∫ y, Real.exp (-‖T y‖ ^ 2 / 2)) • ∫ u, G u ∂((stdGaussian K).map K.subtypeL) := by
  subst hK
  set e : F ≃L[ℝ] LinearMap.range T :=
    (LinearEquiv.ofInjective T hT).toContinuousLinearEquiv with he_def
  have he : ∀ y, ((e y : LinearMap.range T) : E') = T y := fun y ↦ rfl
  have hn : ∀ y, ‖e y‖ = ‖T y‖ := fun y ↦ by rw [← Submodule.norm_coe, he]
  have hs : MeasurableEmbedding (LinearMap.range T).subtypeL :=
    MeasurableEmbedding.subtype_coe
      (LinearMap.range T).isClosed_of_finiteDimensional.measurableSet
  have h := integral_exp_neg_norm_sq_div_two_smul_comp e (fun u ↦ G u)
  simp only [hn, he] at h
  rw [hs.integral_map]
  exact h

/-- **The law of a linear image under its normalized Gaussian weight**: for an injective
`T : F →ₗ[ℝ] E'` with range `K`, the image under `T` of the probability measure
`𝒢⁻¹ e^{-‖T y‖²/2} dy`, `𝒢 = ∫ e^{-‖T y‖²/2} dy`, is the standard Gaussian of `K`. -/
theorem map_withDensity_exp_neg_norm_sq_div_two_of_injective {T : F →ₗ[ℝ] E'}
    (hT : Function.Injective T) {K : Submodule ℝ E'} (hK : LinearMap.range T = K) :
    ((volume : Measure F).withDensity fun y ↦ ENNReal.ofReal
        ((∫ y, Real.exp (-‖T y‖ ^ 2 / 2))⁻¹ * Real.exp (-‖T y‖ ^ 2 / 2))).map T =
      (stdGaussian K).map K.subtypeL := by
  have hTm : Measurable T := (LinearMap.continuous_of_finiteDimensional T).measurable
  have hZpos : 0 < ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) := by
    subst hK
    set e : F ≃L[ℝ] LinearMap.range T :=
      (LinearEquiv.ofInjective T hT).toContinuousLinearEquiv with he_def
    have he : ∀ y, ((e y : LinearMap.range T) : E') = T y := fun y ↦ rfl
    have hn : ∀ y, ‖e y‖ = ‖T y‖ := fun y ↦ by rw [← Submodule.norm_coe, he]
    have h := integral_exp_neg_norm_sq_div_two_comp_pos e
    simp only [hn] at h
    exact h
  set Z := ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) with hZ
  have hint : Integrable fun y ↦ Real.exp (-‖T y‖ ^ 2 / 2) :=
    Integrable.of_integral_ne_zero hZpos.ne'
  ext S hS
  have hTS : MeasurableSet (T ⁻¹' S) := hTm hS
  rw [Measure.map_apply hTm hS, withDensity_apply _ hTS,
    ← ofReal_integral_eq_lintegral_ofReal ((hint.const_mul Z⁻¹).integrableOn)
      (Filter.Eventually.of_forall fun y ↦ mul_nonneg (inv_nonneg.2 hZpos.le)
        (Real.exp_pos _).le)]
  have h3 := integral_exp_neg_norm_sq_div_two_smul_comp_of_injective hT hK
    (S.indicator (1 : E' → ℝ))
  rw [integral_indicator_one hS, ← hZ] at h3
  have hL : ∫ y in T ⁻¹' S, Z⁻¹ * Real.exp (-‖T y‖ ^ 2 / 2) =
      Z⁻¹ * ∫ y, Real.exp (-‖T y‖ ^ 2 / 2) • S.indicator (1 : E' → ℝ) (T y) := by
    rw [integral_const_mul, ← integral_indicator hTS]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : T y ∈ S
    · rw [Set.indicator_of_mem (show y ∈ T ⁻¹' S from hy), Set.indicator_of_mem hy,
        Pi.one_apply, smul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem (show y ∉ T ⁻¹' S from hy), Set.indicator_of_notMem hy,
        smul_zero]
  rw [hL, h3, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hZpos.ne', one_mul, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end ProbabilityTheory
