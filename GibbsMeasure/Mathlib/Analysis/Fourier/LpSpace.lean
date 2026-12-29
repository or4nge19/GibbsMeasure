/-
Copyright (c) 2026 Matteo Cipollina; 2026 Scott Armstrong, Amélie Loher, Axiomatic_AI.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Scott Armstrong, Amélie Loher
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.MultiplicationOperator
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# The Fourier transform on `L²`: the Fourier integral, covariance and multipliers

Let `V` be a finite-dimensional real inner product space and `F` a complex Hilbert space.
Mathlib defines the Fourier transform on `L²(V; F)` by continuous extension from Schwartz space
(`MeasureTheory.Lp.fourierTransformₗᵢ`) and identifies it with the Fourier integral only on
Schwartz functions. This file identifies it with the Fourier integral `∫ 𝐞 (-⟪x, ξ⟫) • f x` on
all of `L¹ ∩ L²`, derives Plancherel and inversion for integrable functions, proves the
covariance of the `L²` transform under bounded maps of the target, translations and linear
isometries, reads tempered derivatives of `L²` functions as Fourier multipliers, and adds:

* `MeasureTheory.Lp.translate v`: the translation `f ↦ f (· - v)`;
* `MeasureTheory.Lp.charField v`: the bounded continuous field `x ↦ 𝐞 ⟪v, x⟫ • 1`, whose
  multiplication operator is the modulation by the character `𝐞 ⟪v, ·⟫`;
* `MeasureTheory.Lp.fourierMultiplierStarAlgHom g = 𝓕⁻ ∘ M_g ∘ 𝓕` for a bounded continuous operator
  field `g : V →ᵇ (F →L[ℂ] F)`, as a star-algebra homomorphism into the bounded operators.

The `L¹ ∩ L²` class of a function is `MeasureTheory.MemLp.toLp` of an integrable `f` with
`MemLp f 2`; the normed type `L¹ ∩ L²` of a downstream library reads these statements through
its second inclusion.

## Main results

The Fourier integral on `L¹ ∩ L²`:

* `ae_eq_of_integral_schwartzMap_smul_eq`: Schwartz functions separate locally integrable
  functions.
* `MeasureTheory.MemLp.coeFn_fourier_toLp`, `MeasureTheory.MemLp.coeFn_fourierInv_toLp`: on
  `L¹ ∩ L²` the `L²` (inverse) Fourier transform is the (inverse) Fourier integral.
* `MeasureTheory.MemLp.memLp_fourier_two`: the Fourier integral of a square integrable function
  is square integrable.
* `MeasureTheory.Integrable.coeFn_fourierInv_toLp_fourier`: Fourier inversion for an integrable
  function whose Fourier integral is square integrable.
* `MeasureTheory.Integrable.memLp_fourier_two_iff`: an integrable function is square integrable
  iff its Fourier integral is.
* `MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero`: Fourier uniqueness on `L¹`.
* `MeasureTheory.Lp.integral_smul_fourier_eq`: the multiplication formula `∫ φ • 𝓕 f = ∫ 𝓕 φ • f`
  for `φ` Schwartz and `f ∈ L²`.
* `MeasureTheory.Integrable.integral_inner_fourier_fourier`,
  `MeasureTheory.Integrable.integral_norm_sq_fourier`: Parseval and Plancherel for integrable
  functions.

Covariance of the `L²` transform:

* `MeasureTheory.Lp.fourier_compLp`, `MeasureTheory.Lp.fourierInv_compLp`: the `L²` (inverse)
  transform commutes with bounded linear maps of the target; `fourier_mulL_const` is the case of
  a constant operator field.
* `fourier_translate`, `fourierInv_translate`: `𝓕 (τ_v f) = 𝐞 ⟪-v, ·⟫ • 𝓕 f` and
  `𝓕⁻ (τ_v f) = 𝐞 ⟪v, ·⟫ • 𝓕⁻ f`, checked on Schwartz functions and extended by density
  (`ext_toLp`).
* `MeasureTheory.Lp.fourier_compMeasurePreserving_linearIsometryEquiv`: the `L²` transform
  commutes with linear isometries.
* `MeasureTheory.Lp.fourierInv_eq_fourier_compMeasurePreserving_neg`,
  `MeasureTheory.Lp.fourier_fourier_eq`: `𝓕⁻ f = 𝓕 (f (-·))` and **Fourier's reflection formula**
  `𝓕 (𝓕 f) = f (-·)` on `L²`.
* `MeasureTheory.Lp.lineDerivOp_toTemperedDistribution_eq_iff`: the tempered derivative of
  `f ∈ L²` along `m` is `g ∈ L²` iff `𝓕 g = 2πi ⟪·, m⟫ 𝓕 f` almost everywhere.

Multipliers:

* `mulL_charField_eq`: the modulation is `𝓕⁻ ∘ τ_v ∘ 𝓕`.
* `fourierMultiplier_mul_mulL_charField`, **the Weyl rule**:
  `g(ξ)` multiplied in frequency, followed by modulation, satisfies
  `fourierMultiplierStarAlgHom g * M_{𝐞 ⟪v, ·⟫} = M_{𝐞 ⟪v, ·⟫} * fourierMultiplierStarAlgHom
  (g (· + v))`.

## Provenance

The `L¹ ∩ L²` and covariance theorems are ported from or4nge19/DeSitterObservers `3e2b731`,
`DeSitterObservers/ToMathlib/Analysis/Fourier/LpSpace.lean` (Copyright (c) 2026 Scott Armstrong,
Amélie Loher, Axiomatic_AI; Authors: Scott Armstrong, Amélie Loher, Matteo Cipollina). There the
agreement theorems, `Lp.fourier_compLp` and the isometry law are ported from
`scottnarmstrong/LiebThirring` (`LiebThirring/Fourier/IntegralL2.lean`,
`LiebThirring/Fourier/Functoriality.lean`, `LiebThirring/Fourier/Covariance.lean`, commit
`8bf4656`, Lean `v4.35.0-rc2`). Collapsed on the merge: DSO's
`Lp.coeFn_fourier_compMeasurePreserving_add_right` (translation by `a` as modulation, almost
everywhere) is `fourier_translate` at `v = -a`, read through `coeFn_mulL`; and
`fourier_mulL_const` is now the constant-field case of the more general `Lp.fourier_compLp`.

## Placement

`ae_eq_of_integral_schwartzMap_smul_eq` is distribution theory, not Fourier theory: upstream it
belongs in `Mathlib/Analysis/Distribution/TemperedDistribution.lean` (or next to
`ae_eq_of_integral_contDiff_smul_eq`), where `Lp.ker_toTemperedDistributionCLM_eq_bot`, its `Lp`
special case, would be re-proved through it.
-/

@[expose] public section

section Integrable

open MeasureTheory FourierTransform
open scoped SchwartzMap TemperedDistribution InnerProductSpace

section Separation

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Schwartz functions separate locally integrable functions. A real smooth compactly supported
test is a `𝕜`-valued Schwartz function, so this is **`ae_eq_of_integral_contDiff_smul_eq`** read
on a larger class of tests. It is the injectivity behind identifying a function with the tempered
distribution it defines (`𝕜 = ℂ`, the test field of `𝓢'(E, F)`);
**`Lp.ker_toTemperedDistributionCLM_eq_bot`** is its `Lp` special case. -/
theorem ae_eq_of_integral_schwartzMap_smul_eq {μ : Measure E} {f f' : E → F}
    (hf : LocallyIntegrable f μ) (hf' : LocallyIntegrable f' μ)
    (h : ∀ g : 𝓢(E, 𝕜), ∫ x, g x • f x ∂μ = ∫ x, g x • f' x ∂μ) : f =ᵐ[μ] f' := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hf' fun g hg hc ↦ ?_
  have := h ((hc.comp_left (map_zero _) :
    HasCompactSupport ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) ∘ g)).toSchwartzMap (by fun_prop))
  change ∫ x, (g x : 𝕜) • f x ∂μ = ∫ x, (g x : 𝕜) • f' x ∂μ at this
  simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using this

end Separation

variable {V W H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]

namespace MeasureTheory

/-- On `L¹ ∩ L²` the density-defined `L²` Fourier transform is the Fourier integral. Both pair
identically with Schwartz tests: the `L²` side by **`Lp.fourier_toTemperedDistribution_eq`**,
the integral side by Fubini (**`VectorFourier.integral_fourierIntegral_smul_eq_flip`**). -/
theorem MemLp.coeFn_fourier_toLp {f : V → H} (hf2 : MemLp f 2) (hf : Integrable f) :
    ((𝓕 (hf2.toLp f) : Lp H 2 (volume : Measure V)) : V → H) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_schwartzMap_smul_eq (𝕜 := ℂ)
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).locallyIntegrable fun g ↦ ?_
  have hd := congrArg (fun T : 𝓢'(V, H) ↦ T g)
    (Lp.fourier_toTemperedDistribution_eq (hf2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
  rw [← hd, integral_congr_ae (by filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx])]
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ V) Real.continuous_fourierChar continuous_inner g.integrable hf

/-- On `L¹ ∩ L²` the density-defined inverse `L²` Fourier transform is the inverse Fourier
integral; the proof of **`MemLp.coeFn_fourier_toLp`** with the kernel `𝐞 ⟪x, ξ⟫`. -/
theorem MemLp.coeFn_fourierInv_toLp {f : V → H} (hf2 : MemLp f 2) (hf : Integrable f) :
    ((𝓕⁻ (hf2.toLp f) : Lp H 2 (volume : Measure V)) : V → H) =ᵐ[volume] 𝓕⁻ f := by
  refine ae_eq_of_integral_schwartzMap_smul_eq (𝕜 := ℂ)
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂.neg hf).locallyIntegrable fun g ↦ ?_
  have hd := congrArg (fun T : 𝓢'(V, H) ↦ T g)
    (Lp.fourierInv_toTemperedDistribution_eq (hf2.toLp f))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hd
  rw [← hd, integral_congr_ae (by filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx])]
  simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, VectorFourier.fourierIntegral,
    LinearMap.neg_apply, LinearMap.flip_apply, innerₗ_apply_apply, neg_neg, real_inner_comm] using!
    VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ V)
      (μ := (volume : Measure V)) (ν := (volume : Measure V)) Real.continuous_fourierChar
      continuous_inner.neg g.integrable hf

/-- The Fourier integral of a square integrable function is square integrable. For integrable
`f` it represents the class `𝓕 (hf2.toLp f)` by **`MemLp.coeFn_fourier_toLp`**; otherwise it
holds only because `𝓕 f` is the junk value `0` of a non-integrable Bochner integral
(**`Real.fourierIntegral_convergent_iff`**). -/
theorem MemLp.memLp_fourier_two {f : V → H} (hf2 : MemLp f 2) : MemLp (𝓕 f) 2 := by
  by_cases hf : Integrable f
  · exact (Lp.memLp _).ae_eq (hf2.coeFn_fourier_toLp hf)
  · have : 𝓕 f = 0 := by
      ext ξ
      rw [Real.fourier_eq]
      exact integral_undef (mt (Real.fourierIntegral_convergent_iff ξ).1 hf)
    rw [this]
    exact MemLp.zero

/-- **Fourier inversion** for an integrable function whose Fourier integral is square integrable:
the inverse `L²` transform of `𝓕 f` is `f`. Unlike **`Integrable.fourierInv_fourier_eq`** it needs
neither integrability of `𝓕 f` nor continuity of `f`, and it does not assume `f ∈ L²`; the price
is equality almost everywhere. Both sides pair identically with Schwartz tests, by Fubini and
**`Lp.fourier_toTemperedDistribution_eq`**. -/
theorem Integrable.coeFn_fourierInv_toLp_fourier {f : V → H} (hf : Integrable f)
    (hF : MemLp (𝓕 f) 2) :
    ((𝓕⁻ (hF.toLp (𝓕 f)) : Lp H 2 (volume : Measure V)) : V → H) =ᵐ[volume] f := by
  refine ae_eq_of_integral_schwartzMap_smul_eq (𝕜 := ℂ)
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hf.locallyIntegrable fun g ↦ ?_
  let g' : 𝓢(V, ℂ) := 𝓕⁻ g
  have hg : 𝓕 g' = g := FourierTransform.fourier_fourierInv_eq g
  have hd := congrArg (fun T : 𝓢'(V, H) ↦ T g')
    (Lp.fourier_toTemperedDistribution_eq (𝓕⁻ (hF.toLp (𝓕 f))))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    FourierTransform.fourier_fourierInv_eq, hg] at hd
  have hdual : ∫ x, 𝓕 g' x • f x = ∫ x, g' x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ V) Real.continuous_fourierChar continuous_inner g'.integrable hf
  rw [hg] at hdual
  rw [hd, hdual]
  exact integral_congr_ae (by filter_upwards [hF.coeFn_toLp] with x hx; rw [hx])

/-- **Fourier uniqueness on `L¹`**: an integrable function whose Fourier integral vanishes is
zero almost everywhere, with values in any complex Banach space. Every Schwartz test is `𝓕 g'`
for `g' = 𝓕⁻ g`, and `∫ 𝓕 g' • f = ∫ g' • 𝓕 f = 0` by Fubini
(**`VectorFourier.integral_fourierIntegral_smul_eq_flip`**), so the tests do not separate `f`
from `0` (**`ae_eq_of_integral_schwartzMap_smul_eq`**). -/
theorem Integrable.ae_eq_zero_of_fourier_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f : V → F} (hf : Integrable f) (h : 𝓕 f = 0) :
    f =ᵐ[volume] 0 := by
  refine ae_eq_of_integral_schwartzMap_smul_eq (𝕜 := ℂ) hf.locallyIntegrable
    (integrable_zero V F volume).locallyIntegrable fun g ↦ ?_
  let g' : 𝓢(V, ℂ) := 𝓕⁻ g
  have hg : 𝓕 g' = g := FourierTransform.fourier_fourierInv_eq g
  have hdual : ∫ x, 𝓕 g' x • f x = ∫ x, g' x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ V) Real.continuous_fourierChar continuous_inner g'.integrable hf
  rw [hg] at hdual
  simp [hdual, h]

/-- **The multiplication formula on `L²`**: `∫ φ • 𝓕 f = ∫ 𝓕 φ • f` for a Schwartz function `φ`
and `f ∈ L²`, the `L²` form of **`VectorFourier.integral_fourierIntegral_smul_eq_flip`**. Both
sides are the tempered distribution `𝓕 f` tested on `φ`
(**`Lp.fourier_toTemperedDistribution_eq`**). -/
theorem Lp.integral_smul_fourier_eq (φ : 𝓢(V, ℂ)) (f : Lp H 2 (volume : Measure V)) :
    ∫ ξ, φ ξ • (𝓕 f : Lp H 2 (volume : Measure V)) ξ = ∫ x, 𝓕 φ x • f x := by
  have hd := congrArg (fun T : 𝓢'(V, H) ↦ T φ) (Lp.fourier_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
  exact hd.symm

/-- For integrable `f`, square integrability passes both ways between `f` and its Fourier
integral. Only `𝓕 f ∈ L² → f ∈ L²` uses integrability: it is inversion,
**`Integrable.coeFn_fourierInv_toLp_fourier`**, whereas **`MemLp.memLp_fourier_two`** holds for
every `f`. -/
theorem Integrable.memLp_fourier_two_iff {f : V → H} (hf : Integrable f) :
    MemLp (𝓕 f) 2 ↔ MemLp f 2 :=
  ⟨fun hF ↦ (Lp.memLp _).ae_eq (hf.coeFn_fourierInv_toLp_fourier hF), MemLp.memLp_fourier_two⟩

/-- **Parseval** on `L¹ ∩ L²`: the unitarity **`Lp.inner_fourier_eq`** of the `L²` transform read
through **`MemLp.coeFn_fourier_toLp`** and **`L2.inner_def`**. -/
theorem Integrable.integral_inner_fourier_fourier {f g : V → H} (hf : Integrable f)
    (hg : Integrable g) (hf2 : MemLp f 2) (hg2 : MemLp g 2) :
    ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ := calc
  _ = ⟪(𝓕 (hf2.toLp f) : Lp H 2 (volume : Measure V)), 𝓕 (hg2.toLp g)⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [hf2.coeFn_fourier_toLp hf, hg2.coeFn_fourier_toLp hg] with ξ h1 h2
      rw [h1, h2])
  _ = ⟪hf2.toLp f, hg2.toLp g⟫_ℂ := Lp.inner_fourier_eq _ _
  _ = _ := by
    rw [L2.inner_def]
    exact integral_congr_ae (by
      filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2
      rw [h1, h2])

/-- **Plancherel** for integrable functions: **`Integrable.integral_inner_fourier_fourier`** on
the diagonal. No `L²` hypothesis is needed: if `f ∉ L²` then `𝓕 f ∉ L²` by
**`Integrable.memLp_fourier_two_iff`**, and both sides are the junk value `0` of a non-integrable
Bochner integral. -/
theorem Integrable.integral_norm_sq_fourier {f : V → H} (hf : Integrable f) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  by_cases hf2 : MemLp f 2
  · apply Complex.ofRealLI.injective
    simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using
      hf.integral_inner_fourier_fourier hf hf2 hf2
  · have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
    rw [integral_undef, integral_undef]
    · rwa [← memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    · rwa [← memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable,
        hf.memLp_fourier_two_iff]

/-- The `L²` Fourier transform commutes with every bounded complex-linear map of the target: the
Fourier integral does on Schwartz functions (**`ContinuousLinearMap.integral_comp_comm`**), and both
sides are continuous on `L²`, where Schwartz functions are dense. -/
theorem Lp.fourier_compLp (L : H →L[ℂ] K) (f : Lp H 2 (volume : Measure V)) :
    𝓕 (L.compLp f) = L.compLp (𝓕 f) := by
  have hcomp (g : 𝓢(V, H)) : L.compLp (g.toLp 2) = (g.postcompCLM L).toLp 2 := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLp (g.toLp 2), g.coeFn_toLp 2,
      (g.postcompCLM L).coeFn_toLp 2] with x hx hg hgL
    rw [hx, hg, hgL, SchwartzMap.postcompCLM_apply]
  have hpost (g : 𝓢(V, H)) : 𝓕 (g.postcompCLM L) = (𝓕 g).postcompCLM L := by
    ext ξ
    change 𝓕 (fun x ↦ L (g x)) ξ = L (𝓕 (fun x ↦ g x) ξ)
    rw [Real.fourier_eq, Real.fourier_eq,
      ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).2 g.integrable)]
    simp only [Circle.smul_def, map_smul]
  refine DenseRange.induction_on (p := fun f : Lp H 2 (volume : Measure V) ↦
    𝓕 (L.compLp f) = L.compLp (𝓕 f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun g ↦ ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ V K).continuous.comp (L.compLpL 2 volume).continuous)
      ((L.compLpL 2 volume).continuous.comp (Lp.fourierTransformₗᵢ V H).continuous)
  · change 𝓕 (L.compLp (g.toLp 2)) = L.compLp (𝓕 (g.toLp 2))
    rw [hcomp, SchwartzMap.toLp_fourier_eq, hpost, SchwartzMap.toLp_fourier_eq, hcomp]

/-- The inverse `L²` Fourier transform commutes with every bounded complex-linear map of the
target, by **`Lp.fourier_compLp`** and `𝓕 ∘ 𝓕⁻ = id`. -/
theorem Lp.fourierInv_compLp (L : H →L[ℂ] K) (f : Lp H 2 (volume : Measure V)) :
    𝓕⁻ (L.compLp f) = L.compLp (𝓕⁻ f) := calc
  _ = 𝓕⁻ (L.compLp (𝓕 (𝓕⁻ f : Lp H 2 (volume : Measure V)))) := by
    rw [FourierTransform.fourier_fourierInv_eq]
  _ = _ := by rw [← fourier_compLp, FourierTransform.fourierInv_fourier_eq]

/-- The `L²` Fourier transform commutes with linear isometries:
**`Real.fourier_comp_linearIsometry`** on Schwartz functions, extended by density. -/
theorem Lp.fourier_compMeasurePreserving_linearIsometryEquiv (A : W ≃ₗᵢ[ℝ] V)
    (f : Lp H 2 (volume : Measure V)) :
    𝓕 (Lp.compMeasurePreserving A A.measurePreserving f) =
      Lp.compMeasurePreserving A A.measurePreserving (𝓕 f) := by
  have hA (g : 𝓢(V, H)) : Lp.compMeasurePreserving A A.measurePreserving (g.toLp 2) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv g).toLp 2 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (g.toLp 2) A.measurePreserving,
      A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2),
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv g).coeFn_toLp 2]
      with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hc : Continuous (Lp.compMeasurePreserving A A.measurePreserving :
      Lp H 2 (volume : Measure V) → Lp H 2 (volume : Measure W)) :=
    (Lp.isometry_compMeasurePreserving A.measurePreserving).continuous
  refine DenseRange.induction_on (p := fun f : Lp H 2 (volume : Measure V) ↦
    𝓕 (Lp.compMeasurePreserving A A.measurePreserving f) =
      Lp.compMeasurePreserving A A.measurePreserving (𝓕 f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun g ↦ ?_
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ W H).continuous.comp hc)
      (hc.comp (Lp.fourierTransformₗᵢ V H).continuous)
  change 𝓕 (Lp.compMeasurePreserving A A.measurePreserving (g.toLp 2)) =
    Lp.compMeasurePreserving A A.measurePreserving (𝓕 (g.toLp 2))
  rw [hA, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, hA]
  congr 1
  ext x
  exact Real.fourier_comp_linearIsometry A g x

/-- **The `L²` inverse Fourier transform is the Fourier transform of the reflection**
`f ↦ f (-·)`: **`Real.fourierInv_eq_fourier_comp_neg`** on Schwartz functions, extended by
density. -/
theorem Lp.fourierInv_eq_fourier_compMeasurePreserving_neg (f : Lp H 2 (volume : Measure V)) :
    𝓕⁻ f = 𝓕 (Lp.compMeasurePreserving (LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ).measurePreserving f) := by
  set A := LinearIsometryEquiv.neg ℝ (E := V)
  have hA (g : 𝓢(V, H)) : Lp.compMeasurePreserving A A.measurePreserving (g.toLp 2) =
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv g).toLp 2 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (g.toLp 2) A.measurePreserving,
      A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2),
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv g).coeFn_toLp 2]
      with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hc : Continuous (Lp.compMeasurePreserving A A.measurePreserving :
      Lp H 2 (volume : Measure V) → Lp H 2 (volume : Measure V)) :=
    (Lp.isometry_compMeasurePreserving A.measurePreserving).continuous
  refine DenseRange.induction_on (p := fun f : Lp H 2 (volume : Measure V) ↦
    𝓕⁻ f = 𝓕 (Lp.compMeasurePreserving A A.measurePreserving f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun g ↦ ?_
  · exact isClosed_eq (Lp.fourierTransformₗᵢ V H).symm.continuous
      ((Lp.fourierTransformₗᵢ V H).continuous.comp hc)
  change 𝓕⁻ (g.toLp 2) = 𝓕 (Lp.compMeasurePreserving A A.measurePreserving (g.toLp 2))
  rw [hA, SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  congr 1
  ext x
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
  exact congrFun (Real.fourierInv_eq_fourier_comp_neg (g : V → H)) x

/-- **Fourier's reflection formula on `L²`**: `𝓕 (𝓕 f) = f (-·)`. By
**`Lp.fourierInv_eq_fourier_compMeasurePreserving_neg`**, `f = 𝓕⁻ (𝓕 f)` is `𝓕 (𝓕 f)` reflected
(**`Lp.fourier_compMeasurePreserving_linearIsometryEquiv`**). -/
theorem Lp.fourier_fourier_eq (f : Lp H 2 (volume : Measure V)) :
    𝓕 (𝓕 f) = Lp.compMeasurePreserving (LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ).measurePreserving f := by
  set A := LinearIsometryEquiv.neg ℝ (E := V)
  have h := Lp.fourierInv_eq_fourier_compMeasurePreserving_neg (𝓕 f)
  rw [FourierTransform.fourierInv_fourier_eq,
    Lp.fourier_compMeasurePreserving_linearIsometryEquiv] at h
  conv_rhs => rw [h]
  rw [← Lp.compMeasurePreserving_comp_apply]
  convert (Lp.compMeasurePreserving_id_apply (𝓕 (𝓕 f))).symm using 3
  funext x
  simp [A]

section Derivative

open scoped LineDeriv Real

/-- **Derivatives of `L²` functions in Fourier variables**: the tempered derivative of `f ∈ L²`
along `m` is `g ∈ L²` exactly when `𝓕 g = 2πi ⟪·, m⟫ 𝓕 f` almost everywhere. On `𝓢'` the Fourier
transform turns `∂_{m}` into multiplication by `2πi ⟪·, m⟫`
(**`TemperedDistribution.fourier_lineDerivOp_eq`**), the `L²` and `𝓢'` transforms agree
(**`Lp.fourier_toTemperedDistribution_eq`**), Schwartz tests separate locally integrable functions
(**`ae_eq_of_integral_schwartzMap_smul_eq`**), and `𝓕` is injective on `𝓢'`. -/
theorem Lp.lineDerivOp_toTemperedDistribution_eq_iff (f g : Lp H 2 (volume : Measure V))
    (m : V) :
    ∂_{m} (f : 𝓢'(V, H)) = (g : 𝓢'(V, H)) ↔
      (𝓕 g : Lp H 2 (volume : Measure V)) =ᵐ[volume]
        fun ξ ↦ (2 * π * Complex.I * ⟪ξ, m⟫_ℝ) • (𝓕 f : Lp H 2 (volume : Measure V)) ξ := by
  set w : V → H := fun ξ ↦ (2 * π * Complex.I * ⟪ξ, m⟫_ℝ) • (𝓕 f : Lp H 2 (volume : Measure V)) ξ
  have hm : (fun ξ : V ↦ ((⟪ξ, m⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  -- The Fourier transform of `∂_{m} f` pairs with a test `φ` as `∫ φ • w`.
  have key (φ : 𝓢(V, ℂ)) : 𝓕 (∂_{m} (f : 𝓢'(V, H))) φ = ∫ ξ, φ ξ • w ξ := by
    rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq]
    simp only [_root_.smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, SchwartzMap.smulLeftCLM_apply_apply hm]
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [w, smul_smul, smul_eq_mul]
    ring_nf
  have hF (u : Lp H 2 (volume : Measure V)) (φ : 𝓢(V, ℂ)) :
      𝓕 (u : 𝓢'(V, H)) φ = ∫ ξ, φ ξ • (𝓕 u : Lp H 2 (volume : Measure V)) ξ := by
    rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
  constructor
  · intro h
    refine ae_eq_of_integral_schwartzMap_smul_eq (𝕜 := ℂ)
      ((Lp.memLp _).locallyIntegrable (by norm_num))
      (((Lp.memLp _).locallyIntegrable (by norm_num)).continuous_smul (by fun_prop))
      fun φ ↦ ?_
    rw [← hF, ← h, key]
  · intro h
    have h' : 𝓕 (∂_{m} (f : 𝓢'(V, H))) = 𝓕 (g : 𝓢'(V, H)) := by
      ext φ
      rw [key, hF]
      exact integral_congr_ae (by filter_upwards [h] with ξ hξ; rw [hξ])
    simpa using congrArg 𝓕⁻ h'

end Derivative

end MeasureTheory

end Integrable

open MeasureTheory BoundedContinuousFunction FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- Two bounded operators on `L²(V; F)` agreeing on Schwartz functions are equal. -/
theorem ext_toLp {A B : Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2}
    (h : ∀ f : 𝓢(V, F), A (f.toLp 2) = B (f.toLp 2)) : A = B := by
  ext1 g
  exact congrFun ((SchwartzMap.denseRange_toLpCLM (E := V) (F := F) (p := 2)
    ENNReal.ofNat_ne_top).equalizer A.continuous B.continuous (funext h)) g

variable (F) in
/-- Translation `f ↦ f (· - v)` on `L²(V; F)`. -/
def translate (v : V) : Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2 :=
  (compMeasurePreservingₗᵢ ℂ (ContinuousMap.addRight (-v))
    (measurePreserving_add_right volume (-v))).toContinuousLinearMap

omit [CompleteSpace F] in
theorem coeFn_translate (v : V) (f : Lp (α := V) F 2) :
    translate F v f =ᵐ[volume] fun x ↦ f (x - v) := by
  filter_upwards [coeFn_compMeasurePreserving f (measurePreserving_add_right volume (-v))]
    with x hx
  refine hx.trans ?_
  simp [sub_eq_add_neg]

omit [CompleteSpace F] in
theorem translate_toLp (v : V) (f : 𝓢(V, F)) :
    translate F v (f.toLp 2) = (compSubConstCLM ℂ v f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translate v (f.toLp 2), (compSubConstCLM ℂ v f).coeFn_toLp 2,
    (measurePreserving_sub_right volume v).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp 2)] with x h₁ h₂ h₃
  rw [h₁, h₂, compSubConstCLM_apply]
  exact h₃

variable (F) in
/-- The character field `x ↦ 𝐞 ⟪v, x⟫ • 1`. -/
def charField (v : V) : V →ᵇ (F →L[ℂ] F) :=
  ofNormedAddCommGroup (fun x ↦ ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) • (1 : F →L[ℂ] F))
    (by fun_prop) ‖(1 : F →L[ℂ] F)‖ fun x ↦ by
      rw [norm_smul, Circle.norm_coe, one_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
@[simp]
theorem charField_apply (v x : V) :
    charField F v x = ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) • (1 : F →L[ℂ] F) := rfl

omit [CompleteSpace F] in
/-- The inverse Fourier transform of a translate of a Schwartz function. -/
theorem fourierInv_compSubConstCLM (v : V) (f : 𝓢(V, F)) (x : V) :
    𝓕⁻ (compSubConstCLM ℂ v f) x = ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) • 𝓕⁻ f x := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    Real.fourierInv_eq]
  simp_rw [Circle.smul_def, compSubConstCLM_apply]
  rw [← integral_smul]
  have h := integral_sub_right_eq_self (μ := volume)
    (fun u ↦ ((Real.fourierChar ⟪u + v, x⟫ : Circle) : ℂ) • f u) v
  simp only [sub_add_cancel] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul, smul_smul, mul_comm]

/-- **Translation and modulation**: `𝓕⁻ (τ_v f) = 𝐞 ⟪v, ·⟫ • 𝓕⁻ f` on `L²(V; F)`. -/
theorem fourierInv_translate (v : V) (f : Lp (α := V) F 2) :
    𝓕⁻ (translate F v f) = mulL 2 volume (charField F v) (𝓕⁻ f) := by
  set Φ := (fourierTransformₗᵢ V F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := ext_toLp (A := Φ ∘L translate F v) (B := mulL 2 volume (charField F v) ∘L Φ)
    fun f ↦ by
    change 𝓕⁻ (translate F v (f.toLp 2)) = mulL 2 volume (charField F v) (𝓕⁻ (f.toLp 2))
    rw [translate_toLp, toLp_fourierInv_eq, toLp_fourierInv_eq]
    refine (Lp.ext ?_).symm
    filter_upwards [coeFn_mulL (charField F v) ((𝓕⁻ f).toLp 2), (𝓕⁻ f).coeFn_toLp 2,
      (𝓕⁻ (compSubConstCLM ℂ v f)).coeFn_toLp 2] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, fourierInv_compSubConstCLM, charField_apply,
      _root_.smul_apply, one_apply_eq_self]
  exact congrArg (· f) h

omit [CompleteSpace F] in
/-- The Fourier transform of a translate of a Schwartz function. -/
theorem fourier_compSubConstCLM (v : V) (f : 𝓢(V, F)) (x : V) :
    𝓕 (compSubConstCLM ℂ v f) x = ((Real.fourierChar ⟪-v, x⟫ : Circle) : ℂ) • 𝓕 f x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  simp_rw [Circle.smul_def, compSubConstCLM_apply]
  rw [← integral_smul]
  have h := integral_sub_right_eq_self (μ := volume)
    (fun u ↦ ((Real.fourierChar (-⟪u + v, x⟫) : Circle) : ℂ) • f u) v
  simp only [sub_add_cancel] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [inner_add_left, inner_neg_left, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul,
    smul_smul, mul_comm]

/-- **Translation and modulation**: `𝓕 (τ_v f) = 𝐞 ⟪-v, ·⟫ • 𝓕 f` on `L²(V; F)`. -/
theorem fourier_translate (v : V) (f : Lp (α := V) F 2) :
    𝓕 (translate F v f) = mulL 2 volume (charField F (-v)) (𝓕 f) := by
  set Φ := (fourierTransformₗᵢ V F).toContinuousLinearEquiv.toContinuousLinearMap
  have h := ext_toLp (A := Φ ∘L translate F v) (B := mulL 2 volume (charField F (-v)) ∘L Φ)
    fun f ↦ by
    change 𝓕 (translate F v (f.toLp 2)) = mulL 2 volume (charField F (-v)) (𝓕 (f.toLp 2))
    rw [translate_toLp, toLp_fourier_eq, toLp_fourier_eq]
    refine (Lp.ext ?_).symm
    filter_upwards [coeFn_mulL (charField F (-v)) ((𝓕 f).toLp 2), (𝓕 f).coeFn_toLp 2,
      (𝓕 (compSubConstCLM ℂ v f)).coeFn_toLp 2] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, fourier_compSubConstCLM, charField_apply, _root_.smul_apply,
      one_apply_eq_self]
  exact congrArg (· f) h

/-- The modulation by `𝐞 ⟪v, ·⟫` is `𝓕⁻ ∘ τ_v ∘ 𝓕`. -/
theorem mulL_charField_eq (v : V) (f : Lp (α := V) F 2) :
    mulL 2 volume (charField F v) f = 𝓕⁻ (translate F v (𝓕 f)) := by
  rw [fourierInv_translate, fourierInv_fourier_eq]

omit [CompleteSpace F] in
/-- **Translation of a multiplication operator**: `M_g ∘ τ_v = τ_v ∘ M_{g (· + v)}`. -/
theorem mulL_translate (g : V →ᵇ (F →L[ℂ] F)) (v : V) (f : Lp (α := V) F 2) :
    mulL 2 volume g (translate F v f) =
      translate F v (mulL 2 volume (g.compContinuous (ContinuousMap.addRight v)) f) := by
  have h := mulL_comp_compMeasurePreserving (p := 2) (φ := ContinuousMap.addRight (-v))
    (g.compContinuous (ContinuousMap.addRight v)) (measurePreserving_add_right volume (-v)) f
  have hg : (g.compContinuous (ContinuousMap.addRight v)).compContinuous
      (ContinuousMap.addRight (-v)) = g := by
    ext x
    simp
  rw [hg] at h
  exact h

variable (F) in
/-- The **Fourier multiplier** `𝓕⁻ ∘ M_g ∘ 𝓕` of a bounded continuous operator field `g`, as a
star-algebra homomorphism. -/
def fourierMultiplierStarAlgHom :
    (V →ᵇ (F →L[ℂ] F)) →⋆ₐ[ℂ] (Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2) :=
  (fourierTransformₗᵢ V F).symm.conjStarAlgEquiv.toStarAlgHom.comp (mulStarAlgHom volume)

theorem fourierMultiplierStarAlgHom_apply (g : V →ᵇ (F →L[ℂ] F)) (f : Lp (α := V) F 2) :
    fourierMultiplierStarAlgHom F g f = 𝓕⁻ (mulL 2 volume g (𝓕 f)) := rfl

theorem norm_fourierMultiplier_le (g : V →ᵇ (F →L[ℂ] F)) : ‖fourierMultiplierStarAlgHom F g‖ ≤
    ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f ↦ ?_
  rw [fourierMultiplierStarAlgHom_apply]
  change ‖(fourierTransformₗᵢ V F).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (norm_mulL_apply_le g _).trans ?_
  change _ * ‖fourierTransformₗᵢ V F f‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]

/-- The Fourier transform of a Schwartz function commutes with a bounded operator on the
values. -/
theorem fourier_postcompCLM (Υ : F →L[ℂ] F) (f : 𝓢(V, F)) (w : V) :
    𝓕 (f.postcompCLM Υ) w = Υ (𝓕 f w) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← ContinuousLinearMap.integral_comp_comm Υ
      ((Real.fourierIntegral_convergent_iff w).2 f.integrable)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [postcompCLM_apply, Circle.smul_def, map_smul]

/-- The Fourier transform on `L²` commutes with a constant operator field: the multiplication
by `const V Υ` is `Υ.compLp`, and **`Lp.fourier_compLp`** applies. -/
theorem fourier_mulL_const (Υ : F →L[ℂ] F) (f : Lp (α := V) F 2) :
    𝓕 (mulL 2 volume (const V Υ) f) = mulL 2 volume (const V Υ) (𝓕 f) := by
  have hc (g : Lp (α := V) F 2) : mulL 2 volume (const V Υ) g = Υ.compLp g :=
    Lp.ext <| by
      filter_upwards [coeFn_mulL (const V Υ) g, Υ.coeFn_compLp g] with x h₁ h₂
      rw [h₁, h₂, const_apply]
  rw [hc, hc, fourier_compLp]

/-- A constant operator field is its own Fourier multiplier. -/
theorem fourierMultiplier_const (Υ : F →L[ℂ] F) :
    fourierMultiplierStarAlgHom F (const V Υ) = mulL 2 volume (const V Υ) := by
  ext1 f
  rw [fourierMultiplierStarAlgHom_apply, ← fourier_mulL_const, fourierInv_fourier_eq]

/-- **Translations are Fourier multipliers**: `τ_v = 𝓕⁻ ∘ M_{𝐞 ⟪-v, ·⟫} ∘ 𝓕`. -/
theorem translate_eq_fourierMultiplier (v : V) :
    translate F v = fourierMultiplierStarAlgHom F (charField F (-v)) := by
  ext1 f
  rw [fourierMultiplierStarAlgHom_apply, ← fourier_translate, fourierInv_fourier_eq]

/-- **The Weyl rule**: a Fourier multiplier followed by the modulation `𝐞 ⟪v, ·⟫` equals the
modulation followed by the translated multiplier. -/
theorem fourierMultiplier_mul_mulL_charField (g : V →ᵇ (F →L[ℂ] F)) (v : V) :
    fourierMultiplierStarAlgHom F g * mulL 2 volume (charField F v) =
      mulL 2 volume (charField F v) *
        fourierMultiplierStarAlgHom F (g.compContinuous (ContinuousMap.addRight v)) := by
  ext1 f
  simp only [mul_apply_eq_comp, fourierMultiplierStarAlgHom_apply, mulL_charField_eq,
    fourier_fourierInv_eq, mulL_translate]

end MeasureTheory.Lp
