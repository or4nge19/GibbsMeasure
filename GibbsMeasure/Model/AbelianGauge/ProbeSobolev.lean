/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FourierTransform
public import GibbsMeasure.Mathlib.Analysis.Fourier.LpSpace
public import GibbsMeasure.Model.AbelianGauge.ProbeVariance
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Sobolev approximation of the probe test form

For a smooth compactly supported antisymmetric two-form `β` on `ℝ³` and a mesh `η > 0`, this file
compares the test two-form `f^η` of `ProbeSource` (`probeTest`, built from centred differences)
with the continuum test form `f = d d^* β` (`continuumTest`): `f_{μν} = ∂_μ a_ν - ∂_ν a_μ` with
`a_ν = -∑_{α≠ν} ∂_α β_{αν}` (`continuumPotential`, partial derivatives `partialDeriv`).

The Sobolev norm lives on the Fourier side of Mathlib's transform
`𝓕 F ξ = ∫ e^{-2πi⟨x, ξ⟩} F x dx` on the Euclidean model `FourierSpace = EuclideanSpace ℝ (Fin 3)`
of `ProbeSpace`: `euclideanLift g = (g ∘ ofLp : FourierSpace → ℂ)` (`ofLp` preserves volume) and
`‖g‖²_{H^t} = ∫ (1 + |2πξ|²)^t |𝓕 g ξ|² dξ` (`sobolevWeight`, `sobolevNormSq`). The weight is the
symbol of `(1 - Δ)^t`; the substitution `p = 2πξ` turns it into the weight `(1 + |p|²)^t` of the
angular-frequency transform `ĝ(p) = ∫ e^{-ip·x} g x dx` used in the manuscript, and
`‖g‖²_{H^0} = ∫ g²` (`sobolevNormSq_zero`, Plancherel).

## Main results

* `fourier_euclideanLift_centeredDiff`, `fourier_euclideanLift_partialDeriv`: `δ_{η,μ}` and `∂_μ`
  act on the Fourier side as multiplication by `i s_μ`, `s_μ = 2η⁻¹ sin(πηξ_μ)` (`diffSymbol`),
  and by `i p_μ`, `p_μ = 2πξ_μ`. For any family of operators `D` with symbols `i m`, the Fourier
  transform of `formTest D β` is the symbol `formSymbol m β̂` (`fourier_formTest`); `probeTest`
  and `continuumTest` are `formTest` of `centeredDiff η` and of `partialDeriv`.
* `sum_norm_formSymbol_sub_sq_le` (the pointwise estimate): from `|s_μ| ≤ |p_μ|` and
  `|s_μ - p_μ| ≤ η²|p_μ|³/24` (`abs_diffSymbol_le`, `abs_diffSymbol_sub_le`), each product obeys
  `|s_μ s_ν - p_μ p_ν| ≤ η²|p|⁴/12` (`abs_mul_sub_mul_le`); each component of `f^η - f` has four
  such terms, and for antisymmetric `β`,
  `∑_{μ<ν} |𝓕(f^η - f)_{μν}|² ≤ (η²/3)² |p|⁸ ∑_{μ<ν} |β̂_{μν}|²`.
* `sum_sobolevNormSq_probeTest_sub_le`, `sqrt_sum_sobolevNormSq_probeTest_sub_le` (**[RRM1]
  `eq:cells-test-error`**): for every `s : ℝ` and `η > 0`,
  `‖f^η - f‖_{H^s} ≤ (η²/3) ‖β‖_{H^{s+4}} ≤ η² ‖β‖_{H^{s+4}}`, where
  `‖γ‖²_{H^t} = ∑_{μ<ν} ‖γ_{μν}‖²_{H^t}`. The manuscript's restriction `η ≤ 1` is not needed.
* `abs_sqrt_latticeVariance_sub_sqrt_le` (**[RRM1] `eq:cells-variance-limit`**): for `0 < η ≤ 1`,
  `|√v_η - ‖f‖₂| ≤ 21 η K (2r + 4)^{3/2} + η² ‖β‖_{H⁴}`, from the cell-average part
  `abs_sqrt_latticeVariance_sub_le`, the `L²` reverse triangle inequality and Plancherel.

The host gaps of Mathlib's Fourier transform on `V → E` used here (linearity on integrable
functions, translation, `𝐞 t - 𝐞 (-t) = 2i sin 2πt`: `Real.fourier_fun_sub`,
`Real.fourier_fun_neg`, `Real.fourier_fun_sum`, `Real.fourier_comp_add_right`,
`Real.fourierChar_sub_fourierChar_neg`) are in
`GibbsMeasure.Mathlib.Analysis.Fourier.FourierTransform`.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §2,
  `eq:cells-test-error` (lines 465–480) and `eq:cells-variance-limit` (lines 620–662).

## Searches

Mathlib `d13f23b7` has Sobolev spaces as tempered distributions, `TemperedDistribution.MemSobolev`
and `BesselPotentialSpace` (`Mathlib/Analysis/Distribution/Sobolev.lean`,
`Mathlib/Analysis/FunctionalSpaces/BesselPotentialSpace.lean`), with the weight
`(1 + ‖ξ‖²)^{s/2}`, i.e. the operator `(1 - (2π)⁻²Δ)^{s/2}`. The manuscript's constant `1` refers
to `(1 - Δ)^{s/2}` (the symbol bound `|2πξ|⁸ ≤ (1 + |2πξ|²)⁴` used here reads
`(2π)⁸ |ξ|⁸ ≤ (2π)⁸ (1 + |ξ|²)⁴` in Mathlib's normalization), so `sobolevNormSq` carries the
weight `(1 + |2πξ|²)^t`; no bridge to `BesselPotentialSpace` is proved here. Consumed:
`Real.fourier_eq`, `Real.fourierIntegral_convergent_iff`,
`VectorFourier.fourierIntegral_comp_add_right`, `Real.fourier_fderiv`,
`Real.fourier_continuousLinearMap_apply`, `HasCompactSupport.toSchwartzMap`,
`SchwartzMap.fourier_coe`, `SchwartzMap.smulLeftCLM`, `SchwartzMap.memLp`,
`Function.hasTemperateGrowth_one_add_norm_sq_rpow`,
`EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `Real.abs_sub_sin_le`,
`Real.abs_sin_le_abs`, `sq_sum_le_card_mul_sum_sq`; from the carrier `Real.instFourierSMul`
(`GibbsMeasure.Mathlib.Analysis.Fourier.FourierTransform`), Plancherel on `L¹`
`MeasureTheory.Integrable.integral_norm_sq_fourier`
(`GibbsMeasure.Mathlib.Analysis.Fourier.LpSpace`), `MeasureTheory.abs_sqrt_integral_sq_sub_le`
and `Real.abs_sqrt_sum_sq_sub_le`. Absent: the Fourier transform of a difference, negation or
finite sum of integrable functions on `V → E` (Mathlib has `VectorFourier.fourierIntegral_add`;
`FourierAdd` is only on `𝓢`, `𝓢'` and `L²`), a `Real` translation formula (only
`VectorFourier.fourierIntegral_comp_add_right`, and the carrier's Schwartz
`fourier_compSubConstCLM`), the identity for `𝐞 t - 𝐞 (-t)`, the symbol of a centred difference
and a continuum test form on `ProbeSpace`: searched `fourierIntegral_sub`, `fourierIntegral_neg`,
`fourierIntegral_sum`, `fourier_fun_`, `fourier_sub`, `fourier_comp_add`, `fourierChar_neg`,
`fourierChar_sub` in Mathlib and `GibbsMeasure/`, and `sobolev`, `continuumTest`,
`continuumPotential`, `formTest`, `diffSymbol` in `GibbsMeasure/`. The carrier's
`SchwartzMap.codifferential` (`-∑_μ ∂_μ β_{μν}` on Schwartz maps of `EuclideanSpace`) is the
Schwartz-level `d^*`; `continuumPotential` is its analogue on functions of `ProbeSpace`, the
carrier of `probeTest`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ContDiff FourierTransform Real SchwartzMap RealInnerProductSpace

namespace AbelianGauge

/-! ### The Euclidean model and the Sobolev norm -/

/-- The Euclidean space `ℝ³`, the domain of Mathlib's Fourier transform
`𝓕 F ξ = ∫ e^{-2πi⟨x, ξ⟩} F x dx`. -/
abbrev FourierSpace := EuclideanSpace ℝ (Fin 3)

/-- The identification `ofLp` of the Euclidean space with the probe space (the sup-norm `ℝ³`). -/
noncomputable abbrev probeEquiv : FourierSpace ≃L[ℝ] ProbeSpace :=
  PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ

/-- The complex function `x ↦ g x` on the Euclidean space of a real function on `ProbeSpace`. -/
noncomputable def euclideanLift (g : ProbeSpace → ℝ) (x : FourierSpace) : ℂ := (g x.ofLp : ℂ)

/-- The Sobolev weight `(1 + |2πξ|²)^t`, the symbol of `(1 - Δ)^t` in Mathlib's Fourier
convention. -/
noncomputable def sobolevWeight (t : ℝ) (ξ : FourierSpace) : ℝ := (1 + ‖(2 * π) • ξ‖ ^ 2) ^ t

/-- The squared Sobolev norm `‖g‖²_{H^t} = ∫ (1 + |2πξ|²)^t |𝓕 g (ξ)|² dξ`, a Bochner integral:
it is the junk value `0` if the integrand is not integrable, which
`integrable_sobolevWeight_mul` excludes for smooth compactly supported `g`. -/
noncomputable def sobolevNormSq (t : ℝ) (g : ProbeSpace → ℝ) : ℝ :=
  ∫ ξ, sobolevWeight t ξ * ‖𝓕 (euclideanLift g) ξ‖ ^ 2

theorem euclideanLift_eq_comp (g : ProbeSpace → ℝ) :
    euclideanLift g = Complex.ofReal ∘ g ∘ probeEquiv.toHomeomorph := rfl

theorem euclideanLift_neg (g : ProbeSpace → ℝ) :
    euclideanLift (-g) = fun x ↦ -euclideanLift g x := by
  funext x
  simp [euclideanLift]

theorem hasCompactSupport_euclideanLift {g : ProbeSpace → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (euclideanLift g) := by
  rw [euclideanLift_eq_comp]
  exact (hg.comp_homeomorph _).comp_left Complex.ofReal_zero

theorem contDiff_euclideanLift {g : ProbeSpace → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (euclideanLift g) :=
  Complex.ofRealCLM.contDiff.comp (hg.comp probeEquiv.contDiff)

theorem integrable_euclideanLift {g : ProbeSpace → ℝ} (hg : Integrable g) :
    Integrable (euclideanLift g) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).integrable_comp_of_integrable hg.ofReal

theorem fderiv_euclideanLift_apply {g : ProbeSpace → ℝ} (hg : Differentiable ℝ g)
    (x m : FourierSpace) :
    fderiv ℝ (euclideanLift g) x m = (fderiv ℝ g x.ofLp m.ofLp : ℂ) := by
  have h : HasFDerivAt (euclideanLift g) (Complex.ofRealCLM.comp ((fderiv ℝ g x.ofLp).comp
      (probeEquiv : FourierSpace →L[ℝ] ProbeSpace))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hg _).hasFDerivAt.comp x probeEquiv.hasFDerivAt)
  rw [h.fderiv]
  rfl

/-- **Plancherel's theorem** on `ProbeSpace`: `‖g‖²_{H^0} = ∫ g²` for every integrable `g`. -/
theorem sobolevNormSq_zero {g : ProbeSpace → ℝ} (hg : Integrable g) :
    sobolevNormSq 0 g = ∫ y, g y ^ 2 := by
  simp only [sobolevNormSq, sobolevWeight, Real.rpow_zero, one_mul,
    (integrable_euclideanLift hg).integral_norm_sq_fourier]
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    fun y ↦ g y ^ 2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [euclideanLift, Complex.norm_real, sq_abs]

/-- The weighted square `(1 + |2πξ|²)^t |𝓕 g|²` of a smooth compactly supported function is
integrable, for every `t : ℝ`: `𝓕 g` is a Schwartz function. -/
theorem integrable_sobolevWeight_mul {g : ProbeSpace → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (t : ℝ) :
    Integrable fun ξ ↦ sobolevWeight t ξ * ‖𝓕 (euclideanLift g) ξ‖ ^ 2 := by
  set G : 𝓢(FourierSpace, ℂ) :=
    (hasCompactSupport_euclideanLift hc).toSchwartzMap (contDiff_euclideanLift hg)
  set w : FourierSpace → ℂ := fun ξ ↦ (((1 + ‖(2 * π) • ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by
    have h₁ := Function.hasTemperateGrowth_one_add_norm_sq_rpow FourierSpace (t / 2)
    have h₂ : (fun ξ : FourierSpace ↦ (2 * π) • ξ).HasTemperateGrowth :=
      ((2 * π) • ContinuousLinearMap.id ℝ FourierSpace).hasTemperateGrowth
    exact Complex.hasTemperateGrowth_ofReal.comp (h₁.comp h₂)
  have h := ((SchwartzMap.smulLeftCLM ℂ w (𝓕 G)).memLp 2).integrable_norm_rpow
    (by norm_num) (by norm_num)
  refine h.congr (ae_of_all _ fun ξ ↦ ?_)
  have hX : 0 < 1 + ‖(2 * π) • ξ‖ ^ 2 := by positivity
  have hw' : ‖w ξ‖ = (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (t / 2) := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (Real.rpow_pos_of_pos hX _)
  have hsq : ((1 + ‖(2 * π) • ξ‖ ^ 2) ^ (t / 2)) ^ 2 = sobolevWeight t ξ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, sobolevWeight]
    norm_num
  simp only [SchwartzMap.smulLeftCLM_apply_apply hw, SchwartzMap.fourier_coe, smul_eq_mul,
    norm_mul, hw', ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, hsq]
  rfl

theorem sobolevWeight_add_four (s : ℝ) (ξ : FourierSpace) :
    sobolevWeight (s + 4) ξ = sobolevWeight s ξ * (1 + ‖(2 * π) • ξ‖ ^ 2) ^ 4 := by
  rw [sobolevWeight, sobolevWeight, Real.rpow_add (by positivity), Real.rpow_ofNat]

theorem sum_sq_two_pi_mul (ξ : FourierSpace) :
    ∑ c, (2 * π * ξ c) ^ 2 = ‖(2 * π) • ξ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [PiLp.smul_apply]

/-! ### Fourier transforms of centred differences and partial derivatives -/

/-- The symbol `s_μ(ξ) = 2 η⁻¹ sin(π η ξ_μ)` of the centred difference `δ_{η,μ}`: the centred
difference acts on the Fourier side as multiplication by `i s_μ`. -/
noncomputable def diffSymbol (η : ℝ) (μ : Fin 3) (ξ : FourierSpace) : ℝ :=
  2 * Real.sin (π * η * ξ μ) / η

theorem ofLp_smul_single (c : ℝ) (μ : Fin 3) :
    (c • EuclideanSpace.single μ (1 : ℝ)).ofLp = c • unitVec μ := by
  simp [unitVec]

/-- **The Fourier transform of a centred difference**: `𝓕(δ_{η,μ} g) = i s_μ 𝓕 g`. -/
theorem fourier_euclideanLift_centeredDiff {g : ProbeSpace → ℝ} (hg : Integrable g) (η : ℝ)
    (μ : Fin 3) (ξ : FourierSpace) :
    𝓕 (euclideanLift (centeredDiff η μ g)) ξ =
      Complex.I * diffSymbol η μ ξ * 𝓕 (euclideanLift g) ξ := by
  have hG := integrable_euclideanLift hg
  set a : FourierSpace := (η / 2) • EuclideanSpace.single μ 1
  have e : euclideanLift (centeredDiff η μ g) = (η⁻¹ : ℂ) • fun x ↦
      euclideanLift g (x + a) - euclideanLift g (x + -a) := by
    funext x
    simp only [euclideanLift, centeredDiff, a, WithLp.ofLp_add, WithLp.ofLp_neg,
      ofLp_smul_single, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [sub_eq_add_neg _ ((η / 2) • unitVec μ)]
    ring
  have ha : ⟪a, ξ⟫ = η / 2 * ξ μ := by
    simp [a, inner_smul_left, EuclideanSpace.inner_single_left]
  rw [e, FourierTransform.fourier_smul, Pi.smul_apply,
    Real.fourier_fun_sub (hG.comp_add_right a) (hG.comp_add_right (-a)),
    Real.fourier_comp_add_right, Real.fourier_comp_add_right, inner_neg_left, ha,
    Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← sub_mul,
    Real.fourierChar_sub_fourierChar_neg, diffSymbol]
  push_cast
  ring_nf

/-- **The Fourier transform of a partial derivative**: `𝓕(∂_μ g) = i (2πξ_μ) 𝓕 g`. -/
theorem fourier_euclideanLift_partialDeriv {g : ProbeSpace → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (μ : Fin 3) (ξ : FourierSpace) :
    𝓕 (euclideanLift (partialDeriv μ g)) ξ =
      Complex.I * (2 * π * ξ μ : ℝ) * 𝓕 (euclideanLift g) ξ := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hG := contDiff_euclideanLift hg
  have hGd : Differentiable ℝ (euclideanLift g) := hG.differentiable (by simp)
  have hGi : Integrable (euclideanLift g) :=
    integrable_euclideanLift (hg.continuous.integrable_of_hasCompactSupport hc)
  have hG'i : Integrable (fderiv ℝ (euclideanLift g)) :=
    (hG.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((hasCompactSupport_euclideanLift hc).fderiv (𝕜 := ℝ))
  have e : euclideanLift (partialDeriv μ g) =
      fun x ↦ fderiv ℝ (euclideanLift g) x (EuclideanSpace.single μ 1) := by
    funext x
    rw [fderiv_euclideanLift_apply hd]
    simp [euclideanLift, partialDeriv, unitVec]
  rw [e, ← Real.fourier_continuousLinearMap_apply hG'i, Real.fourier_fderiv hGi hGd hG'i]
  simp [EuclideanSpace.inner_single_right, innerSL_apply_apply ℝ]
  ring

/-! ### Smooth compactly supported functions -/

theorem hasCompactSupport_centeredDiff {g : ProbeSpace → ℝ} (hg : HasCompactSupport g) (η : ℝ)
    (μ : Fin 3) : HasCompactSupport (centeredDiff η μ g) := by
  have h₁ := hg.comp_homeomorph (Homeomorph.addRight ((η / 2) • unitVec μ))
  have h₂ := hg.comp_homeomorph (Homeomorph.addRight (-((η / 2) • unitVec μ)))
  have h := (h₁.sub h₂).comp_left (g := fun t : ℝ ↦ t / η) (zero_div η)
  convert h using 1
  funext y
  simp [centeredDiff, sub_eq_add_neg]

theorem hasCompactSupport_partialDeriv {g : ProbeSpace → ℝ} (hg : HasCompactSupport g)
    (i : Fin 3) : HasCompactSupport (partialDeriv i g) :=
  hg.fderiv_apply (𝕜 := ℝ) (unitVec i)

theorem hasCompactSupport_neg_sum {ι : Type*} (s : Finset ι) {h : ι → ProbeSpace → ℝ}
    (hh : ∀ i ∈ s, HasCompactSupport (h i)) : HasCompactSupport fun y ↦ -∑ i ∈ s, h i y := by
  convert (HasCompactSupport.finset_sum hh).neg using 1
  funext y
  simp

theorem contDiff_hasCompactSupport_centeredDiff (η : ℝ) (μ : Fin 3) (g : ProbeSpace → ℝ)
    (hg : ContDiff ℝ ∞ g ∧ HasCompactSupport g) :
    ContDiff ℝ ∞ (centeredDiff η μ g) ∧ HasCompactSupport (centeredDiff η μ g) :=
  ⟨contDiff_centeredDiff hg.1 η μ, hasCompactSupport_centeredDiff hg.2 η μ⟩

theorem contDiff_hasCompactSupport_partialDeriv (μ : Fin 3) (g : ProbeSpace → ℝ)
    (hg : ContDiff ℝ ∞ g ∧ HasCompactSupport g) :
    ContDiff ℝ ∞ (partialDeriv μ g) ∧ HasCompactSupport (partialDeriv μ g) :=
  ⟨contDiff_partialDeriv hg.1 μ, hasCompactSupport_partialDeriv hg.2 μ⟩

theorem hasCompactSupport_of_norm_sub_le {g : ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (h : ∀ y, g y ≠ 0 → ‖y - z‖ ≤ r) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall z r) fun y hy ↦ by
    by_contra hne
    exact hy (by rw [Metric.mem_closedBall, dist_eq_norm]; exact h y hne)

/-! ### The test two-form of a family of operators -/

/-- For a family `D` of operators on functions on `ProbeSpace`, the potential
`a_ν = -∑_{μ ≠ ν} D_μ β_{μν}` of a two-form `β`. -/
noncomputable def formPotential (D : Fin 3 → (ProbeSpace → ℝ) → ProbeSpace → ℝ)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (ν : Fin 3) : ProbeSpace → ℝ :=
  fun y ↦ -∑ μ ∈ univ.filter (· ≠ ν), D μ (β μ ν) y

/-- The test two-form `f_{μν} = D_μ a_ν - D_ν a_μ` of the potential `a = formPotential D β`. -/
noncomputable def formTest (D : Fin 3 → (ProbeSpace → ℝ) → ProbeSpace → ℝ)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (μ ν : Fin 3) : ProbeSpace → ℝ :=
  fun y ↦ D μ (formPotential D β ν) y - D ν (formPotential D β μ) y

/-- The continuum potential `a_ν = -∑_{α ≠ ν} ∂_α β_{αν}`. -/
noncomputable def continuumPotential (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (ν : Fin 3) :
    ProbeSpace → ℝ :=
  fun y ↦ -∑ μ ∈ univ.filter (· ≠ ν), partialDeriv μ (β μ ν) y

/-- The continuum test two-form `f = d d^* β`: `f_{μν} = ∂_μ a_ν - ∂_ν a_μ`. -/
noncomputable def continuumTest (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (μ ν : Fin 3) :
    ProbeSpace → ℝ :=
  fun y ↦ partialDeriv μ (continuumPotential β ν) y - partialDeriv ν (continuumPotential β μ) y

theorem probeTest_eq_formTest (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    probeTest η β = formTest (centeredDiff η) β := rfl

theorem continuumTest_eq_formTest (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    continuumTest β = formTest partialDeriv β := rfl

/-- The symbol `∑_{α≠ν} m_μ m_α B_{αν} - ∑_{α≠μ} m_ν m_α B_{αμ}` of the test two-form of the
operators of symbols `i m`. -/
noncomputable def formSymbol (m : Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℂ) (μ ν : Fin 3) : ℂ :=
  ∑ α ∈ univ.filter (· ≠ ν), ((m μ * m α : ℝ) : ℂ) * B α ν -
    ∑ α ∈ univ.filter (· ≠ μ), ((m ν * m α : ℝ) : ℂ) * B α μ

section Form

variable {D : Fin 3 → (ProbeSpace → ℝ) → ProbeSpace → ℝ} {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}

theorem contDiff_hasCompactSupport_formPotential
    (hD : ∀ μ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g →
      ContDiff ℝ ∞ (D μ g) ∧ HasCompactSupport (D μ g))
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (ν : Fin 3) :
    ContDiff ℝ ∞ (formPotential D β ν) ∧ HasCompactSupport (formPotential D β ν) :=
  ⟨(ContDiff.sum fun μ _ ↦ (hD μ _ (hβ μ ν)).1).neg,
    hasCompactSupport_neg_sum _ fun μ _ ↦ (hD μ _ (hβ μ ν)).2⟩

theorem contDiff_hasCompactSupport_formTest
    (hD : ∀ μ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g →
      ContDiff ℝ ∞ (D μ g) ∧ HasCompactSupport (D μ g))
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (μ ν : Fin 3) :
    ContDiff ℝ ∞ (formTest D β μ ν) ∧ HasCompactSupport (formTest D β μ ν) := by
  have h₁ := hD μ _ (contDiff_hasCompactSupport_formPotential hD hβ ν)
  have h₂ := hD ν _ (contDiff_hasCompactSupport_formPotential hD hβ μ)
  exact ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩

/-- **The symbol of the test two-form**: if each `D_μ` acts on the Fourier side as
multiplication by `i m_μ`, then `𝓕 f_{μν} = ∑_{α≠ν} m_μ m_α β̂_{αν} - ∑_{α≠μ} m_ν m_α β̂_{αμ}`. -/
theorem fourier_formTest {m : Fin 3 → FourierSpace → ℝ}
    (hD : ∀ μ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g →
      ContDiff ℝ ∞ (D μ g) ∧ HasCompactSupport (D μ g))
    (hm : ∀ μ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g → ∀ ξ,
      𝓕 (euclideanLift (D μ g)) ξ = Complex.I * m μ ξ * 𝓕 (euclideanLift g) ξ)
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν)) (μ ν : Fin 3)
    (ξ : FourierSpace) :
    𝓕 (euclideanLift (formTest D β μ ν)) ξ =
      formSymbol (fun a ↦ m a ξ) (fun a b ↦ 𝓕 (euclideanLift (β a b)) ξ) μ ν := by
  have hint : ∀ g : ProbeSpace → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g →
      Integrable (euclideanLift g) := fun g hg ↦
    integrable_euclideanLift (hg.1.continuous.integrable_of_hasCompactSupport hg.2)
  have hI : ∀ (a : ℝ) (b : Fin 3 → ℝ) (x : Fin 3 → ℂ) (s : Finset (Fin 3)),
      Complex.I * a * -∑ α ∈ s, Complex.I * b α * x α =
        ∑ α ∈ s, ((a * b α : ℝ) : ℂ) * x α := by
    intro a b x s
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    push_cast
    linear_combination (-(a : ℂ) * b α * x α) * Complex.I_sq
  have hpot : ∀ ν', 𝓕 (euclideanLift (formPotential D β ν')) ξ =
      -∑ α ∈ univ.filter (· ≠ ν'), Complex.I * m α ξ * 𝓕 (euclideanLift (β α ν')) ξ := by
    intro ν'
    have e : euclideanLift (formPotential D β ν') =
        fun x ↦ -∑ α ∈ univ.filter (· ≠ ν'), euclideanLift (D α (β α ν')) x := by
      funext x
      simp [euclideanLift, formPotential]
    rw [e, Real.fourier_fun_neg,
      Real.fourier_fun_sum _ fun α _ ↦ hint _ (hD α _ (hβ α ν'))]
    simp only [hm _ _ (hβ _ ν')]
  have hpν := contDiff_hasCompactSupport_formPotential hD hβ ν
  have hpμ := contDiff_hasCompactSupport_formPotential hD hβ μ
  have e : euclideanLift (formTest D β μ ν) = fun x ↦
      euclideanLift (D μ (formPotential D β ν)) x -
        euclideanLift (D ν (formPotential D β μ)) x := by
    funext x
    simp [euclideanLift, formTest]
  rw [e, Real.fourier_fun_sub (hint _ (hD μ _ hpν)) (hint _ (hD ν _ hpμ)), hm _ _ hpν,
    hm _ _ hpμ, hpot, hpot, hI, hI]
  rfl

end Form

/-! ### The symbol estimate -/

theorem abs_diffSymbol_le {η : ℝ} (hη : 0 < η) (μ : Fin 3) (ξ : FourierSpace) :
    |diffSymbol η μ ξ| ≤ |2 * π * ξ μ| := by
  have h := Real.abs_sin_le_abs (x := π * η * ξ μ)
  have e : |2 * π * ξ μ| = 2 * |π * η * ξ μ| / η := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hη, abs_of_pos Real.pi_pos, abs_two]
    field_simp
  rw [e, diffSymbol, abs_div, abs_mul, abs_two, abs_of_pos hη]
  gcongr

theorem abs_diffSymbol_sub_le {η : ℝ} (hη : 0 < η) (μ : Fin 3) (ξ : FourierSpace) :
    |diffSymbol η μ ξ - 2 * π * ξ μ| ≤ η ^ 2 * |2 * π * ξ μ| ^ 3 / 24 := by
  set x := π * η * ξ μ
  have e : diffSymbol η μ ξ - 2 * π * ξ μ = -(2 / η) * (x - Real.sin x) := by
    simp only [diffSymbol, x]
    field_simp
    ring
  have e' : 2 * π * ξ μ = 2 / η * x := by
    simp only [x]
    field_simp
  have h2 : (0 : ℝ) < 2 / η := by positivity
  rw [e, e', abs_mul, abs_neg, abs_mul, abs_of_pos h2]
  have h := Real.abs_sub_sin_le x
  calc 2 / η * |x - Real.sin x| ≤ 2 / η * (|x| ^ 3 / 6) := by gcongr
    _ = η ^ 2 * (2 / η * |x|) ^ 3 / 24 := by field_simp; ring

/-- `|s_a s_b - p_a p_b| ≤ η²|p|⁴/12` from `|s_a| ≤ |p_a|` and `|s_a - p_a| ≤ η²|p_a|³/24`. -/
theorem abs_mul_sub_mul_le {η : ℝ} {s p : Fin 3 → ℝ} (hs : ∀ a, |s a| ≤ |p a|)
    (hsp : ∀ a, |s a - p a| ≤ η ^ 2 * |p a| ^ 3 / 24) (a b : Fin 3) :
    |s a * s b - p a * p b| ≤ η ^ 2 * (∑ c, p c ^ 2) ^ 2 / 12 := by
  set P := ∑ c, p c ^ 2
  have hP : ∀ c, |p c| ^ 2 ≤ P := fun c ↦ by
    rw [sq_abs]
    exact Finset.single_le_sum (fun c _ ↦ sq_nonneg (p c)) (mem_univ c)
  have hxy : |p a| * |p b| ≤ P := by
    nlinarith [sq_nonneg (|p a| - |p b|), hP a, hP b]
  have hP0 : 0 ≤ P := (sq_nonneg _).trans (hP a)
  have h1 : |p a| * |p b| ^ 3 ≤ P ^ 2 := by
    calc |p a| * |p b| ^ 3 = (|p a| * |p b|) * |p b| ^ 2 := by ring
      _ ≤ P * P := mul_le_mul hxy (hP b) (sq_nonneg _) hP0
      _ = P ^ 2 := by ring
  have h2 : |p b| * |p a| ^ 3 ≤ P ^ 2 := by
    calc |p b| * |p a| ^ 3 = (|p a| * |p b|) * |p a| ^ 2 := by ring
      _ ≤ P * P := mul_le_mul hxy (hP a) (sq_nonneg _) hP0
      _ = P ^ 2 := by ring
  have e : s a * s b - p a * p b = s a * (s b - p b) + p b * (s a - p a) := by ring
  rw [e]
  calc |s a * (s b - p b) + p b * (s a - p a)| ≤ |s a| * |s b - p b| + |p b| * |s a - p a| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ |p a| * (η ^ 2 * |p b| ^ 3 / 24) + |p b| * (η ^ 2 * |p a| ^ 3 / 24) :=
        add_le_add (mul_le_mul (hs a) (hsp b) (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hsp a) (abs_nonneg _))
    _ = η ^ 2 / 24 * (|p a| * |p b| ^ 3 + |p b| * |p a| ^ 3) := by ring
    _ ≤ η ^ 2 / 24 * (P ^ 2 + P ^ 2) := by gcongr
    _ = η ^ 2 * P ^ 2 / 12 := by ring

theorem norm_sum_symbol_sub_sq_le {E : ℝ} {s p : Fin 3 → ℝ}
    (hm : ∀ a b, |s a * s b - p a * p b| ≤ E) (B : Fin 3 → ℂ) (c ν : Fin 3) :
    ‖∑ α ∈ univ.filter (· ≠ ν), ((s c * s α : ℝ) : ℂ) * B α -
        ∑ α ∈ univ.filter (· ≠ ν), ((p c * p α : ℝ) : ℂ) * B α‖ ^ 2 ≤
      2 * E ^ 2 * ∑ α ∈ univ.filter (· ≠ ν), ‖B α‖ ^ 2 := by
  have hE : 0 ≤ E := (abs_nonneg _).trans (hm 0 0)
  rw [← Finset.sum_sub_distrib]
  have h : ‖∑ α ∈ univ.filter (· ≠ ν),
      (((s c * s α : ℝ) : ℂ) * B α - ((p c * p α : ℝ) : ℂ) * B α)‖ ≤
      ∑ α ∈ univ.filter (· ≠ ν), E * ‖B α‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm c α) (norm_nonneg _)
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ.filter (· ≠ ν)) (f := fun α ↦ ‖B α‖)
  rw [card_filter_ne_fin_three] at hcs
  rw [← Finset.mul_sum] at h
  calc _ ≤ (E * ∑ α ∈ univ.filter (· ≠ ν), ‖B α‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = E ^ 2 * (∑ α ∈ univ.filter (· ≠ ν), ‖B α‖) ^ 2 := by ring
    _ ≤ E ^ 2 * ((2 : ℕ) * ∑ α ∈ univ.filter (· ≠ ν), ‖B α‖ ^ 2) := by gcongr
    _ = 2 * E ^ 2 * ∑ α ∈ univ.filter (· ≠ ν), ‖B α‖ ^ 2 := by push_cast; ring

theorem norm_formSymbol_sub_sq_le {E : ℝ} {s p : Fin 3 → ℝ}
    (hm : ∀ a b, |s a * s b - p a * p b| ≤ E) (B : Fin 3 → Fin 3 → ℂ) (μ ν : Fin 3) :
    ‖formSymbol s B μ ν - formSymbol p B μ ν‖ ^ 2 ≤
      4 * E ^ 2 * (∑ α ∈ univ.filter (· ≠ ν), ‖B α ν‖ ^ 2 +
        ∑ α ∈ univ.filter (· ≠ μ), ‖B α μ‖ ^ 2) := by
  have h₁ := norm_sum_symbol_sub_sq_le hm (fun α ↦ B α ν) μ ν
  have h₂ := norm_sum_symbol_sub_sq_le hm (fun α ↦ B α μ) ν μ
  set X := ∑ α ∈ univ.filter (· ≠ ν), ((s μ * s α : ℝ) : ℂ) * B α ν -
    ∑ α ∈ univ.filter (· ≠ ν), ((p μ * p α : ℝ) : ℂ) * B α ν
  set Y := ∑ α ∈ univ.filter (· ≠ μ), ((s ν * s α : ℝ) : ℂ) * B α μ -
    ∑ α ∈ univ.filter (· ≠ μ), ((p ν * p α : ℝ) : ℂ) * B α μ
  have e : formSymbol s B μ ν - formSymbol p B μ ν = X - Y := by
    simp only [formSymbol, X, Y]
    ring
  rw [e]
  have h := norm_sub_le X Y
  calc ‖X - Y‖ ^ 2 ≤ (‖X‖ + ‖Y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
    _ ≤ 2 * (2 * E ^ 2 * ∑ α ∈ univ.filter (· ≠ ν), ‖B α ν‖ ^ 2) +
        2 * (2 * E ^ 2 * ∑ α ∈ univ.filter (· ≠ μ), ‖B α μ‖ ^ 2) := by gcongr
    _ = _ := by ring

theorem sum_plaquetteDir {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 3 → M) :
    ∑ q : PlaquetteDir, F q.1.1 q.1.2 = F 0 1 + F 0 2 + F 1 2 := by
  rw [← Finset.sum_subtype ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) (by decide)
    (fun q ↦ F q.1 q.2)]
  simp [add_assoc]

/-- **The pointwise symbol estimate** of [RRM1] `eq:cells-test-error`: if `|s_a| ≤ |p_a|` and
`|s_a - p_a| ≤ η²|p_a|³/24`, then for an antisymmetric `B`, with `|p|² = ∑_c p_c²`,
`∑_{μ<ν} |formSymbol s B - formSymbol p B|² ≤ (η²/3)² |p|⁸ ∑_{μ<ν} |B_{μν}|²`. -/
theorem sum_norm_formSymbol_sub_sq_le {η : ℝ} {s p : Fin 3 → ℝ} (hs : ∀ a, |s a| ≤ |p a|)
    (hsp : ∀ a, |s a - p a| ≤ η ^ 2 * |p a| ^ 3 / 24) {B : Fin 3 → Fin 3 → ℂ}
    (hB : ∀ a b, B b a = -B a b) :
    ∑ q : PlaquetteDir, ‖formSymbol s B q.1.1 q.1.2 - formSymbol p B q.1.1 q.1.2‖ ^ 2 ≤
      (η ^ 2 / 3) ^ 2 * (∑ c, p c ^ 2) ^ 4 * ∑ q : PlaquetteDir, ‖B q.1.1 q.1.2‖ ^ 2 := by
  have hm := abs_mul_sub_mul_le hs hsp
  refine (Finset.sum_le_sum fun q _ ↦ norm_formSymbol_sub_sq_le hm B q.1.1 q.1.2).trans
    (le_of_eq ?_)
  have h10 : ‖B 1 0‖ = ‖B 0 1‖ := by rw [hB, norm_neg]
  have h20 : ‖B 2 0‖ = ‖B 0 2‖ := by rw [hB, norm_neg]
  have h21 : ‖B 2 1‖ = ‖B 1 2‖ := by rw [hB, norm_neg]
  have key : ∀ E : ℝ, ∑ q : PlaquetteDir, 4 * E ^ 2 *
      (∑ α ∈ univ.filter (· ≠ q.1.2), ‖B α q.1.2‖ ^ 2 +
        ∑ α ∈ univ.filter (· ≠ q.1.1), ‖B α q.1.1‖ ^ 2) =
      16 * E ^ 2 * ∑ q : PlaquetteDir, ‖B q.1.1 q.1.2‖ ^ 2 := fun E ↦ by
    rw [sum_plaquetteDir (fun μ ν ↦ 4 * E ^ 2 * (∑ α ∈ univ.filter (· ≠ ν), ‖B α ν‖ ^ 2 +
      ∑ α ∈ univ.filter (· ≠ μ), ‖B α μ‖ ^ 2)), sum_plaquetteDir (fun μ ν ↦ ‖B μ ν‖ ^ 2)]
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    simp only [ne_eq, Fin.reduceEq, not_false_eq_true, ite_true, not_true_eq_false, ite_false,
      h10, h20, h21]
    ring
  rw [key]
  ring

/-! ### The Sobolev estimate -/

/-- **The Sobolev approximation of the probe test form**, squared ([RRM1] `eq:cells-test-error`
with the constant `1/3` of its proof): for a smooth compactly supported antisymmetric two-form
`β`, every `η > 0` and every `s : ℝ`,
`∑_{μ<ν} ‖f^η_{μν} - f_{μν}‖²_{H^s} ≤ (η²/3)² ∑_{μ<ν} ‖β_{μν}‖²_{H^{s+4}}`. -/
theorem sum_sobolevNormSq_probeTest_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (hc : ∀ μ ν, HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    ∑ q : PlaquetteDir,
        sobolevNormSq s (probeTest η β q.1.1 q.1.2 - continuumTest β q.1.1 q.1.2) ≤
      (η ^ 2 / 3) ^ 2 * ∑ q : PlaquetteDir, sobolevNormSq (s + 4) (β q.1.1 q.1.2) := by
  have hβ' : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν) :=
    fun μ ν ↦ ⟨hβ μ ν, hc μ ν⟩
  have hP : ∀ μ ν, ContDiff ℝ ∞ (probeTest η β μ ν) ∧ HasCompactSupport (probeTest η β μ ν) :=
    contDiff_hasCompactSupport_formTest (contDiff_hasCompactSupport_centeredDiff η) hβ'
  have hC : ∀ μ ν,
      ContDiff ℝ ∞ (continuumTest β μ ν) ∧ HasCompactSupport (continuumTest β μ ν) :=
    contDiff_hasCompactSupport_formTest contDiff_hasCompactSupport_partialDeriv hβ'
  have hL : ∀ f : ProbeSpace → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f →
      Integrable (euclideanLift f) := fun f hf ↦
    integrable_euclideanLift (hf.1.continuous.integrable_of_hasCompactSupport hf.2)
  have hdiff : ∀ μ ν ξ, 𝓕 (euclideanLift (probeTest η β μ ν - continuumTest β μ ν)) ξ =
      formSymbol (fun a ↦ diffSymbol η a ξ) (fun a b ↦ 𝓕 (euclideanLift (β a b)) ξ) μ ν -
        formSymbol (fun a ↦ 2 * π * ξ a) (fun a b ↦ 𝓕 (euclideanLift (β a b)) ξ) μ ν := by
    intro μ ν ξ
    have e : euclideanLift (probeTest η β μ ν - continuumTest β μ ν) = fun x ↦
        euclideanLift (probeTest η β μ ν) x - euclideanLift (continuumTest β μ ν) x := by
      funext x
      simp [euclideanLift]
    rw [e, Real.fourier_fun_sub (hL _ (hP μ ν)) (hL _ (hC μ ν)), probeTest_eq_formTest,
      continuumTest_eq_formTest,
      fourier_formTest (m := diffSymbol η) (contDiff_hasCompactSupport_centeredDiff η)
        (fun μ g hg ξ ↦ fourier_euclideanLift_centeredDiff
          (hg.1.continuous.integrable_of_hasCompactSupport hg.2) η μ ξ) hβ',
      fourier_formTest (m := fun a ξ ↦ 2 * π * ξ a) contDiff_hasCompactSupport_partialDeriv
        (fun μ g hg ξ ↦ fourier_euclideanLift_partialDeriv hg.1 hg.2 μ ξ) hβ']
  have hpt : ∀ ξ, sobolevWeight s ξ * ∑ q : PlaquetteDir,
        ‖𝓕 (euclideanLift (probeTest η β q.1.1 q.1.2 - continuumTest β q.1.1 q.1.2)) ξ‖ ^ 2 ≤
      (η ^ 2 / 3) ^ 2 * (sobolevWeight (s + 4) ξ * ∑ q : PlaquetteDir,
        ‖𝓕 (euclideanLift (β q.1.1 q.1.2)) ξ‖ ^ 2) := by
    intro ξ
    simp only [hdiff]
    have h := sum_norm_formSymbol_sub_sq_le (η := η) (s := fun a ↦ diffSymbol η a ξ)
      (p := fun a ↦ 2 * π * ξ a) (fun a ↦ abs_diffSymbol_le hη a ξ)
      (fun a ↦ abs_diffSymbol_sub_le hη a ξ)
      (B := fun a b ↦ 𝓕 (euclideanLift (β a b)) ξ)
      (fun a b ↦ by simp only [hanti a b, euclideanLift_neg, Real.fourier_fun_neg])
    rw [sum_sq_two_pi_mul] at h
    have hX : 0 ≤ ‖(2 * π) • ξ‖ ^ 2 := by positivity
    have hX4 : (‖(2 * π) • ξ‖ ^ 2) ^ 4 ≤ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ 4 :=
      pow_le_pow_left₀ hX (by linarith) 4
    have hws : 0 ≤ sobolevWeight s ξ := Real.rpow_nonneg (by positivity) _
    have hS : 0 ≤ ∑ q : PlaquetteDir, ‖𝓕 (euclideanLift (β q.1.1 q.1.2)) ξ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [sobolevWeight_add_four]
    calc _ ≤ sobolevWeight s ξ * ((η ^ 2 / 3) ^ 2 * (‖(2 * π) • ξ‖ ^ 2) ^ 4 *
          ∑ q : PlaquetteDir, ‖𝓕 (euclideanLift (β q.1.1 q.1.2)) ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h hws
      _ ≤ sobolevWeight s ξ * ((η ^ 2 / 3) ^ 2 * (1 + ‖(2 * π) • ξ‖ ^ 2) ^ 4 *
          ∑ q : PlaquetteDir, ‖𝓕 (euclideanLift (β q.1.1 q.1.2)) ξ‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hint : ∀ (t : ℝ) (g : ProbeSpace → ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g →
      Integrable fun ξ ↦ sobolevWeight t ξ * ‖𝓕 (euclideanLift g) ξ‖ ^ 2 :=
    fun t g hg ↦ integrable_sobolevWeight_mul hg.1 hg.2 t
  have hD : ∀ q : PlaquetteDir,
      ContDiff ℝ ∞ (probeTest η β q.1.1 q.1.2 - continuumTest β q.1.1 q.1.2) ∧
        HasCompactSupport (probeTest η β q.1.1 q.1.2 - continuumTest β q.1.1 q.1.2) :=
    fun q ↦ ⟨(hP _ _).1.sub (hC _ _).1, (hP _ _).2.sub (hC _ _).2⟩
  simp only [sobolevNormSq]
  rw [← integral_finsetSum _ fun q _ ↦ hint s _ (hD q),
    ← integral_finsetSum _ fun q _ ↦ hint (s + 4) _ (hβ' _ _), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun q _ ↦ hint s _ (hD q))
    ((integrable_finsetSum _ fun q _ ↦ hint (s + 4) _ (hβ' _ _)).const_mul _) fun ξ ↦ ?_
  simp only [← Finset.mul_sum]
  exact hpt ξ

/-- **The Sobolev approximation of the probe test form** ([RRM1] `eq:cells-test-error`): for a
smooth compactly supported antisymmetric two-form `β`, every `η > 0` and every `s : ℝ`,
`‖f^η - f‖_{H^s} ≤ η² ‖β‖_{H^{s+4}}`, with `‖γ‖²_{H^t} = ∑_{μ<ν} ‖γ_{μν}‖²_{H^t}`. -/
theorem sqrt_sum_sobolevNormSq_probeTest_sub_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) (hc : ∀ μ ν, HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    √(∑ q : PlaquetteDir,
        sobolevNormSq s (probeTest η β q.1.1 q.1.2 - continuumTest β q.1.1 q.1.2)) ≤
      η ^ 2 * √(∑ q : PlaquetteDir, sobolevNormSq (s + 4) (β q.1.1 q.1.2)) := by
  have h := sum_sobolevNormSq_probeTest_sub_le hβ hc hanti hη s
  have hR := Real.sqrt_nonneg (∑ q : PlaquetteDir, sobolevNormSq (s + 4) (β q.1.1 q.1.2))
  calc _ ≤ √((η ^ 2 / 3) ^ 2 * ∑ q : PlaquetteDir, sobolevNormSq (s + 4) (β q.1.1 q.1.2)) :=
        Real.sqrt_le_sqrt h
    _ = η ^ 2 / 3 * √(∑ q : PlaquetteDir, sobolevNormSq (s + 4) (β q.1.1 q.1.2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ η ^ 2 * √(∑ q : PlaquetteDir, sobolevNormSq (s + 4) (β q.1.1 q.1.2)) := by
        gcongr
        linarith [sq_nonneg η]

/-! ### The variance limit -/

/-- **The variance of the probe approaches the continuum norm** ([RRM1]
`eq:cells-variance-limit`): if `β` is smooth, antisymmetric, supported in the cube
`‖y - z‖ ≤ r`, with third partial derivatives bounded by `K`, then for `0 < η ≤ 1`,
`|√v_η - ‖f‖₂| ≤ 21 η K (2r + 4)^{3/2} + η² ‖β‖_{H⁴}`, with `‖f‖₂² = ∑_{μ<ν} ∫ f_{μν}²` and
`‖β‖²_{H⁴} = ∑_{μ<ν} ‖β_{μν}‖²_{H⁴}`. -/
theorem abs_sqrt_latticeVariance_sub_sqrt_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {K : ℝ}
    (hK : ∀ a b i μ ν y, |partialDeriv a (partialDeriv b (partialDeriv i (β μ ν))) y| ≤ K)
    {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    |√(latticeVariance η β) - √(∑ q : PlaquetteDir, ∫ y, continuumTest β q.1.1 q.1.2 y ^ 2)| ≤
      21 * η * K * (2 * r + 4) ^ (3 / 2 : ℝ) +
        η ^ 2 * √(∑ q : PlaquetteDir, sobolevNormSq 4 (β q.1.1 q.1.2)) := by
  have hc : ∀ μ ν, HasCompactSupport (β μ ν) :=
    fun μ ν ↦ hasCompactSupport_of_norm_sub_le (hsupp μ ν)
  have hβ' : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν) :=
    fun μ ν ↦ ⟨hβ μ ν, hc μ ν⟩
  have hP : ∀ μ ν, ContDiff ℝ ∞ (probeTest η β μ ν) ∧ HasCompactSupport (probeTest η β μ ν) :=
    contDiff_hasCompactSupport_formTest (contDiff_hasCompactSupport_centeredDiff η) hβ'
  have hC : ∀ μ ν,
      ContDiff ℝ ∞ (continuumTest β μ ν) ∧ HasCompactSupport (continuumTest β μ ν) :=
    contDiff_hasCompactSupport_formTest contDiff_hasCompactSupport_partialDeriv hβ'
  have h₁ := abs_sqrt_latticeVariance_sub_le hβ hK hr hsupp hη hη1
  have h₂ := sqrt_sum_sobolevNormSq_probeTest_sub_le hβ hc hanti hη 0
  rw [zero_add] at h₂
  have hsq : ∀ f : ProbeSpace → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f →
      Integrable fun y ↦ f y ^ 2 := by
    intro f hf
    have hc₂ : HasCompactSupport fun y ↦ f y ^ 2 :=
      hf.2.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero)
    exact (hf.1.continuous.pow 2).integrable_of_hasCompactSupport hc₂
  have hmul : ∀ f f' : ProbeSpace → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f →
      ContDiff ℝ ∞ f' → Integrable fun y ↦ f y * f' y := by
    intro f f' hf hf'
    have hc₂ : HasCompactSupport fun y ↦ f y * f' y := hf.2.mul_right
    exact (hf.1.continuous.mul hf'.continuous).integrable_of_hasCompactSupport hc₂
  have h₃ : |√(testNormSq η β) -
      √(∑ q : PlaquetteDir, ∫ y, continuumTest β q.1.1 q.1.2 y ^ 2)| ≤
      √(∑ q : PlaquetteDir,
        sobolevNormSq 0 (probeTest η β q.1.1 q.1.2 - continuumTest β q.1.1 q.1.2)) := by
    have hA : testNormSq η β =
        ∑ q : PlaquetteDir, √(∫ y, probeTest η β q.1.1 q.1.2 y ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun q _ ↦ (Real.sq_sqrt (integral_nonneg fun y ↦ sq_nonneg _)).symm
    have hB : ∑ q : PlaquetteDir, ∫ y, continuumTest β q.1.1 q.1.2 y ^ 2 =
        ∑ q : PlaquetteDir, √(∫ y, continuumTest β q.1.1 q.1.2 y ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun q _ ↦ (Real.sq_sqrt (integral_nonneg fun y ↦ sq_nonneg _)).symm
    have hD : ∑ q : PlaquetteDir,
        sobolevNormSq 0 (probeTest η β q.1.1 q.1.2 - continuumTest β q.1.1 q.1.2) =
        ∑ q : PlaquetteDir,
          √(∫ y, (probeTest η β q.1.1 q.1.2 y - continuumTest β q.1.1 q.1.2 y) ^ 2) ^ 2 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [sobolevNormSq_zero (g := probeTest η β q.1.1 q.1.2 - continuumTest β q.1.1 q.1.2)
        (((hP _ _).1.sub (hC _ _).1).continuous.integrable_of_hasCompactSupport
          ((hP _ _).2.sub (hC _ _).2)),
        Real.sq_sqrt (integral_nonneg fun y ↦ sq_nonneg _)]
      rfl
    rw [hA, hB, hD]
    exact Real.abs_sqrt_sum_sq_sub_le _ _ _ fun q ↦ abs_sqrt_integral_sq_sub_le
      (hsq _ (hP _ _)) (hsq _ (hC _ _)) (hmul _ _ (hP _ _) (hC _ _).1)
  calc _ ≤ |√(latticeVariance η β) - √(testNormSq η β)| + |√(testNormSq η β) -
        √(∑ q : PlaquetteDir, ∫ y, continuumTest β q.1.1 q.1.2 y ^ 2)| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h₁ (h₃.trans h₂)

end AbelianGauge
