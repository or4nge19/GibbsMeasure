/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Fourier transform on `V → E`: homogeneity and dilations

* `Real.instFourierSMul`, `Real.instFourierInvSMul`: `𝓕 (c • f) = c • 𝓕 f` and
  `𝓕⁻ (c • f) = c • 𝓕⁻ f` for `c : ℂ` and every `f : V → E` (no integrability needed).
* `Real.fourier_comp_inv_smul_of_pos`: `𝓕 (f(ℓ⁻¹ ·)) κ = ℓ^d 𝓕 f (ℓ κ)` for `ℓ > 0`.
* `Real.fourier_fun_sub`, `Real.fourier_fun_neg`, `Real.fourier_fun_sum`: linearity on integrable
  functions; `Real.fourier_comp_add_right`: `𝓕 (f(· + v₀)) w = 𝐞 ⟪v₀, w⟫ 𝓕 f w`;
  `Real.fourierChar_sub_fourierChar_neg`: `𝐞 t - 𝐞 (-t) = 2i sin (2πt)` (the symbol of a centred
  difference).

## Searches

Mathlib `d13f23b7` has `FourierSMul` instances for `𝓢(V, E)`, `𝓢'(E, F)` and `L²`, and
`VectorFourier.fourierIntegral_const_smul`, but no `FourierSMul` instance on `V → E`; it has
`Real.fourier_comp_linearIsometry` but no dilation formula. The carrier has the general
`Real.fourier_comp_continuousLinearEquiv` (`PoissonSummation/Lattice`), stated with `|det A|⁻¹`
and an adjoint; the dilation form here is the one used for scaling. Mathlib has
`VectorFourier.fourierIntegral_comp_add_right` and `fourierIntegral_add` for `VectorFourier`, no
`Real.fourier` subtraction, finite sum or translation lemma on `V → E`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped FourierTransform InnerProductSpace

namespace Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

instance instFourierSMul : FourierSMul ℂ (V → E) (V → E) where
  fourier_smul r f := VectorFourier.fourierIntegral_const_smul _ _ _ f r

instance instFourierInvSMul : FourierInvSMul ℂ (V → E) (V → E) where
  fourierInv_smul r f := VectorFourier.fourierIntegral_const_smul _ _ _ f r

/-- **The Fourier transform of a dilation**: `𝓕 (f(ℓ⁻¹ ·)) κ = ℓ^d 𝓕 f (ℓ κ)` for `ℓ > 0`. -/
theorem fourier_comp_inv_smul_of_pos (f : V → E) {ℓ : ℝ} (hℓ : 0 < ℓ) (κ : V) :
    𝓕 (fun x ↦ f (ℓ⁻¹ • x)) κ = (ℓ ^ Module.finrank ℝ V) • 𝓕 f (ℓ • κ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun y ↦ 𝐞 (-⟪ℓ • y, κ⟫_ℝ) • f y) ℓ⁻¹
  simp only [smul_smul, mul_inv_cancel₀ hℓ.ne', one_smul] at h
  rw [h, inv_pow, inv_inv, abs_of_pos (by positivity)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [real_inner_smul_left, real_inner_smul_right]

end Real

open scoped RealInnerProductSpace Real

/-! ### Linearity and translation of the Fourier transform on `V → E` -/

namespace Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem fourier_fun_sub {f g : V → E} (hf : Integrable f) (hg : Integrable g) (w : V) :
    𝓕 (fun v ↦ f v - g v) w = 𝓕 f w - 𝓕 g w := by
  simp only [fourier_eq, smul_sub]
  exact integral_sub ((fourierIntegral_convergent_iff w).2 hf)
    ((fourierIntegral_convergent_iff w).2 hg)

theorem fourier_fun_neg (f : V → E) (w : V) : 𝓕 (fun v ↦ -f v) w = -𝓕 f w := by
  simp only [fourier_eq, smul_neg, integral_neg]

theorem fourier_fun_sum {ι : Type*} (s : Finset ι) {f : ι → V → E}
    (hf : ∀ i ∈ s, Integrable (f i)) (w : V) :
    𝓕 (fun v ↦ ∑ i ∈ s, f i v) w = ∑ i ∈ s, 𝓕 (f i) w := by
  simp only [fourier_eq, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi ↦ (fourierIntegral_convergent_iff w).2 (hf i hi)

/-- **The Fourier transform of a translate**: `𝓕 (f(· + v₀)) w = 𝐞 ⟪v₀, w⟫ 𝓕 f w`. -/
theorem fourier_comp_add_right (f : V → E) (v₀ w : V) :
    𝓕 (fun v ↦ f (v + v₀)) w = 𝐞 ⟪v₀, w⟫ • 𝓕 f w :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ V) f v₀) w

theorem fourierChar_sub_fourierChar_neg (t : ℝ) :
    ((𝐞 t : ℂ) - 𝐞 (-t)) = Complex.I * (2 * Real.sin (2 * π * t)) := by
  rw [fourierChar_apply, fourierChar_apply, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  simp only [mul_neg, Complex.cos_neg, Complex.sin_neg]
  ring

end Real
