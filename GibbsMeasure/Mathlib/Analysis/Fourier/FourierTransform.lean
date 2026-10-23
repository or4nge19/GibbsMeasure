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
* `Real.fourier_comp_inv_smul`: `𝓕 (f(ℓ⁻¹ ·)) κ = ℓ^d 𝓕 f (ℓ κ)` for `ℓ > 0`.

## Searches

Mathlib `d13f23b7` has `FourierSMul` instances for `𝓢(V, E)`, `𝓢'(E, F)` and `L²`, and
`VectorFourier.fourierIntegral_const_smul`, but no `FourierSMul` instance on `V → E`; it has
`Real.fourier_comp_linearIsometry` but no dilation formula. The carrier has the general
`Real.fourier_comp_continuousLinearEquiv` (`PoissonSummation/Lattice`), stated with `|det A|⁻¹`
and an adjoint; the dilation form here is the one used for scaling.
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
theorem fourier_comp_inv_smul (f : V → E) {ℓ : ℝ} (hℓ : 0 < ℓ) (κ : V) :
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
