/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Convolution.Young
public import GibbsMeasure.Mathlib.Analysis.Fourier.MultiplierConvolution

/-!
# Integrable convolution kernels on all of L²

The Fourier multiplier of the transform of an integrable operator-valued kernel
equals the existing convolution operator. Its integral formula holds for every L²
vector, by Young's inequality and density of Schwartz functions.
-/

@[expose] public section

noncomputable section

open MeasureTheory BoundedContinuousFunction FourierTransform SchwartzMap
open scoped ENNReal Convolution InnerProductSpace

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The multiplier of the Fourier transform of an integrable kernel is the
convolution operator on the whole L² space. -/
theorem fourierMultiplier_eq_convolutionL (g : V →ᵇ (F →L[ℂ] F))
    {K : V → F →L[ℂ] F} (hK : Integrable K) (hg : ∀ ξ, 𝓕 K ξ = g ξ) :
    fourierMultiplierStarAlgHom F g = convolutionL (ContinuousLinearMap.apply ℂ F) K hK := by
  apply ext_toLp
  intro ψ
  let v : Lp F 2 (volume : Measure V) := fourierMultiplierStarAlgHom F g (ψ.toLp 2 volume)
  let w : Lp F 2 (volume : Measure V) :=
    convolutionL (ContinuousLinearMap.apply ℂ F) K hK (ψ.toLp 2 volume)
  have htest (φ : 𝓢(V, F)) :
      ⟪φ.toLp 2 volume, v⟫_ℂ = ⟪φ.toLp 2 volume, w⟫_ℂ := by
    change ⟪φ.toLp 2, fourierMultiplierStarAlgHom F g (ψ.toLp 2)⟫_ℂ =
      ⟪φ.toLp 2, convolutionL (ContinuousLinearMap.apply ℂ F) K hK (ψ.toLp 2)⟫_ℂ
    rw [inner_toLp_fourierMultiplier_toLp_of_fourier_eq g hK hg, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2,
      coeFn_convolutionL (ContinuousLinearMap.apply ℂ F) K hK (ψ.toLp 2)] with x hx hconv
    rw [hx, hconv]
    simp only [convolution_def, ContinuousLinearMap.apply_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2] with y hy
    rw [hy]
  change v = w
  apply ext_inner_left ℂ
  intro u
  have he : (fun u : Lp F 2 (volume : Measure V) ↦ ⟪u, v⟫_ℂ) = fun u ↦ ⟪u, w⟫_ℂ :=
    (SchwartzMap.denseRange_toLpCLM (E := V) (F := F) (p := 2)
      ENNReal.ofNat_ne_top).equalizer (by fun_prop) (by fun_prop) (by
        funext φ
        exact htest φ)
  exact congrFun he u

/-- The integral formula of a multiplier with an integrable convolution kernel,
for every L² input vector. -/
theorem coeFn_fourierMultiplier_of_fourier_eq (g : V →ᵇ (F →L[ℂ] F))
    {K : V → F →L[ℂ] F} (hK : Integrable K) (hg : ∀ ξ, 𝓕 K ξ = g ξ)
    (ψ : Lp F 2 (volume : Measure V)) :
    fourierMultiplierStarAlgHom F g ψ =ᵐ[volume] fun x ↦ ∫ y, K (x - y) (ψ y) := by
  rw [fourierMultiplier_eq_convolutionL g hK hg]
  filter_upwards [coeFn_convolutionL (ContinuousLinearMap.apply ℂ F) K hK ψ] with x hx
  simpa only [convolution_def, ContinuousLinearMap.apply_apply] using hx

end MeasureTheory.Lp
