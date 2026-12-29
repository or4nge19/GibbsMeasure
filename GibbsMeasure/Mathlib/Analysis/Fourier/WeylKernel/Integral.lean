/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MultiplierConvolutionL2
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel

/-!
# The regularized Weyl kernel on all of L²

The heat sandwich of a normal-form term acts by its existing `regularizedKernel`
on every L² vector. Integrability of the Gaussian convolution kernel and Young's
inequality extend the Schwartz pairing formula without a global Hilbert–Schmidt
assumption.
-/

@[expose] public section

noncomputable section

open MeasureTheory BoundedContinuousFunction FourierTransform Complex EuclideanSpace Matrix
open scoped RealInnerProductSpace Real

namespace MeasureTheory.Lp

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The regularized normal-form kernel acts on every L² input, almost everywhere. -/
theorem coeFn_heat_mul_weyl_mul_heat {s : ℝ} (hs : 0 < s) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι)
    (Υ : F →L[ℂ] F) (u : EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F))
    (hu : ∀ ξ, u ξ = (c * scaledGaussian Q lam ξ) • Υ)
    (ψ : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    fourierMultiplierStarAlgHom F (heatSymbol F s hs.le)
      (weyl F δ
        (fourierMultiplierStarAlgHom F u (fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) ψ)))
        =ᵐ[volume]
        fun x ↦ ∫ y, regularizedKernel s Q lam c δ Υ x y (ψ y) := by
  let B : Matrix ι ι ℝ := (2 * s) • 1 + Q
  let L : ι → ℂ := lam - (2 * s : ℂ) • (ofReal ∘ δ.ofLp)
  let e : ℂ := c * ((Real.exp (-s * ‖δ‖ ^ 2) : ℝ) : ℂ)
  have hB : B.PosDef := (PosDef.one.smul (by positivity)).add_posSemidef hQ
  let K : EuclideanSpace ℝ ι → F →L[ℂ] F :=
    fun x ↦ (e * gaussianKernel B L x.ofLp) • Υ
  have hK : Integrable K := ((integrable_gaussianKernel hB L).const_mul e).smul_const Υ
  let g := (heatSymbol F s hs.le).compContinuous
    (ContinuousMap.addRight ((2 * π)⁻¹ • δ)) * u * heatSymbol F s hs.le
  have hgξ : ∀ ξ, g ξ = (e * scaledGaussian B L ξ) • Υ :=
    heatSymbol_compContinuous_mul_mul_heatSymbol_apply hs.le Q lam c δ Υ hu
  have hg : ∀ ξ, 𝓕 K ξ = g ξ := by
    intro ξ
    calc
      𝓕 K ξ = (e * 𝓕 (fun x : EuclideanSpace ℝ ι ↦ gaussianKernel B L x.ofLp) ξ) • Υ := by
        rw [Real.fourier_eq, Real.fourier_eq]
        simp_rw [Circle.smul_def]
        rw [← integral_const_mul, ← integral_smul_const]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [K, smul_smul, smul_eq_mul]
        congr 1
        ring
      _ = g ξ := by rw [fourier_gaussianKernel hB L]; exact (hgξ ξ).symm
  have hop : fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) *
      (weyl F δ * fourierMultiplierStarAlgHom F u) *
        fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) =
      weyl F δ * fourierMultiplierStarAlgHom F g :=
    fourierMultiplier_mul_mulL_charField_mul _ _ _
  have hopψ := DFunLike.congr_fun hop ψ
  change fourierMultiplierStarAlgHom F (heatSymbol F s hs.le)
    (weyl F δ
      (fourierMultiplierStarAlgHom F u (fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) ψ))) =
      weyl F δ (fourierMultiplierStarAlgHom F g ψ) at hopψ
  rw [hopψ]
  filter_upwards [coeFn_weyl δ (fourierMultiplierStarAlgHom F g ψ),
    coeFn_fourierMultiplier_of_fourier_eq g hK hg ψ] with x hx hconv
  change (weyl F δ (fourierMultiplierStarAlgHom F g ψ)) x = _
  rw [hx, hconv, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [K, e, B, L, regularizedKernel, _root_.smul_apply, smul_smul]
  congr 1
  ring

/-- The kernel integral of a regularized term exists for almost every output argument. -/
theorem ae_integrable_regularizedKernel_apply {s : ℝ} (hs : 0 < s) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι)
    (Υ : F →L[ℂ] F) (ψ : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ∀ᵐ x ∂volume, Integrable fun y ↦ regularizedKernel s Q lam c δ Υ x y (ψ y) := by
  have hK := ((integrable_regularizedDensity hs hQ lam c δ).comp_neg).smul_const Υ
  filter_upwards [(Lp.memLp ψ).ae_convolutionExistsAt (ContinuousLinearMap.apply ℂ F) hK]
    with x hx
  refine (Integrable.smul (cexp ((⟪δ, x⟫ : ℂ) * I)) hx).congr
    (ae_of_all _ fun y ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, Pi.smul_apply, smul_smul,
    regularizedKernel_eq, neg_sub]

/-- The heat sandwich of a finite normal form has the sum of its regularized kernels,
on every L² vector. -/
theorem coeFn_heat_mul_sum_mul_heat {κ : Type*} [Fintype κ] {s : ℝ} (hs : 0 < s)
    {Q : κ → Matrix ι ι ℝ} (hQ : ∀ j, (Q j).PosSemidef) (lam : κ → ι → ℂ)
    (c : κ → ℂ) (δ : κ → EuclideanSpace ℝ ι) (Υ : κ → F →L[ℂ] F)
    (u : κ → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F))
    (hu : ∀ j ξ, u j ξ = (c j * scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (ψ : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    fourierMultiplierStarAlgHom F (heatSymbol F s hs.le)
      (∑ j, weyl F (δ j) (fourierMultiplierStarAlgHom F (u j)
        (fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) ψ))) =ᵐ[volume]
      fun x ↦ ∫ y, (∑ j, regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j) x y) (ψ y) := by
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j ↦ fourierMultiplierStarAlgHom F (heatSymbol F s hs.le)
        (weyl F (δ j) (fourierMultiplierStarAlgHom F (u j)
          (fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) ψ)))),
    ae_all_iff.2 (fun j ↦ coeFn_heat_mul_weyl_mul_heat hs (hQ j) (lam j) (c j)
      (δ j) (Υ j) (u j) (hu j) ψ),
    ae_all_iff.2 (fun j ↦ ae_integrable_regularizedKernel_apply hs (hQ j)
      (lam j) (c j) (δ j) (Υ j) ψ)] with x hx hker hint
  rw [hx]
  simp_rw [hker]
  rw [← integral_finsetSum _ (fun j _ ↦ hint j)]
  simp only [_root_.sum_apply]

end MeasureTheory.Lp
