/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracWard
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.YukawaGradient
public import GibbsMeasure.Mathlib.Analysis.Fourier.MultiplierConvolution

/-!
# The kernel of the Dirac resolvent

For a Clifford family `γ` and `M > 0`, the **Dirac–Yukawa kernel**

  `S_M(x) = M Y(x) - γ·∇Y(x)` (`ContinuousLinearMap.diracKernel`),

`Y = yukawa M`, `∇Y = yukawaGrad M`, is integrable in three dimensions
(`ContinuousLinearMap.IsCliffordFamily.integrable_diracKernel`) with Fourier transform the Dirac
symbol `(M - 2πi γ·ξ) / (M² + 4π² ‖ξ‖²)` (`ContinuousLinearMap.fourier_diracKernel`), from
`fourier_yukawa` and `fourier_inner_yukawaGrad`. Hence the Dirac resolvent `S_M = (M + γ·∂)⁻¹`
acts on Schwartz functions as convolution with `S_M`
(`MeasureTheory.Lp.inner_toLp_diracResolvent_toLp`), and translated momentum pairings are
kernel integrals (`MeasureTheory.Lp.integral_fourierChar_inner_diracSymbol_eq`).

With `‖γ·v‖ ≤ ‖v‖` (`ContinuousLinearMap.IsCliffordFamily.norm_cliffordDot_le` of `DiracWard`),
`‖S_M(x)‖ ≤ (2M + ‖x‖⁻¹) Y(x)` (`ContinuousLinearMap.IsCliffordFamily.norm_diracKernel_le`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §4: `S_{m̄}(x) = (m̄ - γ·∂) Y_{m̄}(x)`, "the derivative has no point
  mass".
-/

@[expose] public section

open MeasureTheory Real Module
open scoped FourierTransform RealInnerProductSpace ComplexInnerProductSpace SchwartzMap

noncomputable section

namespace ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin d → F →L[ℂ] F}

/-- **The Dirac–Yukawa kernel** `S_M(x) = M Y(x) - γ·∇Y(x)`. -/
def diracKernel (γ : Fin d → F →L[ℂ] F) (M : ℝ) (x : EuclideanSpace ℝ (Fin d)) : F →L[ℂ] F :=
  ((M * yukawa M x : ℝ) : ℂ) • 1 - cliffordDot γ (yukawaGrad M x)

/-- `‖S_M(x)‖ ≤ M Y(x) + ‖∇Y(x)‖ = (2M + ‖x‖⁻¹) Y(x)`. -/
theorem IsCliffordFamily.norm_diracKernel_le (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖diracKernel γ M x‖ ≤ (2 * M + ‖x‖⁻¹) * yukawa M x := by
  have hY : 0 ≤ yukawa M x := by unfold yukawa; have := pi_pos; positivity
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖((M * yukawa M x : ℝ) : ℂ) • (1 : F →L[ℂ] F)‖ ≤ M * yukawa M x := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) norm_id_le
  have h2 := (hγ.norm_cliffordDot_le (yukawaGrad M x)).trans_eq (norm_yukawaGrad_eq_mul hM x)
  nlinarith

theorem stronglyMeasurable_diracKernel (γ : Fin d → F →L[ℂ] F) (M : ℝ) :
    StronglyMeasurable (diracKernel γ M) := by
  unfold diracKernel
  have h1 := measurable_yukawa (V := EuclideanSpace ℝ (Fin d)) M
  have h2 := (continuous_cliffordDot γ).comp_stronglyMeasurable
    (measurable_yukawaGrad (V := EuclideanSpace ℝ (Fin d)) M).stronglyMeasurable
  exact ((Complex.measurable_ofReal.comp (measurable_const.mul h1)).stronglyMeasurable.smul_const
    _).sub h2

section ThreeDimensional

variable {γ : Fin 3 → F →L[ℂ] F}

/-- **The Dirac–Yukawa kernel is integrable** in three dimensions. -/
theorem IsCliffordFamily.integrable_diracKernel (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) : Integrable (diracKernel γ M) := by
  have hV : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hY := integrable_yukawa hV hM
  have hG := integrable_yukawaGrad hV hM
  refine ((hY.const_mul M).add hG.norm).mono'
    (stronglyMeasurable_diracKernel γ M).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hY0 : 0 ≤ yukawa M x := by unfold yukawa; have := pi_pos; positivity
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖((M * yukawa M x : ℝ) : ℂ) • (1 : F →L[ℂ] F)‖ ≤ M * yukawa M x := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) norm_id_le
  have h2 := hγ.norm_cliffordDot_le (yukawaGrad M x)
  simp only [Pi.add_apply]
  linarith

/-- **The Fourier transform of the Dirac–Yukawa kernel is the Dirac symbol**:
`𝓕 S_M ξ = (M - 2πi γ·ξ) / (M² + 4π² ‖ξ‖²)`. -/
theorem fourier_diracKernel {M : ℝ} (hM : 0 < M) (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (diracKernel γ M) ξ = diracSymbol γ M ξ := by
  have hV : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hY := integrable_yukawa hV hM
  have hG := integrable_yukawaGrad hV hM
  set e : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ ((Real.fourierChar (-⟪x, ξ⟫) : Circle) : ℂ)
  have hcomp (μ : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
      (yukawaGrad M x) μ = ⟪yukawaGrad M x, EuclideanSpace.single μ 1⟫ := by
    rw [EuclideanSpace.inner_single_right]
    simp
  -- the scalar integrands
  have hYi : Integrable fun x ↦ e x * ((M * yukawa M x : ℝ) : ℂ) := by
    have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((M * yukawa M x : ℝ) : ℂ)) :=
      (hY.const_mul M).ofReal
    have := (Real.fourierIntegral_convergent_iff ξ).2 h0
    simpa [Circle.smul_def, e] using this
  have hGi (μ : Fin 3) : Integrable fun x ↦ e x * ((yukawaGrad M x μ : ℝ) : ℂ) := by
    have h0 : Integrable fun x : EuclideanSpace ℝ (Fin 3) ↦
        ((⟪yukawaGrad M x, EuclideanSpace.single μ 1⟫ : ℝ) : ℂ) :=
      (hG.inner_const (EuclideanSpace.single μ (1 : ℝ))).ofReal
    have := (Real.fourierIntegral_convergent_iff ξ).2 h0
    simpa [Circle.smul_def, e, hcomp] using this
  have hFY : ∫ x, e x * ((M * yukawa M x : ℝ) : ℂ) =
      (M : ℂ) * ((M ^ 2 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) := by
    have h := fourier_yukawa hV hM ξ
    rw [Real.fourier_eq] at h
    rw [← h, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [e, Circle.smul_def, smul_eq_mul]
    push_cast
    ring
  have hFG (μ : Fin 3) : ∫ x, e x * ((yukawaGrad M x μ : ℝ) : ℂ) =
      (2 * π * Complex.I * ξ μ) * ((M ^ 2 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) := by
    have h := fourier_inner_yukawaGrad hV hM (EuclideanSpace.single μ 1) ξ
    rw [fourier_yukawa hV hM, Real.fourier_eq, EuclideanSpace.inner_single_right] at h
    simp only [one_mul, conj_trivial] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [e, Circle.smul_def, smul_eq_mul, hcomp]
  -- linearity of the operator-valued integral
  have hsplit : ∀ x, ((Real.fourierChar (-⟪x, ξ⟫) : Circle) : ℂ) • diracKernel γ M x =
      (e x * ((M * yukawa M x : ℝ) : ℂ)) • (1 : F →L[ℂ] F) -
        ∑ μ, (e x * ((yukawaGrad M x μ : ℝ) : ℂ)) • γ μ := by
    intro x
    simp only [diracKernel, cliffordDot, smul_sub, Finset.smul_sum, smul_smul, e]
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, hsplit]
  rw [integral_sub (hYi.smul_const _) (integrable_finsetSum _ fun μ _ ↦ (hGi μ).smul_const _),
    integral_smul_const, integral_finsetSum _ fun μ _ ↦ (hGi μ).smul_const _, hFY]
  simp_rw [integral_smul_const, hFG]
  rw [diracSymbol, cliffordDot]
  simp only [smul_sub, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    ring

end ThreeDimensional

end ContinuousLinearMap

namespace MeasureTheory.Lp

open ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin 3 → F →L[ℂ] F}

/-- **The Dirac resolvent on Schwartz functions is convolution with the Dirac–Yukawa kernel**:
`⟪φ, S_M ψ⟫ = ∫ x, ⟪φ x, ∫ y, S_M(x - y) ψ y⟫`. -/
theorem inner_toLp_diracResolvent_toLp (hγ : IsCliffordFamily γ) {M : ℝ} (hM : 0 < M)
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), F)) :
    ⟪φ.toLp 2, diracResolvent hγ hM (ψ.toLp 2)⟫ =
      ∫ x, ⟪φ x, ∫ y, diracKernel γ M (x - y) (ψ y)⟫ :=
  inner_toLp_fourierMultiplier_toLp_of_fourier_eq (diracSymbolBCF hγ hM)
    (hγ.integrable_diracKernel hM) (fun ξ ↦ fourier_diracKernel hM ξ) φ ψ

/-- **Translated momentum pairings with the Dirac symbol** are kernel integrals:
`∫ ξ, 𝐞 (-⟪ξ, w⟫) ⟪𝓕 φ ξ, s(ξ) 𝓕 ψ ξ⟫ = ∫ x, ⟪φ x, ∫ y, S_M(x - w - y) ψ y⟫`. -/
theorem integral_fourierChar_inner_diracSymbol_eq (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : 0 < M) (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), F)) (w : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, ((Real.fourierChar (-⟪ξ, w⟫) : Circle) : ℂ) * ⟪𝓕 φ ξ, diracSymbol γ M ξ (𝓕 ψ ξ)⟫ =
      ∫ x, ⟪φ x, ∫ y, diracKernel γ M (x - w - y) (ψ y)⟫ := by
  have h := integral_fourierChar_inner_eq_of_fourier_eq (hγ.integrable_diracKernel hM) φ ψ w
  simp_rw [fourier_diracKernel hM] at h
  exact h

end MeasureTheory.Lp
