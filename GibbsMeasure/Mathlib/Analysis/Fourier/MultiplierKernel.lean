/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.LpSpace

/-!
# The kernel of an integrable Fourier multiplier

Let `g : V →ᵇ (F →L[ℂ] F)` be a bounded continuous operator field which is integrable on `V`. Its
Fourier multiplier `𝓕⁻ ∘ M_g ∘ 𝓕` on `L²(V; F)` is the integral operator with the convolution
kernel `(x, y) ↦ (𝓕⁻ g)(x - y)`, tested against Schwartz functions
(`MeasureTheory.Lp.inner_toLp_fourierMultiplier_toLp`):

  `⟪φ, 𝓕⁻ M_g 𝓕 ψ⟫ = ∫ x, ⟪φ x, ∫ y, (𝓕⁻ g)(x - y) (ψ y)⟫`.

The proof is the self-adjointness of the Fourier integral against a sesquilinear pairing
(`VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip`) and Fubini in the frequency and the
second variable.

In [LP1, §7.2] the multiplier is the heat sandwich `e^{-s|ξ + δ|²} Υ(ξ) e^{-s|ξ|²}` of a
normal-form term, whose continuous kernel `k_X^{(s)}` is inserted, and `𝓕⁻ g` is the Gaussian
kernel of [LP1, eq:diag-regularized-kernel] (`Matrix.gaussianKernel`). `fourierInv_star_apply`
gives the kernel of the adjoint, `k_{X*}(A', A) = k_X(A, A')*`, used for
[LP1, eq:diag-insertion-reflection].
-/

@[expose] public section

open MeasureTheory BoundedContinuousFunction FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace ComplexInnerProductSpace

noncomputable section

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The inverse Fourier integral of `g` applied to `𝓕 ψ`, as a convolution:
`∫ ξ, 𝐞 ⟪ξ, x⟫ g ξ (𝓕 ψ ξ) = ∫ y, (𝓕⁻ g)(x - y) (ψ y)`. -/
theorem integral_fourierChar_apply_fourier_eq {g : V → F →L[ℂ] F} (hgc : Continuous g)
    (hg : Integrable g) (ψ : 𝓢(V, F)) (x : V) :
    ∫ ξ, ((Real.fourierChar ⟪ξ, x⟫ : Circle) : ℂ) • g ξ (𝓕 ψ ξ) =
      ∫ y, 𝓕⁻ g (x - y) (ψ y) := by
  -- the double integrand
  set Φ : V → V → F := fun ξ y ↦
    ((Real.fourierChar ⟪ξ, x - y⟫ : Circle) : ℂ) • g ξ (ψ y) with hΦ
  have hint : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine (hg.norm.mul_prod ψ.integrable.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hψ : Continuous ψ := ψ.continuous
      simp only [Φ, Function.uncurry_def]
      fun_prop
    · simp only [Function.uncurry_def, Φ, norm_smul, Circle.norm_coe, one_mul]
      exact (g p.1).le_opNorm (ψ p.2)
  have h1 : ∀ ξ, ((Real.fourierChar ⟪ξ, x⟫ : Circle) : ℂ) • g ξ (𝓕 ψ ξ) = ∫ y, Φ ξ y := by
    intro ξ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← ContinuousLinearMap.integral_comp_comm _
      ((Real.fourierIntegral_convergent_iff ξ).2 ψ.integrable), ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Φ, Circle.smul_def, map_smul, smul_smul, inner_sub_right, real_inner_comm y ξ]
    congr 1
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
  simp_rw [h1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hgy : Integrable fun ξ ↦ (Real.fourierChar ⟪ξ, x - y⟫ : Circle) • g ξ :=
    hg.norm.mono' (by fun_prop) (ae_of_all _ fun ξ ↦ by
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
  dsimp only
  rw [Real.fourierInv_eq, ContinuousLinearMap.integral_apply hgy (ψ y)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp [Φ, Circle.smul_def]

/-- **The kernel of an integrable Fourier multiplier**: for Schwartz `φ, ψ`,
`⟪φ, 𝓕⁻ M_g 𝓕 ψ⟫ = ∫ x, ⟪φ x, ∫ y, (𝓕⁻ g)(x - y) (ψ y)⟫`. -/
theorem inner_toLp_fourierMultiplier_toLp (g : V →ᵇ (F →L[ℂ] F)) (hg : Integrable (⇑g))
    (φ ψ : 𝓢(V, F)) :
    ⟪φ.toLp 2, fourierMultiplierStarAlgHom F g (ψ.toLp 2)⟫ = ∫ x,
      ⟪φ x, ∫ y, 𝓕⁻ (⇑g) (x - y) (ψ y)⟫ := by
  -- Plancherel
  rw [fourierMultiplierStarAlgHom_apply, ← inner_fourier_eq, fourier_fourierInv_eq, toLp_fourier_eq,
    toLp_fourier_eq, L2.inner_def]
  rw [integral_congr_ae (g := fun ξ ↦ ⟪𝓕 φ ξ, g ξ (𝓕 ψ ξ)⟫) ?hae]
  case hae =>
    filter_upwards [(𝓕 φ).coeFn_toLp 2, (𝓕 ψ).coeFn_toLp 2,
      coeFn_mulL g ((𝓕 ψ).toLp 2)] with ξ h₁ h₂ h₃
    rw [h₁, h₃, h₂]
  -- the sesquilinear self-adjointness of the Fourier integral
  set C := ‖(𝓕 ψ).toBoundedContinuousFunction‖
  have hG : Integrable fun ξ ↦ g ξ (𝓕 ψ ξ) := by
    refine (hg.norm.mul_const C).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · have := (𝓕 ψ).continuous
      exact (g.continuous.clm_apply this).aestronglyMeasurable
    · refine ((g ξ).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (𝓕 ψ).toBoundedContinuousFunction.norm_coe_le_norm ξ
  have h3 := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ (E := F))
    Real.continuous_fourierChar (L := innerₗ V) (μ := volume) (ν := volume)
    (continuous_inner) φ.integrable hG
  have h4 : ∫ ξ, ⟪𝓕 φ ξ, g ξ (𝓕 ψ ξ)⟫ = ∫ ξ, innerSL ℂ
      (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) φ ξ) (g ξ (𝓕 ψ ξ)) := by
    rw [SchwartzMap.fourier_coe]
    rfl
  have h5 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ V).flip)
      (fun ξ ↦ g ξ (𝓕 ψ ξ)) x = ∫ y, 𝓕⁻ (⇑g) (x - y) (ψ y) := by
    intro x
    rw [← integral_fourierChar_apply_fourier_eq g.continuous hg ψ x,
      VectorFourier.fourierIntegral]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp [Circle.smul_def, real_inner_comm]
  rw [h4, h3]
  simp only [innerSL_apply_apply, h5]

/-- **Adjoint kernels**: `𝓕⁻ (g⋆) w = (𝓕⁻ g (-w))⋆`. The multiplier of the adjoint field `g⋆` is
the adjoint operator (`fourierMultiplierStarAlgHom` is a star homomorphism), and its convolution
kernel is
`(x, y) ↦ k(y, x)⋆` for the kernel `k(x, y) = 𝓕⁻ g (x - y)` of `g`. -/
theorem fourierInv_star_apply {g : V → F →L[ℂ] F} (hg : Integrable g) (w : V) :
    𝓕⁻ (fun ξ ↦ star (g ξ)) w = star (𝓕⁻ g (-w)) := by
  set L : (F →L[ℂ] F) →SL[starRingEnd ℂ] (F →L[ℂ] F) :=
    (ContinuousLinearMap.adjoint :
      (F →L[ℂ] F) ≃ₗᵢ⋆[ℂ] (F →L[ℂ] F)).toContinuousLinearEquiv.toContinuousLinearMap
  have hint : Integrable fun ξ ↦ ((Real.fourierChar ⟪ξ, -w⟫ : Circle) : ℂ) • g ξ :=
    ((Real.fourierIntegral_convergent_iff w).2 hg).congr (ae_of_all _ fun ξ ↦ by
      simp [Circle.smul_def, inner_neg_right])
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp_rw [Circle.smul_def]
  have h := ContinuousLinearMap.integral_comp_commSL (σ := starRingEnd ℂ)
    (fun r x ↦ by simp) L hint
  change _ = L _
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [L, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_smulₛₗ, ← ContinuousLinearMap.star_eq_adjoint]
  congr 1
  rw [inner_neg_right, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

end MeasureTheory.Lp
