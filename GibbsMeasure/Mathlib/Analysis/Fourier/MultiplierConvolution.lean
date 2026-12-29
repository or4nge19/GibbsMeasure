/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MultiplierKernel

/-!
# Fourier multipliers whose symbol is the transform of an integrable kernel

Let `K : V → (F →L[ℂ] F)` be integrable with Fourier transform `g = 𝓕 K`. The symbol `g` need
not be integrable (the Dirac resolvent in three dimensions decays like `‖ξ‖⁻¹`), but the
multiplier `𝓕⁻ M_g 𝓕` still acts on Schwartz functions as convolution with `K`:

* `MeasureTheory.Lp.integral_fourierChar_apply_fourier_eq_of_fourier_eq`:
  `∫ ξ, 𝐞 ⟪ξ, x⟫ g ξ (𝓕 ψ ξ) = ∫ y, K (x - y) (ψ y)` (Fubini and Fourier inversion for `ψ`);
* `MeasureTheory.Lp.integral_fourierChar_inner_eq_of_fourier_eq`: the translated pairing
  `∫ ξ, 𝐞 (-⟪ξ, w⟫) ⟪𝓕 φ ξ, g ξ (𝓕 ψ ξ)⟫ = ∫ x, ⟪φ x, ∫ y, K (x - w - y) (ψ y)⟫`;
* `MeasureTheory.Lp.inner_toLp_fourierMultiplier_toLp_of_fourier_eq`: at `w = 0`, by Plancherel,
  `⟪φ, 𝓕⁻ M_g 𝓕 ψ⟫ = ∫ x, ⟪φ x, ∫ y, K (x - y) (ψ y)⟫`.

`MultiplierKernel` treats integrable symbols, with kernel `𝓕⁻ g`.
-/

@[expose] public section

open MeasureTheory BoundedContinuousFunction FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace ComplexInnerProductSpace

noncomputable section

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **The multiplier of `𝓕 K` is convolution with `K`**: for integrable `K` and Schwartz `ψ`,
`∫ ξ, 𝐞 ⟪ξ, x⟫ (𝓕 K ξ) (𝓕 ψ ξ) = ∫ y, K (x - y) (ψ y)`. -/
theorem integral_fourierChar_apply_fourier_eq_of_fourier_eq {K : V → F →L[ℂ] F}
    (hK : Integrable K) (ψ : 𝓢(V, F)) (x : V) :
    ∫ ξ, ((Real.fourierChar ⟪ξ, x⟫ : Circle) : ℂ) • 𝓕 K ξ (𝓕 ψ ξ) =
      ∫ y, K (x - y) (ψ y) := by
  set Φ : V → V → F := fun ξ u ↦
    ((Real.fourierChar ⟪ξ, x - u⟫ : Circle) : ℂ) • K u (𝓕 ψ ξ) with hΦ
  have hψ := (𝓕 ψ).integrable (μ := (volume : Measure V))
  have hint : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine (hψ.norm.mul_prod hK.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have h1 : AEStronglyMeasurable (fun p : V × V ↦ K p.2) (volume.prod volume) :=
        hK.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable (fun p : V × V ↦ 𝓕 ψ p.1) (volume.prod volume) :=
        (𝓕 ψ).continuous.aestronglyMeasurable.comp_fst
      have h3 : Continuous fun p : V × V ↦
          ((Real.fourierChar ⟪p.1, x - p.2⟫ : Circle) : ℂ) := by fun_prop
      exact h3.aestronglyMeasurable.smul
        ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := F)).continuous
          |>.comp_aestronglyMeasurable₂ h1 h2)
    · simp only [Function.uncurry_def, Φ, norm_smul, Circle.norm_coe, one_mul]
      rw [mul_comm]
      exact (K p.2).le_opNorm _
  have h1 : ∀ ξ, ((Real.fourierChar ⟪ξ, x⟫ : Circle) : ℂ) • 𝓕 K ξ (𝓕 ψ ξ) = ∫ u, Φ ξ u := by
    intro ξ
    rw [Real.fourier_eq, ContinuousLinearMap.integral_apply
      ((Real.fourierIntegral_convergent_iff ξ).2 hK), ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Φ, Circle.smul_def, _root_.smul_apply, smul_smul]
    congr 1
    rw [show ⟪ξ, x - u⟫ = ⟪ξ, x⟫ + -⟪u, ξ⟫ by rw [inner_sub_right, real_inner_comm u ξ]; ring,
      AddChar.map_add_eq_mul, Circle.coe_mul]
  simp_rw [h1]
  rw [integral_integral_swap hint]
  -- Fourier inversion for `ψ`
  have hinv : ∀ u, ∫ ξ, Φ ξ u = K u (ψ (x - u)) := by
    intro u
    have hψi : Integrable fun ξ ↦ ((Real.fourierChar ⟪ξ, x - u⟫ : Circle) : ℂ) • 𝓕 ψ ξ :=
      hψ.norm.mono' (by fun_prop) (ae_of_all _ fun ξ ↦ by
        rw [norm_smul, Circle.norm_coe, one_mul])
    simp only [Φ, ← ContinuousLinearMap.map_smul]
    rw [ContinuousLinearMap.integral_comp_comm _ hψi]
    congr 1
    have h := congrFun (ψ.continuous.fourierInv_fourier_eq ψ.integrable
      (by simpa [SchwartzMap.fourier_coe] using (𝓕 ψ).integrable)) (x - u)
    rw [← h, Real.fourierInv_eq, ← SchwartzMap.fourier_coe]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp [Circle.smul_def]
  simp_rw [hinv]
  exact integral_sub_left_eq_self (fun y ↦ K y (ψ (x - y))) volume x |>.symm.trans
    (by simp)

/-- **Translated pairings with the multiplier of `𝓕 K`**: for integrable `K` and Schwartz `φ, ψ`,
`∫ ξ, 𝐞 (-⟪ξ, w⟫) ⟪𝓕 φ ξ, (𝓕 K ξ) (𝓕 ψ ξ)⟫ = ∫ x, ⟪φ x, ∫ y, K (x - w - y) (ψ y)⟫`. -/
theorem integral_fourierChar_inner_eq_of_fourier_eq {K : V → F →L[ℂ] F} (hK : Integrable K)
    (φ ψ : 𝓢(V, F)) (w : V) :
    ∫ ξ, ((Real.fourierChar (-⟪ξ, w⟫) : Circle) : ℂ) * ⟪𝓕 φ ξ, 𝓕 K ξ (𝓕 ψ ξ)⟫ =
      ∫ x, ⟪φ x, ∫ y, K (x - w - y) (ψ y)⟫ := by
  set C := ∫ u, ‖K u‖
  have hgb : ∀ ξ, ‖𝓕 K ξ‖ ≤ C := fun ξ ↦ by
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun u ↦ ?_))
    simp [Circle.smul_def, norm_smul]
  have hgc : Continuous (𝓕 K) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (continuous_inner) hK
  set h : V → F := fun ξ ↦ ((Real.fourierChar (-⟪ξ, w⟫) : Circle) : ℂ) • 𝓕 K ξ (𝓕 ψ ξ)
  have hh : Integrable h := by
    refine ((𝓕 ψ).integrable.norm.const_mul C).mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · have := (𝓕 ψ).continuous
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · simp only [h, norm_smul, Circle.norm_coe, one_mul]
      exact ((𝓕 K ξ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hgb ξ) (norm_nonneg _))
  have h3 := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ (E := F))
    Real.continuous_fourierChar (L := innerₗ V) (μ := volume) (ν := volume)
    (continuous_inner) φ.integrable hh
  have h4 : ∫ ξ, ((Real.fourierChar (-⟪ξ, w⟫) : Circle) : ℂ) * ⟪𝓕 φ ξ, 𝓕 K ξ (𝓕 ψ ξ)⟫ =
      ∫ ξ, innerSL ℂ (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) φ ξ)
        (h ξ) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    rw [SchwartzMap.fourier_coe]
    simp only [h, innerSL_apply_apply, inner_smul_right]
    rfl
  have h5 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ V).flip) h x =
      ∫ y, K (x - w - y) (ψ y) := by
    intro x
    rw [← integral_fourierChar_apply_fourier_eq_of_fourier_eq hK ψ (x - w),
      VectorFourier.fourierIntegral]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [h, Circle.smul_def, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 3
    simp [inner_sub_right, real_inner_comm]
    ring
  rw [h4, h3]
  simp only [innerSL_apply_apply, h5]

/-- **The multiplier of `𝓕 K` on Schwartz functions**: for integrable `K` and a bounded
continuous `g` with `𝓕 K = g`, `⟪φ, 𝓕⁻ M_g 𝓕 ψ⟫ = ∫ x, ⟪φ x, ∫ y, K (x - y) (ψ y)⟫`. -/
theorem inner_toLp_fourierMultiplier_toLp_of_fourier_eq (g : V →ᵇ (F →L[ℂ] F))
    {K : V → F →L[ℂ] F} (hK : Integrable K) (hg : ∀ ξ, 𝓕 K ξ = g ξ) (φ ψ : 𝓢(V, F)) :
    ⟪φ.toLp 2, fourierMultiplierStarAlgHom F g (ψ.toLp 2)⟫ = ∫ x, ⟪φ x, ∫ y, K (x - y) (ψ y)⟫ := by
  rw [fourierMultiplierStarAlgHom_apply, ← inner_fourier_eq, fourier_fourierInv_eq, toLp_fourier_eq,
    toLp_fourier_eq, L2.inner_def]
  rw [integral_congr_ae (g := fun ξ ↦ ⟪𝓕 φ ξ, g ξ (𝓕 ψ ξ)⟫) ?hae]
  case hae =>
    filter_upwards [(𝓕 φ).coeFn_toLp 2, (𝓕 ψ).coeFn_toLp 2,
      coeFn_mulL g ((𝓕 ψ).toLp 2)] with ξ h₁ h₂ h₃
    rw [h₁, h₃, h₂]
  have h := integral_fourierChar_inner_eq_of_fourier_eq hK φ ψ 0
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, sub_zero, hg] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp

end MeasureTheory.Lp
