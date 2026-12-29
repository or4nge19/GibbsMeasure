/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylGaussianPresentation
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Integral
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.ContinuousUnique

/-!
# The regularized Weyl kernel is presentation independent

The heat sandwich `e^{-s|E|²} X e^{-s|E|²}` of a finite Gaussian normal form acts by the sum of
its `regularizedKernel`s (`MeasureTheory.Lp.coeFn_heat_mul_sum_mul_heat`). These kernels are
jointly continuous and bounded, so by `MeasureTheory.eq_of_ae_eq_integral_apply_of_continuous`
two presentations of the same operator have the same kernel everywhere
(`MeasureTheory.Lp.sum_regularizedKernel_eq_of_sum_eq`). This makes the continuous kernel
`k_X^{(s)}` of `QED3/QED3.tex` (31a47c5):3011–3016 a function of the operator `X`.
-/

@[expose] public section

noncomputable section

open MeasureTheory BoundedContinuousFunction Complex EuclideanSpace Matrix
open scoped RealInnerProductSpace

namespace MeasureTheory.Lp

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A regularized normal-form kernel is bounded: `‖k(x, y)‖ ≤ C` for all arguments. -/
theorem exists_norm_regularizedKernel_le {s : ℝ} (hs : 0 < s) {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (lam : ι → ℂ) (c : ℂ) (δ : EuclideanSpace ℝ ι) (Υ : F →L[ℂ] F) :
    ∃ C, ∀ x y, ‖regularizedKernel s Q lam c δ Υ x y‖ ≤ C := by
  obtain ⟨C, ε, hε, hC⟩ := exists_norm_regularizedDensity_le hs hQ lam c δ
  refine ⟨max C 0 * ‖Υ‖, fun x y ↦ ?_⟩
  rw [regularizedKernel_eq, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine mul_le_mul_of_nonneg_right ((hC _).trans ?_) (norm_nonneg _)
  have he : Real.exp (-(ε * ∑ i, (y - x) i ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε.le
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)))
  calc C * Real.exp (-(ε * ∑ i, (y - x) i ^ 2))
      ≤ max C 0 * Real.exp (-(ε * ∑ i, (y - x) i ^ 2)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left he (le_max_right _ _)
    _ = max C 0 := mul_one _

/-- A finite sum of regularized normal-form kernels is bounded. -/
theorem exists_norm_sum_regularizedKernel_le {κ : Type*} [Fintype κ] {s : ℝ} (hs : 0 < s)
    {Q : κ → Matrix ι ι ℝ} (hQ : ∀ j, (Q j).PosSemidef) (lam : κ → ι → ℂ) (c : κ → ℂ)
    (δ : κ → EuclideanSpace ℝ ι) (Υ : κ → F →L[ℂ] F) :
    ∃ C, ∀ x y, ‖∑ j, regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j) x y‖ ≤ C := by
  choose C hC using fun j ↦ exists_norm_regularizedKernel_le hs (hQ j) (lam j) (c j) (δ j) (Υ j)
  exact ⟨∑ j, C j, fun x y ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ hC j x y)⟩

/-- **The regularized kernel does not depend on the Gaussian presentation**: two finite Gaussian
normal forms `∑ⱼ W(δⱼ) uⱼ(E)` of the same operator have equal sums of regularized kernels at every
pair of arguments, for every heat parameter `s > 0`. The kernel of `e^{-s|E|²} X e^{-s|E|²}` is
therefore the continuous kernel of the operator `X` (QED3.tex 31a47c5:3011–3016). -/
theorem sum_regularizedKernel_eq_of_sum_eq {κ κ' : Type*} [Fintype κ] [Fintype κ'] {s : ℝ}
    (hs : 0 < s) {Q : κ → Matrix ι ι ℝ} (hQ : ∀ j, (Q j).PosSemidef) (lam : κ → ι → ℂ)
    (c : κ → ℂ) (δ : κ → EuclideanSpace ℝ ι) (Υ : κ → F →L[ℂ] F)
    (u : κ → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F))
    (hu : ∀ j ξ, u j ξ = (c j * scaledGaussian (Q j) (lam j) ξ) • Υ j)
    {Q' : κ' → Matrix ι ι ℝ} (hQ' : ∀ j, (Q' j).PosSemidef) (lam' : κ' → ι → ℂ)
    (c' : κ' → ℂ) (δ' : κ' → EuclideanSpace ℝ ι) (Υ' : κ' → F →L[ℂ] F)
    (u' : κ' → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F))
    (hu' : ∀ j ξ, u' j ξ = (c' j * scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (h : ∑ j, weyl F (δ j) * fourierMultiplierStarAlgHom F (u j) =
      ∑ j, weyl F (δ' j) * fourierMultiplierStarAlgHom F (u' j)) (x y : EuclideanSpace ℝ ι) :
    ∑ j, regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j) x y =
      ∑ j, regularizedKernel s (Q' j) (lam' j) (c' j) (δ' j) (Υ' j) x y := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_sum_regularizedKernel_le hs hQ lam c δ Υ
  obtain ⟨C₂, hC₂⟩ := exists_norm_sum_regularizedKernel_le hs hQ' lam' c' δ' Υ'
  have hk := eq_of_ae_eq_integral_apply_of_continuous (μ := volume)
    (k₁ := fun x y ↦ ∑ j, regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j) x y)
    (k₂ := fun x y ↦ ∑ j, regularizedKernel s (Q' j) (lam' j) (c' j) (δ' j) (Υ' j) x y)
    (continuous_finsetSum _ fun j _ ↦
      continuous_regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j))
    (continuous_finsetSum _ fun j _ ↦
      continuous_regularizedKernel s (Q' j) (lam' j) (c' j) (δ' j) (Υ' j)) hC₁ hC₂
    fun ψ ↦ ?_
  · exact congrFun (congrFun hk x) y
  have e₁ := coeFn_heat_mul_sum_mul_heat hs hQ lam c δ Υ u hu ψ
  have e₂ := coeFn_heat_mul_sum_mul_heat hs hQ' lam' c' δ' Υ' u' hu' ψ
  have e : (∑ j, weyl F (δ j) (fourierMultiplierStarAlgHom F (u j)
      (fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) ψ))) =
      ∑ j, weyl F (δ' j) (fourierMultiplierStarAlgHom F (u' j)
        (fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) ψ)) := by
    have := congrArg (fun T ↦ T (fourierMultiplierStarAlgHom F (heatSymbol F s hs.le) ψ)) h
    simpa only [_root_.sum_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using this
  rw [e] at e₁
  exact e₁.symm.trans e₂

end MeasureTheory.Lp
