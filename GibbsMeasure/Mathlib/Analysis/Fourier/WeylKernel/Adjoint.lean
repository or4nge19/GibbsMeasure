/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Unique
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.ContinuousAdjoint

/-!
# The regularized Weyl kernel of the adjoint

The heat factor `e^{-s|E|²}` is self-adjoint (`MeasureTheory.Lp.star_heatSymbol`), so the heat
sandwich of `X*` is the adjoint of the heat sandwich of `X`. Both act by continuous bounded
regularized kernels, hence by `MeasureTheory.eq_adjoint_kernel_of_continuous` the kernel of
`e^{-s|E|²} X* e^{-s|E|²}` is `k_X^{(s)}(A, A')*`
(`MeasureTheory.Lp.sum_regularizedKernel_eq_adjoint_of_star_eq`): this is the kernel change
`k ↦ k(A, A')*` of `QED3/QED3.tex` (31a47c5):3045–3049, for arbitrary Gaussian presentations of
`X` and `X*` and every heat parameter `s > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory BoundedContinuousFunction Complex EuclideanSpace Matrix

namespace MeasureTheory.Lp

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The heat symbol is self-adjoint**: `star (e^{-s|ξ|²} • 1) = e^{-s|ξ|²} • 1`. -/
theorem star_heatSymbol {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : ℝ) (hs : 0 ≤ s) : star (heatSymbol (V := V) F s hs) = heatSymbol F s hs := by
  ext1 ξ
  rw [BoundedContinuousFunction.star_apply, heatSymbol_apply, star_smul, star_one,
    Complex.star_def, Complex.conj_ofReal]

/-- **The kernel of the heat sandwich of the adjoint** (QED3.tex 31a47c5:3045–3049): for Gaussian
presentations `X = ∑ⱼ W(δⱼ) uⱼ(E)` and `X* = ∑ⱼ W(δ'ⱼ) u'ⱼ(E)`, the sum of the regularized kernels
of the presentation of `X*` at `(x, y)` is the adjoint of the sum of the regularized kernels of the
presentation of `X` at `(y, x)`, for every heat parameter `s > 0`. -/
theorem sum_regularizedKernel_eq_adjoint_of_star_eq {κ κ' : Type*} [Fintype κ] [Fintype κ']
    {s : ℝ} (hs : 0 < s) {Q : κ → Matrix ι ι ℝ} (hQ : ∀ j, (Q j).PosSemidef) (lam : κ → ι → ℂ)
    (c : κ → ℂ) (δ : κ → EuclideanSpace ℝ ι) (Υ : κ → F →L[ℂ] F)
    (u : κ → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F))
    (hu : ∀ j ξ, u j ξ = (c j * scaledGaussian (Q j) (lam j) ξ) • Υ j)
    {Q' : κ' → Matrix ι ι ℝ} (hQ' : ∀ j, (Q' j).PosSemidef) (lam' : κ' → ι → ℂ)
    (c' : κ' → ℂ) (δ' : κ' → EuclideanSpace ℝ ι) (Υ' : κ' → F →L[ℂ] F)
    (u' : κ' → EuclideanSpace ℝ ι →ᵇ (F →L[ℂ] F))
    (hu' : ∀ j ξ, u' j ξ = (c' j * scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (h : star (∑ j, weyl F (δ j) * fourierMultiplierStarAlgHom F (u j)) =
      ∑ j, weyl F (δ' j) * fourierMultiplierStarAlgHom F (u' j)) (x y : EuclideanSpace ℝ ι) :
    ∑ j, regularizedKernel s (Q' j) (lam' j) (c' j) (δ' j) (Υ' j) x y =
      ContinuousLinearMap.adjoint
        (∑ j, regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j) y x) := by
  set H := fourierMultiplierStarAlgHom F (heatSymbol (V := EuclideanSpace ℝ ι) F s hs.le) with hH
  set X := ∑ j, weyl F (δ j) * fourierMultiplierStarAlgHom F (u j) with hX
  set X' := ∑ j, weyl F (δ' j) * fourierMultiplierStarAlgHom F (u' j) with hX'
  have hHs : star H = H := by rw [hH, ← map_star, star_heatSymbol]
  have hadj : ContinuousLinearMap.adjoint (H * X * H) = H * X' * H := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul, hHs, h, mul_assoc]
  have happ (Z : κ → Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)))
      (ψ : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
      (H * (∑ j, Z j) * H) ψ = H (∑ j, Z j (H ψ)) := by
    simp only [mul_apply_eq_comp, _root_.sum_apply]
  have happ' (Z : κ' → Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ ι)))
      (ψ : Lp F 2 (volume : Measure (EuclideanSpace ℝ ι))) :
      (H * (∑ j, Z j) * H) ψ = H (∑ j, Z j (H ψ)) := by
    simp only [mul_apply_eq_comp, _root_.sum_apply]
  obtain ⟨C₁, hC₁⟩ := exists_norm_sum_regularizedKernel_le hs hQ lam c δ Υ
  obtain ⟨C₂, hC₂⟩ := exists_norm_sum_regularizedKernel_le hs hQ' lam' c' δ' Υ'
  refine eq_adjoint_kernel_of_continuous (μ := volume)
    (k := fun x y ↦ ∑ j, regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j) x y)
    (k' := fun x y ↦ ∑ j, regularizedKernel s (Q' j) (lam' j) (c' j) (δ' j) (Υ' j) x y)
    (continuous_finsetSum _ fun j _ ↦
      continuous_regularizedKernel s (Q j) (lam j) (c j) (δ j) (Υ j))
    (continuous_finsetSum _ fun j _ ↦
      continuous_regularizedKernel s (Q' j) (lam' j) (c' j) (δ' j) (Υ' j)) hC₁ hC₂
    (T := H * X * H) (fun ψ ↦ ?_) (fun ψ ↦ ?_) x y
  · rw [hX, happ]
    simp only [mul_apply_eq_comp]
    exact coeFn_heat_mul_sum_mul_heat hs hQ lam c δ Υ u hu ψ
  · rw [hadj, hX', happ']
    simp only [mul_apply_eq_comp]
    exact coeFn_heat_mul_sum_mul_heat hs hQ' lam' c' δ' Υ' u' hu' ψ

end MeasureTheory.Lp
