/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.WeakIntegralConvolution
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylRealization
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Gaussian semigroups for twisted integrated operators

The Gaussian convolution law lifts to every uniformly bounded, weakly measurable additive
operator representation. A common Fourier twist is retained; the positive definite matrices
need not commute and the linear parameters may be complex. Centred Gaussians with opposite
adjoint translations are self-adjoint and positive by an adjoint square. Their genuine CFC
square roots halve the matrix parameter.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Convolution

namespace MeasureTheory.Lp

/-- Gaussian integrated operators add their matrix and linear parameters at a common twist. -/
theorem twistedOp_gaussianKernel_add
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : EuclideanSpace ℝ ι → H →L[ℂ] H}
    (hadd : ∀ x y, T (x + y) = T x ∘L T y) {C₀ : ℝ} (hC₀ : ∀ x, ‖T x‖ ≤ C₀)
    (hm : ∀ v w, StronglyMeasurable fun x ↦ ⟪v, T x w⟫_ℂ)
    {B C : Matrix ι ι ℝ} (hB : B.PosDef) (hC : C.PosDef)
    (L M : ι → ℂ) (ξ : EuclideanSpace ℝ ι) :
    twistedOp volume (fun x : EuclideanSpace ℝ ι ↦
        Matrix.gaussianKernel (B + C) (L + M) x.ofLp) T ξ =
      twistedOp volume (fun x : EuclideanSpace ℝ ι ↦ Matrix.gaussianKernel B L x.ofLp) T ξ ∘L
        twistedOp volume (fun x : EuclideanSpace ℝ ι ↦ Matrix.gaussianKernel C M x.ofLp) T ξ := by
  have hi (A : Matrix ι ι ℝ) (hA : A.PosDef) (l : ι → ℂ) :
      Integrable fun x : EuclideanSpace ℝ ι ↦ Matrix.gaussianKernel A l x.ofLp *
        ((Real.fourierChar ⟪x, ξ⟫_ℝ : Circle) : ℂ) :=
    (EuclideanSpace.integrable_gaussianKernel hA l).mul_bdd (by fun_prop)
      (ae_of_all _ fun x ↦ norm_fourierChar_coe_le _)
  have h := ContinuousLinearMap.weakIntegral_smul_convolution hadd hC₀ hm
    (hi B hB L) (hi C hC M)
  rw [EuclideanSpace.gaussianKernel_mul_fourierChar_convolution hB hC L M ξ] at h
  exact h

/-- A centred Gaussian integral is self-adjoint for opposite adjoint translations. -/
theorem adjoint_twistedOp_gaussianKernel
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : EuclideanSpace ℝ ι → H →L[ℂ] H} {C₀ : ℝ} (hC₀ : ∀ x, ‖T x‖ ≤ C₀)
    (hm : ∀ v w, StronglyMeasurable fun x ↦ ⟪v, T x w⟫_ℂ)
    (hstar : ∀ x, ContinuousLinearMap.adjoint (T x) = T (-x))
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (ξ : EuclideanSpace ℝ ι) :
    ContinuousLinearMap.adjoint
      (twistedOp volume (fun x : EuclideanSpace ℝ ι ↦ Matrix.gaussianKernel B 0 x.ofLp) T ξ) =
        twistedOp volume (fun x : EuclideanSpace ℝ ι ↦ Matrix.gaussianKernel B 0 x.ofLp) T ξ := by
  let f := fun x : EuclideanSpace ℝ ι ↦ Matrix.gaussianKernel B 0 x.ofLp *
    ((Real.fourierChar ⟪x, ξ⟫_ℝ : Circle) : ℂ)
  have hf : Integrable f :=
    (EuclideanSpace.integrable_gaussianKernel hB 0).mul_bdd (by fun_prop)
      (ae_of_all _ fun x ↦ norm_fourierChar_coe_le _)
  have hA : ContinuousLinearMap.WeakIntegrable (fun x ↦ f x • T x) volume := by
    refine .of_bound (hf.norm.mul_const C₀) (ae_of_all _ fun x ↦ ?_) fun v w ↦ ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC₀ x) (norm_nonneg _)
    · simp only [_root_.smul_apply, inner_smul_right]
      exact hf.aestronglyMeasurable.mul (hm v w).aestronglyMeasurable
  have hgauss (x : EuclideanSpace ℝ ι) :
      star (Matrix.gaussianKernel B 0 x.ofLp) = Matrix.gaussianKernel B 0 (-x).ofLp := by
    simp [Matrix.gaussianKernel, ← Complex.exp_conj, dotProduct, Matrix.mulVec,
      WithLp.ofLp_neg, Function.comp_def, Finset.mul_sum, mul_neg, neg_mul, map_ofNat]
  have hfstar (x) : star (f x) = f (-x) := by
    simp only [f, star_mul, hgauss]
    rw [mul_comm]
    congr 1
    simp [inner_neg_left]
  have he (x : EuclideanSpace ℝ ι) :
      ContinuousLinearMap.adjoint (f x • T x) = f (-x) • T (-x) := by
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, hstar]
    exact congrArg (fun z : ℂ ↦ z • T (-x)) (hfstar x)
  have hneg : ContinuousLinearMap.weakIntegral volume (fun x ↦ f x • T x) =
      ContinuousLinearMap.weakIntegral volume (fun x ↦ f (-x) • T (-x)) := by
    simpa only [Measure.map_neg_eq_self] using
      (ContinuousLinearMap.weakIntegral_map
        (ν := (volume : Measure (EuclideanSpace ℝ ι))) (A := fun x ↦ f x • T x)
        (f := fun x : EuclideanSpace ℝ ι ↦ -x) measurable_neg.aemeasurable
        (by simpa only [Measure.map_neg_eq_self] using hA))
  change ContinuousLinearMap.adjoint
    (ContinuousLinearMap.weakIntegral volume (fun x ↦ f x • T x)) = _
  rw [ContinuousLinearMap.adjoint_weakIntegral hA]
  exact (congrArg (fun A : EuclideanSpace ℝ ι → H →L[ℂ] H ↦
    ContinuousLinearMap.weakIntegral volume A) (funext he)).trans hneg.symm

/-- A centred Gaussian integral with opposite adjoint translations is an adjoint square. -/
theorem isPositive_twistedOp_gaussianKernel
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : EuclideanSpace ℝ ι → H →L[ℂ] H}
    (hadd : ∀ x y, T (x + y) = T x ∘L T y) {C₀ : ℝ} (hC₀ : ∀ x, ‖T x‖ ≤ C₀)
    (hm : ∀ v w, StronglyMeasurable fun x ↦ ⟪v, T x w⟫_ℂ)
    (hstar : ∀ x, ContinuousLinearMap.adjoint (T x) = T (-x))
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (ξ : EuclideanSpace ℝ ι) :
    (twistedOp volume (fun x : EuclideanSpace ℝ ι ↦
      Matrix.gaussianKernel B 0 x.ofLp) T ξ).IsPositive := by
  let U := twistedOp volume (fun x : EuclideanSpace ℝ ι ↦
    Matrix.gaussianKernel ((1 / 2 : ℝ) • B) 0 x.ofLp) T ξ
  have hhalf : ((1 / 2 : ℝ) • B).PosDef := hB.smul (by norm_num)
  have hprod : twistedOp volume (fun x : EuclideanSpace ℝ ι ↦
      Matrix.gaussianKernel B 0 x.ofLp) T ξ = U ∘L U := by
    have h := twistedOp_gaussianKernel_add hadd hC₀ hm hhalf hhalf (0 : ι → ℂ) 0 ξ
    simpa only [← add_smul, add_halves, one_smul, add_zero] using h
  have hadj : ContinuousLinearMap.adjoint U = U :=
    adjoint_twistedOp_gaussianKernel hC₀ hm hstar hhalf ξ
  rw [hprod]
  simpa only [hadj] using ContinuousLinearMap.isPositive_adjoint_comp_self U

/-- The continuous-functional-calculus square root halves the Gaussian matrix. -/
theorem sqrt_twistedOp_gaussianKernel
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : EuclideanSpace ℝ ι → H →L[ℂ] H}
    (hadd : ∀ x y, T (x + y) = T x ∘L T y) {C₀ : ℝ} (hC₀ : ∀ x, ‖T x‖ ≤ C₀)
    (hm : ∀ v w, StronglyMeasurable fun x ↦ ⟪v, T x w⟫_ℂ)
    (hstar : ∀ x, ContinuousLinearMap.adjoint (T x) = T (-x))
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (ξ : EuclideanSpace ℝ ι) :
    CFC.sqrt (twistedOp volume (fun x : EuclideanSpace ℝ ι ↦
        Matrix.gaussianKernel B 0 x.ofLp) T ξ) =
      twistedOp volume (fun x : EuclideanSpace ℝ ι ↦
        Matrix.gaussianKernel ((1 / 2 : ℝ) • B) 0 x.ofLp) T ξ := by
  have hhalf : ((1 / 2 : ℝ) • B).PosDef := hB.smul (by norm_num)
  have hprod := twistedOp_gaussianKernel_add hadd hC₀ hm hhalf hhalf (0 : ι → ℂ) 0 ξ
  simp only [← add_smul, add_halves, one_smul, add_zero] at hprod
  exact CFC.sqrt_unique (by simpa only [ContinuousLinearMap.mul_def] using hprod.symm)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_twistedOp_gaussianKernel hadd hC₀ hm hstar hhalf ξ))

end MeasureTheory.Lp
