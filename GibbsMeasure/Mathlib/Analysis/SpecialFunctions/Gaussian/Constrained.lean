/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Multivariate
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.KernelDeterminant
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MarginalPrecision

/-!
# The Gaussian integral over the kernel of a constraint

For a positive definite `A` on `ℝ^n` and a surjective constraint `Q : ℝ^n → ℝ^m`, the Gaussian
integral over `ker Q`, in the coordinates of an orthonormal basis `F` of `ker Q`, is
(`Matrix.PosDef.integral_exp_neg_half_kernel`)

  `∫_{ℝ^k} e^{-(F y)ᵀ A (F y) / 2} dy = √((2π)^k det (Q Qᵀ) / (det A · det (Q A⁻¹ Qᵀ)))`,

`k = n - m`. With the coarea normalization of `δ(Q x)` (the factor `det (Q Qᵀ)^{-1/2}`) this is
`∫ δ(Q x) e^{-⟨x, A x⟩/2} dx = (2π)^{(n-m)/2} (det A)^{-1/2} (det Q A⁻¹ Qᵀ)^{-1/2}`: the
logarithm of a constrained Gaussian normaliser is `-½ log det A - ½ log det (Q A⁻¹ Q*)` plus a
constant. It is the Gaussian integral of `Fᵀ A F`
(`Matrix.PosDef.integral_exp_neg_half_dotProduct_mulVec`) and the determinant identity
`Matrix.det_transpose_mul_mul_mul_det_eq`.

`Matrix.exp_logConstrainedGaussian_eq_integral`: **the constrained normaliser
`Matrix.logConstrainedGaussian` is the logarithm of the Gaussian integral** for every form `P`
positive definite on `ker Q` (not necessarily on `ℝ^n`), in the coordinates of any basis `F` of
`ker Q`: `exp (log Z(P, Q)) = √(det (Fᵀ F) / det (Q Qᵀ)) ∫ e^{-(F y)ᵀ P (F y) / 2} dy`, the factor
`√(det (Fᵀ F))` being the volume of the parametrization and `√(det (Q Qᵀ))⁻¹` the coarea
normalization of `δ(Q x)`.
-/

@[expose] public section

open Matrix MeasureTheory Real

namespace Matrix.PosDef

variable {n k m : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
  [DecidableEq m] {A : Matrix n n ℝ}

/-- **The constrained Gaussian integral.** Let `A` be positive definite on `ℝ^n` and let the
columns of `F : Matrix n k ℝ` be an orthonormal basis of the kernel of `Q : Matrix m n ℝ`
(`Fᵀ F = 1`, `Q F = 0`, `Q Qᵀ` invertible, `k ⊕ m ≃ n`). Then the Gaussian integral over
`ker Q` in the coordinates of `F` is
`∫ e^{-(F y)ᵀ A (F y) / 2} dy = √((2π)^k det (Q Qᵀ) / (det A · det (Q A⁻¹ Qᵀ)))`. -/
theorem integral_exp_neg_half_kernel (hA : A.PosDef) (e : k ⊕ m ≃ n) {F : Matrix n k ℝ}
    {Q : Matrix m n ℝ} (hQF : Q * F = 0) (hF : Fᵀ * F = 1) (hQ : IsUnit (Q * Qᵀ).det) :
    ∫ y : k → ℝ, Real.exp (-(1 / 2) * ((F *ᵥ y) ⬝ᵥ (A *ᵥ (F *ᵥ y)))) =
      Real.sqrt ((2 * π) ^ Fintype.card k * (Q * Qᵀ).det /
        (A.det * (Q * A⁻¹ * Qᵀ).det)) := by
  have hFinj : Function.Injective F.mulVec := fun x y h ↦ by
    have := congrArg (Fᵀ *ᵥ ·) h
    simpa only [mulVec_mulVec, hF, one_mulVec] using this
  have hB : (Fᵀ * A * F).PosDef := by
    have := hA.conjTranspose_mul_mul_same hFinj
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdet := det_transpose_mul_mul_mul_det_eq e hQF (by rw [hF, det_one]; exact isUnit_one)
    hQ hA.det_pos.ne'.isUnit
  rw [hF, det_one, mul_one] at hdet
  have hint := hB.integral_exp_neg_half_dotProduct_mulVec
  have e1 (y : k → ℝ) : (F *ᵥ y) ⬝ᵥ (A *ᵥ (F *ᵥ y)) = y ⬝ᵥ ((Fᵀ * A * F) *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y Fᵀ, vecMul_transpose]
  simp only [e1]
  rw [hint]
  congr 1
  have hq : (Q * Qᵀ).det ≠ 0 := hQ.ne_zero
  have hB0 : (Fᵀ * A * F).det ≠ 0 := hB.det_pos.ne'
  rw [eq_div_iff (mul_ne_zero hA.det_pos.ne' (by
    intro h0
    rw [h0, mul_zero] at hdet
    exact hB0 (by simpa [hq] using hdet)))]
  rw [div_mul_eq_mul_div, ← hdet]
  field_simp

end Matrix.PosDef

namespace Matrix

variable {n k m : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq n] [DecidableEq k]
  [DecidableEq m]

/-- **The constrained normaliser is the Gaussian integral over the kernel**: for `P` positive
definite on `ker Q`, in the coordinates of a basis `F` of `ker Q`,
`exp (log Z(P, Q)) = √(det (Fᵀ F) / det (Q Qᵀ)) · ∫ e^{-(F y)ᵀ P (F y) / 2} dy`. -/
theorem exp_logConstrainedGaussian_eq_integral (e : k ⊕ m ≃ n) {F : Matrix n k ℝ}
    {Q : Matrix m n ℝ} (hQF : Q * F = 0) (hF : IsUnit (Fᵀ * F).det) (hQ : IsUnit (Q * Qᵀ).det)
    {P : Matrix n n ℝ} (hP : (Fᵀ * P * F).PosDef) :
    Real.exp (logConstrainedGaussian P Q) = Real.sqrt ((Fᵀ * F).det / (Q * Qᵀ).det) *
      ∫ y : k → ℝ, Real.exp (-(1 / 2) * ((F *ᵥ y) ⬝ᵥ (P *ᵥ (F *ᵥ y)))) := by
  have e1 (y : k → ℝ) : (F *ᵥ y) ⬝ᵥ (P *ᵥ (F *ᵥ y)) = y ⬝ᵥ ((Fᵀ * P * F) *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y Fᵀ, vecMul_transpose]
  simp only [e1]
  rw [hP.integral_exp_neg_half_dotProduct_mulVec]
  have hFinj : Function.Injective F.mulVec := fun x y h ↦ by
    have h' := congrArg (((Fᵀ * F)⁻¹ * Fᵀ) *ᵥ ·) h
    simpa only [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hF, one_mulVec] using h'
  have hf : 0 < (Fᵀ * F).det := by
    have := (PosDef.one : (1 : Matrix n n ℝ).PosDef).conjTranspose_mul_mul_same hFinj
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] at this
    exact this.det_pos
  have hq : 0 < (Q * Qᵀ).det := (posDef_mul_transpose hQ).det_pos
  have hFPF : 0 < (Fᵀ * P * F).det := hP.det_pos
  have hc : (compression (kernelProj Q) P).det = (Fᵀ * P * F).det / (Fᵀ * F).det := by
    rw [← det_compression_kernelProj_mul e hQF hQ, mul_div_cancel_right₀ _ hf.ne']
  have hcpos : 0 < (compression (kernelProj Q) P).det := by rw [hc]; positivity
  have hcard : ((Fintype.card n : ℝ) - Fintype.card m) = Fintype.card k := by
    rw [← Fintype.card_congr e, Fintype.card_sum]
    push_cast
    ring
  have hlog : logConstrainedGaussian P Q =
      Real.log ((2 * π) ^ Fintype.card k / ((Q * Qᵀ).det *
        (compression (kernelProj Q) P).det)) * (1 / 2) := by
    have h2π : (2 * π) ^ Fintype.card k ≠ 0 := pow_ne_zero _ (by positivity)
    rw [logConstrainedGaussian, hcard, Real.log_div h2π (mul_pos hq hcpos).ne',
      Real.log_mul hq.ne' hcpos.ne', Real.log_pow]
    ring
  rw [hlog, ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity), hc]
  congr 1
  field_simp

end Matrix
