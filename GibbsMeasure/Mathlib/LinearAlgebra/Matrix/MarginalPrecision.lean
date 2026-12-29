/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.KernelDeterminant
public import GibbsMeasure.Mathlib.Analysis.Matrix.InvSqrt.Compression

/-!
# Marginal precisions and constrained Gaussian normalisers

For a real form `P` on `ℝ^n` and a surjective constraint `Q : ℝ^n → ℝ^m` (`Q Qᵀ` invertible), let
`Π = 1 - Qᵀ (Q Qᵀ)⁻¹ Q` be the orthogonal projection onto `ker Q` (`Matrix.kernelProj`) and
`C = Π P Π + (1 - Π)` the compression of `P` to `ker Q` (`Matrix.compression`). Nothing here
assumes `P` invertible: only its compression to `ker Q` is, as for the gauge-invariant
precisions of a renormalization group step, which are degenerate along the coarse gauge
directions.

* `Matrix.marginalPrecision P Q = Hᵀ P H - Hᵀ P Π C⁻¹ Π P H`, `H = Qᵀ (Q Qᵀ)⁻¹`: the precision
  of the image `Q x` (the minimal energy `inf_{Q x = y} ⟨x, P x⟩ = ⟨y, M y⟩`, a Schur
  complement); `Matrix.marginalPrecision_eq_inv`: it is `(Q P⁻¹ Qᵀ)⁻¹` when `P` is invertible.
* `Matrix.logConstrainedGaussian P Q = (n - m)/2 log 2π - ½ log det (Q Qᵀ) - ½ log det C`: the
  logarithm of the constrained Gaussian normaliser `∫ δ(Q x) e^{-⟨x, P x⟩/2} dx` with the coarea
  normalization of `δ(Q x)`; `Matrix.logConstrainedGaussian_eq_of_isUnit`: it is
  `(n - m)/2 log 2π - ½ log det P - ½ log det (Q P⁻¹ Qᵀ)` when `P` is invertible (RS10 (3.1)).
* `Matrix.exists_kernelBasis`, `Matrix.det_compression_kernelProj_mul`: a basis `F` of `ker Q`
  exists, and `det C · det (Fᵀ F) = det (Fᵀ P F)` for every such basis.
* `Matrix.compression_kernelProj_add`, `Matrix.marginalPrecision_add`: adding a form of the
  constraint, `P + Qᵀ S Q`, does not change `C` (nor the normaliser) and adds `S` to the
  marginal precision.
* `Matrix.det_compression_kernelProj_mul_comp`, `Matrix.logConstrainedGaussian_mul`: **exact
  composition**: for two constraints `Q`, `Q'`,
  `log Z(P, Q' Q) = log Z(P, Q) + log Z(M(P, Q), Q')`, the normaliser of the composed constraint
  is the normaliser of the first step times the normaliser of the second step for the marginal
  precision (RS7 Proposition 6.2): the Gaussian integral over `ker (Q' Q)` disintegrates along
  `Q`.

Searched: Mathlib at the pin (`Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`: Schur
complements of invertible blocks; no kernel projections, compressions or constrained
normalisers); the carrier (`Matrix.compression`, `Mathlib/Analysis/Matrix/InvSqrt`;
`Matrix.det_transpose_mul_mul_mul_det_eq`, `KernelDeterminant.lean`).
-/

@[expose] public section

open Matrix Real

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-! ### The projection onto the kernel of a constraint -/

section KernelProj

/-- **The orthogonal projection onto the kernel of a constraint** `Q`:
`Π = 1 - Qᵀ (Q Qᵀ)⁻¹ Q`. -/
noncomputable def kernelProj (Q : Matrix m n ℝ) : Matrix n n ℝ := 1 - Qᵀ * (Q * Qᵀ)⁻¹ * Q

variable {Q : Matrix m n ℝ}

theorem transpose_kernelProj : (kernelProj Q)ᵀ = kernelProj Q := by
  rw [kernelProj, transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem mul_kernelProj (hQ : IsUnit (Q * Qᵀ).det) : Q * kernelProj Q = 0 := by
  rw [kernelProj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hQ, Matrix.one_mul, sub_self]

theorem kernelProj_mul_transpose (hQ : IsUnit (Q * Qᵀ).det) : kernelProj Q * Qᵀ = 0 := by
  rw [kernelProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul _ hQ, Matrix.mul_one, sub_self]

theorem kernelProj_mul_of_mul_eq_zero {k : Type*} {F : Matrix n k ℝ} (hQF : Q * F = 0) :
    kernelProj Q * F = F := by
  rw [kernelProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQF, Matrix.mul_zero,
    sub_zero]

theorem transpose_mul_kernelProj_of_mul_eq_zero {k : Type*} {F : Matrix n k ℝ}
    (hQF : Q * F = 0) : Fᵀ * kernelProj Q = Fᵀ := by
  rw [← transpose_kernelProj, ← transpose_mul, kernelProj_mul_of_mul_eq_zero hQF]

theorem kernelProj_mul_self (hQ : IsUnit (Q * Qᵀ).det) :
    kernelProj Q * kernelProj Q = kernelProj Q := by
  nth_rewrite 1 [kernelProj]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, mul_kernelProj hQ, Matrix.mul_zero,
    sub_zero]

/-- The projection is `F (Fᵀ F)⁻¹ Fᵀ` for every basis `F` of the kernel. -/
theorem kernelProj_eq {k : Type*} [Fintype k] [DecidableEq k] (e : k ⊕ m ≃ n)
    {F : Matrix n k ℝ} (hQF : Q * F = 0)
    (hF : IsUnit (Fᵀ * F).det) (hQ : IsUnit (Q * Qᵀ).det) :
    kernelProj Q = F * (Fᵀ * F)⁻¹ * Fᵀ := by
  rw [kernelProj, ← mul_inv_mul_transpose_add_eq_one e hQF hF hQ, add_sub_cancel_right]

omit [DecidableEq n] in
/-- **A basis of the kernel of a surjective constraint**: `Q F = 0`, `Fᵀ F` invertible and
`(n - m) ⊕ m ≃ n`. -/
theorem exists_kernelBasis (hQ : IsUnit (Q * Qᵀ).det) :
    ∃ F : Matrix n (Fin (Fintype.card n - Fintype.card m)) ℝ, Q * F = 0 ∧ IsUnit (Fᵀ * F).det ∧
      Nonempty (Fin (Fintype.card n - Fintype.card m) ⊕ m ≃ n) := by
  set f := Q.mulVecLin
  have hsurj : Function.Surjective f := fun y ↦ ⟨Qᵀ *ᵥ ((Q * Qᵀ)⁻¹ *ᵥ y), by
    simp only [f, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hQ,
      one_mulVec]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at hrank
  have hker : Module.finrank ℝ (LinearMap.ker f) = Fintype.card n - Fintype.card m := by omega
  set b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker f) hker
  refine ⟨Matrix.of fun i j ↦ (b j : n → ℝ) i, ?_, ?_, ?_⟩
  · ext a j
    have h := (b j).2
    rw [LinearMap.mem_ker] at h
    have := congrFun h a
    simp only [f, mulVecLin_apply, mulVec, dotProduct, Pi.zero_apply] at this
    simpa only [Matrix.mul_apply, of_apply, Matrix.zero_apply] using this
  · refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    obtain ⟨v, hv, hFv⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 : (Matrix.of fun i j ↦ (b j : n → ℝ) i) *ᵥ v = 0 := by
      have h2 := congrArg (v ⬝ᵥ ·) hFv
      simp only [dotProduct_zero] at h2
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
      exact dotProduct_self_eq_zero.1 h2
    apply hv
    have h3 : ∑ j, v j • b j = 0 := by
      ext i
      have := congrFun h1 i
      simp only [mulVec, dotProduct, of_apply, Pi.zero_apply] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      simpa only [mul_comm] using this
    funext j
    exact Fintype.linearIndependent_iff.1 b.linearIndependent v h3 j
  · exact ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)⟩

end KernelProj

/-! ### The compression to the kernel and the normaliser -/

section Compression

variable {Q : Matrix m n ℝ}

omit [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- `Uᵀ B U` in the blocks of `U = [F | Qᵀ]`. -/
theorem transpose_fromCols_mul_mul_fromCols {k : Type*} (F : Matrix n k ℝ) (Q : Matrix m n ℝ)
    (B : Matrix n n ℝ) :
    (fromCols F Qᵀ)ᵀ * B * fromCols F Qᵀ =
      fromBlocks (Fᵀ * B * F) (Fᵀ * B * Qᵀ) (Q * B * F) (Q * B * Qᵀ) := by
  rw [transpose_fromCols, transpose_transpose, fromRows_mul, fromRows_mul_fromCols]

/-- **The determinant of the compression to `ker Q`** in a basis `F` of the kernel:
`det C · det (Fᵀ F) = det (Fᵀ P F)`. -/
theorem det_compression_kernelProj_mul {k : Type*} [Fintype k] [DecidableEq k] (e : k ⊕ m ≃ n)
    {F : Matrix n k ℝ} (hQF : Q * F = 0)
    (hQ : IsUnit (Q * Qᵀ).det) (P : Matrix n n ℝ) :
    (compression (kernelProj Q) P).det * (Fᵀ * F).det = (Fᵀ * P * F).det := by
  set Pk := kernelProj Q
  have hPkF : Pk * F = F := kernelProj_mul_of_mul_eq_zero hQF
  have hFPk : Fᵀ * Pk = Fᵀ := transpose_mul_kernelProj_of_mul_eq_zero hQF
  have hQPk : Q * Pk = 0 := mul_kernelProj hQ
  have hPkQ : Pk * Qᵀ = 0 := kernelProj_mul_transpose hQ
  have hFQ : Fᵀ * Qᵀ = 0 := by rw [← transpose_mul, hQF, transpose_zero]
  set U : Matrix n (k ⊕ m) ℝ := fromCols F Qᵀ
  have hC : Uᵀ * compression Pk P * U = fromBlocks (Fᵀ * P * F) 0 0 (Q * Qᵀ) := by
    rw [transpose_fromCols_mul_mul_fromCols]
    simp only [compression, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, ← Matrix.mul_assoc, hFPk, hQPk, hFQ]
    simp only [Matrix.mul_assoc, hPkF, hPkQ, hQF, Matrix.mul_zero]
    simp only [← Matrix.mul_assoc, Matrix.zero_mul, sub_zero, add_zero, zero_add, sub_self]
  have hUU : Uᵀ * U = fromBlocks (Fᵀ * F) 0 0 (Q * Qᵀ) := by
    rw [transpose_fromCols, transpose_transpose, fromRows_mul_fromCols, hFQ, hQF]
  have h := det_transpose_mul_mul_eq e U (compression Pk P)
  rw [hC, hUU, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁] at h
  have hq : (Q * Qᵀ).det ≠ 0 := hQ.ne_zero
  have : (Fᵀ * P * F).det = (Fᵀ * F).det * (compression Pk P).det := by
    have := h
    field_simp at this ⊢
    linarith
  rw [this, mul_comm]

/-- `Π C⁻¹ Π = F (Fᵀ P F)⁻¹ Fᵀ` for every basis `F` of `ker Q`. -/
theorem kernelProj_mul_inv_compression_mul {k : Type*} [Fintype k] [DecidableEq k] (e : k ⊕ m ≃ n)
    {F : Matrix n k ℝ} (hQF : Q * F = 0)
    (hF : IsUnit (Fᵀ * F).det) (hQ : IsUnit (Q * Qᵀ).det) {P : Matrix n n ℝ}
    (hP : IsUnit (Fᵀ * P * F).det) :
    kernelProj Q * (compression (kernelProj Q) P)⁻¹ * kernelProj Q = F * (Fᵀ * P * F)⁻¹ * Fᵀ := by
  set Pk := kernelProj Q
  have hPk : Pk = F * (Fᵀ * F)⁻¹ * Fᵀ := kernelProj_eq e hQF hF hQ
  have hPkF : Pk * F = F := kernelProj_mul_of_mul_eq_zero hQF
  have hFPk : Fᵀ * Pk = Fᵀ := transpose_mul_kernelProj_of_mul_eq_zero hQF
  have hPkPk : Pk * Pk = Pk := kernelProj_mul_self hQ
  have hinv : (compression Pk P)⁻¹ = F * (Fᵀ * P * F)⁻¹ * Fᵀ + (1 - Pk) := by
    refine inv_eq_right_inv ?_
    have h1 : Pk * P * Pk * (F * (Fᵀ * P * F)⁻¹ * Fᵀ) = Pk := by
      calc Pk * P * Pk * (F * (Fᵀ * P * F)⁻¹ * Fᵀ)
          = Pk * P * (Pk * F) * (Fᵀ * P * F)⁻¹ * Fᵀ := by simp only [Matrix.mul_assoc]
        _ = F * (Fᵀ * F)⁻¹ * ((Fᵀ * P * F) * (Fᵀ * P * F)⁻¹) * Fᵀ := by
            rw [hPkF, hPk]
            simp only [Matrix.mul_assoc]
        _ = Pk := by rw [mul_nonsing_inv _ hP, Matrix.mul_one, hPk]
    have h2 : Pk * P * Pk * (1 - Pk) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc _ Pk Pk, hPkPk, sub_self]
    have h3 : (1 - Pk) * (F * (Fᵀ * P * F)⁻¹ * Fᵀ) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPkF, sub_self]
    have h4 : (1 - Pk) * (1 - Pk) = 1 - Pk := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPkPk, sub_self,
        sub_zero]
    rw [compression, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4, add_zero,
      zero_add, add_sub_cancel]
  rw [hinv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, hPkPk, sub_self,
    Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPkF, Matrix.mul_assoc,
    hFPk]

/-- **The marginal precision** of `P` along the constraint `Q`:
`M = Hᵀ P H - Hᵀ P Π C⁻¹ Π P H`, `H = Qᵀ (Q Qᵀ)⁻¹`, `Π = kernelProj Q`,
`C = compression Π P`: the Schur complement of the form in the complement of `ker Q`, the
precision of `Q x` (the minimal energy `inf_{Q x = y} ⟨x, P x⟩ = ⟨y, M y⟩`). -/
noncomputable def marginalPrecision (P : Matrix n n ℝ) (Q : Matrix m n ℝ) : Matrix m m ℝ :=
  (Qᵀ * (Q * Qᵀ)⁻¹)ᵀ * P * (Qᵀ * (Q * Qᵀ)⁻¹) -
    (Qᵀ * (Q * Qᵀ)⁻¹)ᵀ * P * (kernelProj Q * (compression (kernelProj Q) P)⁻¹ * kernelProj Q) *
      P * (Qᵀ * (Q * Qᵀ)⁻¹)

/-- **The logarithm of the constrained Gaussian normaliser**
`∫ δ(Q x) e^{-⟨x, P x⟩/2} dx` (coarea normalization of `δ`):
`(n - m)/2 log 2π - ½ log det (Q Qᵀ) - ½ log det C`, `C` the compression of `P` to `ker Q`. -/
noncomputable def logConstrainedGaussian (P : Matrix n n ℝ) (Q : Matrix m n ℝ) : ℝ :=
  ((Fintype.card n : ℝ) - Fintype.card m) / 2 * Real.log (2 * π) - Real.log (Q * Qᵀ).det / 2 -
    Real.log (compression (kernelProj Q) P).det / 2

/-- The marginal precision in a basis `F` of `ker Q`:
`M = Hᵀ P H - Hᵀ P F (Fᵀ P F)⁻¹ Fᵀ P H`. -/
theorem marginalPrecision_eq {k : Type*} [Fintype k] [DecidableEq k] (e : k ⊕ m ≃ n)
    {F : Matrix n k ℝ} (hQF : Q * F = 0)
    (hF : IsUnit (Fᵀ * F).det) (hQ : IsUnit (Q * Qᵀ).det) {P : Matrix n n ℝ}
    (hP : IsUnit (Fᵀ * P * F).det) :
    marginalPrecision P Q = (Qᵀ * (Q * Qᵀ)⁻¹)ᵀ * P * (Qᵀ * (Q * Qᵀ)⁻¹) -
      (Qᵀ * (Q * Qᵀ)⁻¹)ᵀ * P * F * (Fᵀ * P * F)⁻¹ * Fᵀ * P * (Qᵀ * (Q * Qᵀ)⁻¹) := by
  rw [marginalPrecision, kernelProj_mul_inv_compression_mul e hQF hF hQ hP]
  simp only [Matrix.mul_assoc]

/-- **For an invertible form the marginal precision is `(Q P⁻¹ Qᵀ)⁻¹`.** -/
theorem marginalPrecision_eq_inv {P : Matrix n n ℝ} (hP : IsUnit P.det)
    (hQ : IsUnit (Q * Qᵀ).det) (hC : IsUnit (compression (kernelProj Q) P).det) :
    marginalPrecision P Q = (Q * P⁻¹ * Qᵀ)⁻¹ := by
  obtain ⟨F, hQF, hF, ⟨e⟩⟩ := exists_kernelBasis hQ
  have hFPF : IsUnit (Fᵀ * P * F).det := by
    rw [← det_compression_kernelProj_mul e hQF hQ]
    exact hC.mul hF
  set H := Qᵀ * (Q * Qᵀ)⁻¹
  set W := (Fᵀ * F)⁻¹ * Fᵀ
  have hdec : F * W + H * Q = 1 := by
    rw [← mul_inv_mul_transpose_add_eq_one e hQF hF hQ]
    simp only [W, H, Matrix.mul_assoc]
  have hQH : Q * H = 1 := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hQ]
  have hHQ : Hᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQH, transpose_one]
  have hFQ : Fᵀ * Qᵀ = 0 := by rw [← transpose_mul, hQF, transpose_zero]
  rw [marginalPrecision_eq e hQF hF hQ hFPF]
  refine (inv_eq_left_inv ?_).symm
  have hHQ' : H * Q = 1 - F * W := by rw [← hdec, add_sub_cancel_left]
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv _ hP
  have e1 : Hᵀ * P * H * (Q * P⁻¹ * Qᵀ) = 1 - Hᵀ * P * F * W * P⁻¹ * Qᵀ := by
    calc Hᵀ * P * H * (Q * P⁻¹ * Qᵀ) = Hᵀ * P * (H * Q) * P⁻¹ * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 - Hᵀ * P * F * W * P⁻¹ * Qᵀ := by
          rw [hHQ', Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
            Matrix.mul_assoc Hᵀ P P⁻¹, hPP, Matrix.mul_one, hHQ]
          simp only [Matrix.mul_assoc]
  have e2 : Hᵀ * P * F * (Fᵀ * P * F)⁻¹ * Fᵀ * P * H * (Q * P⁻¹ * Qᵀ) =
      -(Hᵀ * P * F * W * P⁻¹ * Qᵀ) := by
    calc Hᵀ * P * F * (Fᵀ * P * F)⁻¹ * Fᵀ * P * H * (Q * P⁻¹ * Qᵀ)
        = Hᵀ * P * F * (Fᵀ * P * F)⁻¹ * (Fᵀ * P * (H * Q) * P⁻¹ * Qᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = Hᵀ * P * F * (Fᵀ * P * F)⁻¹ * (-((Fᵀ * P * F) * W * P⁻¹ * Qᵀ)) := by
          congr 1
          rw [hHQ', Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
            Matrix.mul_assoc Fᵀ P P⁻¹, hPP, Matrix.mul_one, hFQ, zero_sub]
          simp only [Matrix.mul_assoc]
      _ = -(Hᵀ * P * F * W * P⁻¹ * Qᵀ) := by
          rw [Matrix.mul_neg]
          congr 1
          have h := nonsing_inv_mul _ hFPF
          simp only [Matrix.mul_assoc] at h
          have key : ∀ Y : Matrix (Fin (Fintype.card n - Fintype.card m)) m ℝ,
              (Fᵀ * (P * F))⁻¹ * (Fᵀ * (P * (F * Y))) = Y := fun Y ↦ by
            rw [show Fᵀ * (P * (F * Y)) = (Fᵀ * (P * F)) * Y by simp only [Matrix.mul_assoc],
              ← Matrix.mul_assoc, h, Matrix.one_mul]
          simp only [Matrix.mul_assoc, key]
  rw [Matrix.sub_mul, e1, e2, sub_neg_eq_add, sub_add_cancel]

/-- **Adding a form of the constraint does not change the compression**:
`compression Π (P + Qᵀ S Q) = compression Π P`. -/
theorem compression_kernelProj_add (hQ : IsUnit (Q * Qᵀ).det) (P : Matrix n n ℝ)
    (S : Matrix m m ℝ) :
    compression (kernelProj Q) (P + Qᵀ * S * Q) = compression (kernelProj Q) P := by
  rw [compression, compression, Matrix.mul_add, Matrix.add_mul]
  congr 1
  rw [show kernelProj Q * (Qᵀ * S * Q) * kernelProj Q =
      (kernelProj Q * Qᵀ) * S * (Q * kernelProj Q) by simp only [Matrix.mul_assoc],
    kernelProj_mul_transpose hQ, Matrix.zero_mul, Matrix.zero_mul, add_zero]

theorem logConstrainedGaussian_add (hQ : IsUnit (Q * Qᵀ).det) (P : Matrix n n ℝ)
    (S : Matrix m m ℝ) :
    logConstrainedGaussian (P + Qᵀ * S * Q) Q = logConstrainedGaussian P Q := by
  rw [logConstrainedGaussian, logConstrainedGaussian, compression_kernelProj_add hQ]

/-- **Adding a form of the constraint adds it to the marginal precision**:
`M(P + Qᵀ S Q, Q) = M(P, Q) + S`. -/
theorem marginalPrecision_add (hQ : IsUnit (Q * Qᵀ).det) (P : Matrix n n ℝ)
    (S : Matrix m m ℝ) :
    marginalPrecision (P + Qᵀ * S * Q) Q = marginalPrecision P Q + S := by
  have hQH : Q * (Qᵀ * (Q * Qᵀ)⁻¹) = 1 := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hQ]
  have hHQ : (Qᵀ * (Q * Qᵀ)⁻¹)ᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQH, transpose_one]
  have hQPk : Q * kernelProj Q = 0 := mul_kernelProj hQ
  have hPkQ : kernelProj Q * Qᵀ = 0 := kernelProj_mul_transpose hQ
  rw [marginalPrecision, marginalPrecision, compression_kernelProj_add hQ]
  set H := Qᵀ * (Q * Qᵀ)⁻¹
  set X := kernelProj Q * (compression (kernelProj Q) P)⁻¹ * kernelProj Q
  have hXQ : X * Qᵀ = 0 := by simp only [X, Matrix.mul_assoc, hPkQ, Matrix.mul_zero]
  have hQX : Q * X = 0 := by simp only [X, ← Matrix.mul_assoc, hQPk, Matrix.zero_mul]
  have e1 : Hᵀ * (P + Qᵀ * S * Q) * H = Hᵀ * P * H + S := by
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    rw [show Hᵀ * (Qᵀ * S * Q) * H = (Hᵀ * Qᵀ) * S * (Q * H) by simp only [Matrix.mul_assoc],
      hHQ, hQH, Matrix.one_mul, Matrix.mul_one]
  have e2 : Hᵀ * (P + Qᵀ * S * Q) * X * (P + Qᵀ * S * Q) * H = Hᵀ * P * X * P * H := by
    have h1 : Hᵀ * (P + Qᵀ * S * Q) * X = Hᵀ * P * X := by
      rw [Matrix.mul_add, Matrix.add_mul, show Hᵀ * (Qᵀ * S * Q) * X = Hᵀ * Qᵀ * S * (Q * X) by
        simp only [Matrix.mul_assoc], hQX, Matrix.mul_zero, add_zero]
    have h2 : X * (P + Qᵀ * S * Q) = X * P := by
      rw [Matrix.mul_add, show X * (Qᵀ * S * Q) = (X * Qᵀ) * S * Q by
        simp only [Matrix.mul_assoc], hXQ, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    rw [h1, Matrix.mul_assoc (Hᵀ * P) X, h2]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  abel

omit [DecidableEq n] in
/-- `Q Qᵀ` is positive definite for a surjective constraint. -/
theorem posDef_mul_transpose (hQ : IsUnit (Q * Qᵀ).det) : (Q * Qᵀ).PosDef := by
  classical
  have hinj : Function.Injective Qᵀ.mulVec := fun x y h ↦ by
    have h' := congrArg (Q *ᵥ ·) h
    simp only [mulVec_mulVec] at h'
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hQ)) h'
  have := (PosDef.one : (1 : Matrix n n ℝ).PosDef).conjTranspose_mul_mul_same hinj
  rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_one] at this

omit [DecidableEq n] in
/-- The composed constraint of two surjective constraints is surjective. -/
theorem isUnit_det_mul_mul_transpose {p : Type*} [Fintype p] [DecidableEq p]
    {Q' : Matrix p m ℝ} (hQ : IsUnit (Q * Qᵀ).det) (hQ' : IsUnit (Q' * Q'ᵀ).det) :
    IsUnit ((Q' * Q) * (Q' * Q)ᵀ).det := by
  have hinj : Function.Injective Q'ᵀ.mulVec := fun x y h ↦ by
    have h' := congrArg (Q' *ᵥ ·) h
    simp only [mulVec_mulVec] at h'
    exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hQ')) h'
  have hPD := (posDef_mul_transpose hQ).conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at hPD
  rw [transpose_mul, show Q' * Q * (Qᵀ * Q'ᵀ) = Q' * (Q * Qᵀ) * Q'ᵀ by
    simp only [Matrix.mul_assoc]]
  exact hPD.det_pos.ne'.isUnit

/-- **The normaliser of an invertible form**: `det C · det (Q Qᵀ) = det P · det (Q P⁻¹ Qᵀ)`. -/
theorem det_compression_kernelProj_mul_det {P : Matrix n n ℝ} (hP : IsUnit P.det)
    (hQ : IsUnit (Q * Qᵀ).det) :
    (compression (kernelProj Q) P).det * (Q * Qᵀ).det = P.det * (Q * P⁻¹ * Qᵀ).det := by
  obtain ⟨F, hQF, hF, ⟨e⟩⟩ := exists_kernelBasis hQ
  have h1 := det_compression_kernelProj_mul e hQF hQ P
  have h2 := det_transpose_mul_mul_mul_det_eq e hQF hF hQ hP
  rw [← h1] at h2
  have hf : (Fᵀ * F).det ≠ 0 := hF.ne_zero
  have : (compression (kernelProj Q) P).det * (Q * Qᵀ).det * (Fᵀ * F).det =
      P.det * (Q * P⁻¹ * Qᵀ).det * (Fᵀ * F).det := by linear_combination h2
  exact mul_right_cancel₀ hf this

/-- **The constrained normaliser of an invertible form** (RS10 (3.1)):
`log Z(P, Q) = (n - m)/2 log 2π - ½ log det P - ½ log det (Q P⁻¹ Qᵀ)`. -/
theorem logConstrainedGaussian_eq_of_isUnit {P : Matrix n n ℝ} (hP : IsUnit P.det)
    (hQ : IsUnit (Q * Qᵀ).det) (hC : IsUnit (compression (kernelProj Q) P).det) :
    logConstrainedGaussian P Q =
      ((Fintype.card n : ℝ) - Fintype.card m) / 2 * Real.log (2 * π) - Real.log P.det / 2 -
        Real.log (Q * P⁻¹ * Qᵀ).det / 2 := by
  have h := det_compression_kernelProj_mul_det hP hQ
  have hS : (Q * P⁻¹ * Qᵀ).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact (hC.mul hQ).ne_zero h
  have hlog := congrArg Real.log h
  rw [Real.log_mul hC.ne_zero hQ.ne_zero, Real.log_mul hP.ne_zero hS] at hlog
  rw [logConstrainedGaussian]
  linear_combination (-1 / 2 : ℝ) * hlog

/-- **Exact composition of constrained normalisers, determinant form**: for surjective `Q`,
`Q'` and `P` nondegenerate on `ker Q`,
`det C(P, Q' Q) · det ((Q' Q)(Q' Q)ᵀ) = det C(P, Q) · det C(M, Q') · det (Q Qᵀ) · det (Q' Q'ᵀ)`,
`M = marginalPrecision P Q`. -/
theorem det_compression_kernelProj_mul_comp {p : Type*} [Fintype p] [DecidableEq p]
    {Q' : Matrix p m ℝ} (hQ : IsUnit (Q * Qᵀ).det) (hQ' : IsUnit (Q' * Q'ᵀ).det)
    {P : Matrix n n ℝ} (hC : IsUnit (compression (kernelProj Q) P).det) :
    (compression (kernelProj (Q' * Q)) P).det * ((Q' * Q) * (Q' * Q)ᵀ).det =
      (compression (kernelProj Q) P).det *
        (compression (kernelProj Q') (marginalPrecision P Q)).det * (Q * Qᵀ).det *
          (Q' * Q'ᵀ).det := by
  obtain ⟨F, hQF, hF, ⟨e⟩⟩ := exists_kernelBasis hQ
  obtain ⟨G, hQG, hG, ⟨e'⟩⟩ := exists_kernelBasis hQ'
  have hFPF : IsUnit (Fᵀ * P * F).det := by
    rw [← det_compression_kernelProj_mul e hQF hQ]
    exact hC.mul hF
  set H := Qᵀ * (Q * Qᵀ)⁻¹ with hH
  have hQH : Q * H = 1 := by rw [hH, ← Matrix.mul_assoc, mul_nonsing_inv _ hQ]
  have hFH : Fᵀ * H = 0 := by
    rw [hH, ← Matrix.mul_assoc, ← transpose_mul, hQF, transpose_zero, Matrix.zero_mul]
  have hHF : Hᵀ * F = 0 := by rw [← transpose_transpose (Hᵀ * F), transpose_mul,
    transpose_transpose, hFH, transpose_zero]
  have hHH : Hᵀ * H = (Q * Qᵀ)⁻¹ := by
    rw [hH, transpose_mul, transpose_nonsing_inv, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q, mul_nonsing_inv _ hQ, Matrix.mul_one]
  set U := fromCols F (H * G)
  have hU : Q' * Q * U = 0 := by
    rw [mul_fromCols, Matrix.mul_assoc, hQF, Matrix.mul_zero, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q, hQH, Matrix.one_mul, hQG, fromCols_zero]
  have e'' := (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) e').trans e)
  have h1 := det_compression_kernelProj_mul e'' hU (isUnit_det_mul_mul_transpose hQ hQ') P
  have b12 : Fᵀ * (H * G) = 0 := by rw [← Matrix.mul_assoc, hFH, Matrix.zero_mul]
  have b21 : (H * G)ᵀ * F = 0 := by rw [transpose_mul, Matrix.mul_assoc, hHF, Matrix.mul_zero]
  have b22 : (H * G)ᵀ * (H * G) = Gᵀ * (Q * Qᵀ)⁻¹ * G := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ, hHH, ← Matrix.mul_assoc]
  have hUU : Uᵀ * U = fromBlocks (Fᵀ * F) 0 0 (Gᵀ * (Q * Qᵀ)⁻¹ * G) := by
    rw [transpose_fromCols, fromRows_mul_fromCols, b12, b21, b22]
  have hUPU : Uᵀ * P * U = fromBlocks (Fᵀ * P * F) (Fᵀ * P * (H * G))
      ((H * G)ᵀ * P * F) ((H * G)ᵀ * P * (H * G)) := by
    rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
  let : Invertible (Fᵀ * P * F) := invertibleOfIsUnitDet _ hFPF
  have hM : (H * G)ᵀ * P * (H * G) - (H * G)ᵀ * P * F * ⅟(Fᵀ * P * F) * (Fᵀ * P * (H * G)) =
      Gᵀ * marginalPrecision P Q * G := by
    rw [marginalPrecision_eq e hQF hF hQ hFPF, ← hH, invOf_eq_nonsing_inv, transpose_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hdetUPU : (Uᵀ * P * U).det = (Fᵀ * P * F).det * (Gᵀ * marginalPrecision P Q * G).det := by
    rw [hUPU, det_fromBlocks₁₁, hM]
  have h2 := det_compression_kernelProj_mul e hQF hQ P
  have h3 := det_compression_kernelProj_mul e' hQG hQ' (marginalPrecision P Q)
  have hQinv : IsUnit (Q * Qᵀ)⁻¹.det := by
    rw [det_nonsing_inv]
    exact hQ.ringInverse
  have h4 := det_transpose_mul_mul_mul_det_eq e' hQG hG hQ' hQinv
  rw [nonsing_inv_nonsing_inv _ hQ, det_nonsing_inv, Ring.inverse_eq_inv'] at h4
  rw [hUU, det_fromBlocks_zero₂₁, hdetUPU, ← h2, ← h3] at h1
  have hq : (Q * Qᵀ).det ≠ 0 := hQ.ne_zero
  have hf : (Fᵀ * F).det ≠ 0 := hF.ne_zero
  have hg : (Gᵀ * G).det ≠ 0 := hG.ne_zero
  have hr : Q' * Q * (Q' * Q)ᵀ = Q' * (Q * Qᵀ) * Q'ᵀ := by
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hr]
  set c := (compression (kernelProj (Q' * Q)) P).det
  set a := (compression (kernelProj Q) P).det
  set b := (compression (kernelProj Q') (marginalPrecision P Q)).det
  set j := (Gᵀ * (Q * Qᵀ)⁻¹ * G).det
  set r := (Q' * (Q * Qᵀ) * Q'ᵀ).det
  -- `c f j = a f b g` and `j q' = q⁻¹ g r`
  have e1 : c * j = a * b * (Gᵀ * G).det := by
    have : (Fᵀ * F).det * (c * j) = (Fᵀ * F).det * (a * b * (Gᵀ * G).det) := by
      linear_combination h1
    exact mul_left_cancel₀ hf this
  have e2 : c * r * (Gᵀ * G).det = a * b * (Q * Qᵀ).det * (Q' * Q'ᵀ).det * (Gᵀ * G).det := by
    have h5 : c * (j * (Q' * Q'ᵀ).det) * (Q * Qᵀ).det =
        a * b * (Gᵀ * G).det * (Q' * Q'ᵀ).det * (Q * Qᵀ).det := by
      rw [← mul_assoc c, e1]
    rw [h4] at h5
    have h6 : c * ((Q * Qᵀ).det⁻¹ * (Gᵀ * G).det * r) * (Q * Qᵀ).det = c * r * (Gᵀ * G).det := by
      rw [show c * ((Q * Qᵀ).det⁻¹ * (Gᵀ * G).det * r) * (Q * Qᵀ).det =
        c * r * (Gᵀ * G).det * ((Q * Qᵀ).det⁻¹ * (Q * Qᵀ).det) by ring, inv_mul_cancel₀ hq,
        mul_one]
    rw [← h6, h5]
    ring
  exact mul_right_cancel₀ hg e2

/-- **Exact composition of constrained normalisers** (RS7 Proposition 6.2): for surjective `Q`,
`Q'`, `P` nondegenerate on `ker Q` and `M = marginalPrecision P Q` nondegenerate on `ker Q'`,
`log Z(P, Q' Q) = log Z(P, Q) + log Z(M, Q')`. -/
theorem logConstrainedGaussian_mul {p : Type*} [Fintype p] [DecidableEq p]
    {Q' : Matrix p m ℝ} (hQ : IsUnit (Q * Qᵀ).det) (hQ' : IsUnit (Q' * Q'ᵀ).det)
    {P : Matrix n n ℝ} (hC : IsUnit (compression (kernelProj Q) P).det)
    (hC' : IsUnit (compression (kernelProj Q') (marginalPrecision P Q)).det) :
    logConstrainedGaussian P (Q' * Q) =
      logConstrainedGaussian P Q + logConstrainedGaussian (marginalPrecision P Q) Q' := by
  have h := det_compression_kernelProj_mul_comp hQ hQ' hC
  have hr := isUnit_det_mul_mul_transpose hQ hQ'
  have hc : (compression (kernelProj (Q' * Q)) P).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact (((hC.mul hC').mul hQ).mul hQ').ne_zero h.symm
  have hlog := congrArg Real.log h
  rw [Real.log_mul hc hr.ne_zero, Real.log_mul ((hC.mul hC').mul hQ).ne_zero hQ'.ne_zero,
    Real.log_mul (hC.mul hC').ne_zero hQ.ne_zero, Real.log_mul hC.ne_zero hC'.ne_zero] at hlog
  simp only [logConstrainedGaussian]
  linear_combination (-1 / 2 : ℝ) * hlog

end Compression

end Matrix
