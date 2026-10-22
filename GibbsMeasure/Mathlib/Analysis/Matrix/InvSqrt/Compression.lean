/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.InvSqrt.Decay
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The inverse square root of a form on a subspace

Let `P` be an orthogonal projection (`Pᵀ = P`, `P P = P`) and `A` a real symmetric matrix that is
coercive on the range of `P`, `t₀ ‖v‖² ≤ ⟨v, A v⟩` for `P v = v`. The **compression**
`T = P A P + (1 - P)` (`Matrix.compression`) is `A` on `ran P` and the identity on `ker P`. It is
positive definite, `T ≥ min t₀ 1` (`Matrix.posSemidef_compression_sub`), and it commutes with `P`.
Its inverse square root `S = T^{-1/2}` (`cfc (fun t ↦ (√t)⁻¹) T`) commutes with `P`
(`Matrix.commute_compressionInvSqrt`), and `S P` is the inverse square root of the form on `ran P`:

  `(S P) (P A P) (S P) = P` (`Matrix.compressionInvSqrt_mul_conj`).

So a covariance `(A|_{ran P})⁻¹` given on a subspace by its form has the square root `S P`, a
matrix on the whole space, and the kernel bounds of `S`
(`Matrix.abs_cfc_inv_sqrt_apply_le_of_defect` for a local `T`) pass to `S P` with those of `P`.
This is how the positive square root of the fluctuation covariance is taken on a gauge slice
without choosing a basis of it.
-/

@[expose] public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (P A) in
/-- **The compression** `P A P + (1 - P)` of `A` to the range of `P`. -/
def compression (P A : Matrix n n ℝ) : Matrix n n ℝ := P * A * P + (1 - P)

variable {P A : Matrix n n ℝ}

theorem commute_compression (hP : P * P = P) : Commute (compression P A) P := by
  unfold compression
  change (P * A * P + (1 - P)) * P = P * (P * A * P + (1 - P))
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc, hP]
  simp only [← Matrix.mul_assoc, hP, sub_self]

omit [DecidableEq n] in
theorem dotProduct_mulVec_sub_mulVec_self (hPt : Pᵀ = P) (hP : P * P = P) (v : n → ℝ) :
    (P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) = 0 := by
  have key : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    calc (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = (v ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ v) := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
      _ = v ⬝ᵥ (P *ᵥ v) := by rw [hPt, mulVec_mulVec, hP]
  rw [dotProduct_sub, key, dotProduct_comm, sub_self]

/-- **The compression is coercive**: `min t₀ 1 ‖v‖² ≤ ⟨v, T v⟩` if `A ≥ t₀` on `ran P`. -/
theorem mul_dotProduct_le_dotProduct_compression_mulVec (hPt : Pᵀ = P) (hP : P * P = P)
    {t₀ : ℝ} (hA : ∀ v, P *ᵥ v = v → t₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (v : n → ℝ) :
    min t₀ 1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (compression P A *ᵥ v) := by
  set u := P *ᵥ v
  set w := v - P *ᵥ v
  have hu : P *ᵥ u = u := by simp only [u, mulVec_mulVec, hP]
  have hw : P *ᵥ w = 0 := by simp only [w, mulVec_sub, mulVec_mulVec, hP, sub_self]
  have hv : v = u + w := by simp [u, w]
  have huw : u ⬝ᵥ w = 0 := dotProduct_mulVec_sub_mulVec_self hPt hP v
  have hT : compression P A *ᵥ v = P *ᵥ (A *ᵥ u) + w := by
    simp only [compression, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, u, w]
  have h1 : v ⬝ᵥ (P *ᵥ (A *ᵥ u)) = u ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt]
  have h2 : v ⬝ᵥ w = w ⬝ᵥ w := by
    rw [hv, add_dotProduct, huw, zero_add]
  have hvv : v ⬝ᵥ v = u ⬝ᵥ u + w ⬝ᵥ w := by
    rw [hv, add_dotProduct, dotProduct_add, dotProduct_add, huw, dotProduct_comm w u, huw]
    ring
  have huu : 0 ≤ u ⬝ᵥ u := dotProduct_self_star_nonneg u
  have hww : 0 ≤ w ⬝ᵥ w := dotProduct_self_star_nonneg w
  rw [hT, dotProduct_add, h1, h2, hvv]
  have := hA u hu
  have hm1 : min t₀ 1 ≤ t₀ := min_le_left _ _
  have hm2 : min t₀ 1 ≤ 1 := min_le_right _ _
  nlinarith [mul_le_mul_of_nonneg_right hm1 huu, mul_le_mul_of_nonneg_right hm2 hww]

theorem transpose_compression (hPt : Pᵀ = P) (hAt : Aᵀ = A) :
    (compression P A)ᵀ = compression P A := by
  simp only [compression, transpose_add, transpose_sub, transpose_one, transpose_mul, hPt, hAt,
    Matrix.mul_assoc]

/-- **The compression is at least `min t₀ 1`** in the order of `Matrix.PosSemidef`. -/
theorem posSemidef_compression_sub (hPt : Pᵀ = P) (hP : P * P = P) (hAt : Aᵀ = A) {t₀ : ℝ}
    (hA : ∀ v, P *ᵥ v = v → t₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    (compression P A - min t₀ 1 • 1).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
      transpose_one, transpose_compression hPt hAt]
  · have h := mul_dotProduct_le_dotProduct_compression_mulVec hPt hP hA v
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    linarith

variable (P A) in
/-- The inverse square root `T^{-1/2}` of the compression. -/
noncomputable def compressionInvSqrt : Matrix n n ℝ := cfc (fun t : ℝ ↦ (√t)⁻¹) (compression P A)

theorem commute_compressionInvSqrt (hP : P * P = P) : Commute (compressionInvSqrt P A) P :=
  Commute.cfc_real (commute_compression hP) _

theorem compressionInvSqrt_mul_self_mul_compression (hPt : Pᵀ = P) (hP : P * P = P)
    (hAt : Aᵀ = A) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hA : ∀ v, P *ᵥ v = v → t₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    compressionInvSqrt P A * compressionInvSqrt P A * compression P A = 1 := by
  have hPD : (compression P A).PosDef :=
    posDef_of_posSemidef_sub_smul_one (lt_min ht₀ one_pos)
      (posSemidef_compression_sub hPt hP hAt hA)
  have hspec : ∀ t ∈ spectrum ℝ (compression P A), 0 < t := by
    rw [hPD.1.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hPD.eigenvalues_pos i
  have hcont : ContinuousOn (fun t : ℝ ↦ (√t)⁻¹) (spectrum ℝ (compression P A)) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun t ht ↦ (Real.sqrt_pos.2 (hspec t ht)).ne'
  have hsa : IsSelfAdjoint (compression P A) := hPD.1
  rw [compressionInvSqrt, ← cfc_mul _ _ (compression P A) hcont hcont]
  conv_lhs => rhs; rw [← cfc_id' ℝ (compression P A) hsa]
  rw [← cfc_mul (fun x ↦ (√x)⁻¹ * (√x)⁻¹) (fun x ↦ x) (compression P A) (hcont.mul hcont)
    (continuousOn_id' _), ← cfc_one ℝ (compression P A) hsa]
  refine cfc_congr fun t ht ↦ ?_
  have h := hspec t ht
  have hs : (√t) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  simp only [Pi.one_apply]
  field_simp
  rw [Real.sq_sqrt h.le]

/-- **The inverse square root of a form on a subspace**: `S = T^{-1/2}` of the compression
`T = P A P + (1 - P)` satisfies `(S P) (P A P) (S P) = P`. -/
theorem compressionInvSqrt_mul_conj (hPt : Pᵀ = P) (hP : P * P = P) (hAt : Aᵀ = A) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hA : ∀ v, P *ᵥ v = v → t₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    compressionInvSqrt P A * P * (P * A * P) * (compressionInvSqrt P A * P) = P := by
  set S := compressionInvSqrt P A
  set T := compression P A
  have hSP : S * P = P * S := commute_compressionInvSqrt hP
  have hTP : T * P = P * T := commute_compression hP
  have hST : S * T = T * S := Commute.cfc_real (Commute.refl T) _
  have hSST : S * S * T = 1 := compressionInvSqrt_mul_self_mul_compression hPt hP hAt ht₀ hA
  have hPAP : P * A * P = T - (1 - P) := by
    simp only [T, compression]
    abel
  have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have key : S * P * T * (S * P) = S * S * T * (P * P) := by
    calc S * P * T * (S * P) = S * ((P * T) * (S * P)) := by simp only [Matrix.mul_assoc]
      _ = S * (T * (P * S) * P) := by rw [← hTP]; simp only [Matrix.mul_assoc]
      _ = S * (T * (S * P) * P) := by rw [← hSP]
      _ = S * ((T * S) * P * P) := by simp only [Matrix.mul_assoc]
      _ = S * ((S * T) * P * P) := by rw [← hST]
      _ = S * S * T * (P * P) := by simp only [Matrix.mul_assoc]
  rw [hPAP]
  calc S * P * (T - (1 - P)) * (S * P) = S * P * T * (S * P) - S * (P * (1 - P)) * (S * P) := by
        noncomm_ring
    _ = S * P * T * (S * P) := by rw [hP1, mul_zero, zero_mul, sub_zero]
    _ = P := by rw [key, hSST, hP, one_mul]

/-- The inverse square root of the compression is symmetric. -/
theorem transpose_compressionInvSqrt : (compressionInvSqrt P A)ᵀ = compressionInvSqrt P A := by
  have h : IsSelfAdjoint (compressionInvSqrt P A) := IsSelfAdjoint.cfc
  rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- **`S P` is the inverse square root of `A` on `ran P`**: `(S P) A (S P) = P`. -/
theorem compressionInvSqrt_mul_mul_conj (hPt : Pᵀ = P) (hP : P * P = P) (hAt : Aᵀ = A)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hA : ∀ v, P *ᵥ v = v → t₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    compressionInvSqrt P A * P * A * (compressionInvSqrt P A * P) = P := by
  have h := compressionInvSqrt_mul_conj hPt hP hAt ht₀ hA
  have hSP : compressionInvSqrt P A * P = P * compressionInvSqrt P A :=
    commute_compressionInvSqrt hP
  have e1 : compressionInvSqrt P A * P * P = compressionInvSqrt P A * P := by
    rw [Matrix.mul_assoc, hP]
  have e2 : P * (compressionInvSqrt P A * P) = compressionInvSqrt P A * P := by
    rw [hSP, ← Matrix.mul_assoc, hP]
  calc compressionInvSqrt P A * P * A * (compressionInvSqrt P A * P)
      = compressionInvSqrt P A * P * P * A * (P * (compressionInvSqrt P A * P)) := by
        rw [e1, e2]
    _ = compressionInvSqrt P A * P * (P * A * P) * (compressionInvSqrt P A * P) := by
        simp only [Matrix.mul_assoc]
    _ = P := h

end Matrix
