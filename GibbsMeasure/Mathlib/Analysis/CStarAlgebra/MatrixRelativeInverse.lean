/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.MatrixLowerBound

/-!
# Inverses of relative perturbations and of diagonal conjugates in `L²`

For an invertible matrix `A`, a matrix `B` with `‖A⁻¹ (B - A)‖ ≤ 1/2` in the `L²` operator norm is
invertible with `‖B⁻¹‖ ≤ 2 ‖A⁻¹‖`
(`Matrix.isUnit_det_and_l2_opNorm_inv_le_of_l2_opNorm_inv_mul_sub_le`), and the conjugate
`diag(u) A diag(u⁻¹)` by a diagonal of unit modulus is invertible with an inverse of the norm of
`A⁻¹` at most (`Matrix.isUnit_det_and_l2_opNorm_inv_diagonal_mul_mul_diagonal_le`).

Searched: Mathlib `d13f23b7` has the Neumann series in complete normed rings
(`NormedRing.inverse_add`, `NormedRing.inverse_one_sub`, asymptotic bounds only) and
`Matrix.l2_opNorm_diagonal`, but no bound of `‖B⁻¹‖` by the relative perturbation `A⁻¹ (B - A)`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The inverse of a relative perturbation**: if `A` is invertible and `‖A⁻¹ (B - A)‖ ≤ 1/2` in
the `L²` operator norm, then `B = A (1 + A⁻¹ (B - A))` is invertible and `‖B⁻¹‖ ≤ 2 ‖A⁻¹‖`. -/
theorem isUnit_det_and_l2_opNorm_inv_le_of_l2_opNorm_inv_mul_sub_le {A B : Matrix n n 𝕜}
    (hA : IsUnit A.det) (h : ‖A⁻¹ * (B - A)‖ ≤ 1 / 2) : IsUnit B.det ∧ ‖B⁻¹‖ ≤ 2 * ‖A⁻¹‖ := by
  have hB : B = A * (1 + A⁻¹ * (B - A)) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_nonsing_inv _ hA, one_mul, add_sub_cancel]
  obtain ⟨h1, h2⟩ := isUnit_and_l2_opNorm_inv_le_of_l2_opNorm_sub_le
    (A := (1 : Matrix n n 𝕜)) (B := 1 + A⁻¹ * (B - A)) zero_le_one (fun v ↦ by simp)
    (by rw [add_sub_cancel_left, mul_one]; exact h)
  have hdet : IsUnit (1 + A⁻¹ * (B - A)).det := (isUnit_iff_isUnit_det _).1 h1
  refine ⟨?_, ?_⟩
  · rw [hB, det_mul]
    exact hA.mul hdet
  · rw [hB, Matrix.mul_inv_rev]
    calc ‖(1 + A⁻¹ * (B - A))⁻¹ * A⁻¹‖ ≤ ‖(1 + A⁻¹ * (B - A))⁻¹‖ * ‖A⁻¹‖ :=
          l2_opNorm_mul _ _
      _ ≤ 2 * 1 * ‖A⁻¹‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = 2 * ‖A⁻¹‖ := by ring

/-- **Conjugation by a diagonal of unit modulus**: for units `u i` with `‖u i‖ = 1` and an
invertible `A`, the matrix `diag(u) A diag(u⁻¹)` is invertible, its inverse is
`diag(u) A⁻¹ diag(u⁻¹)`, and `‖A⁻¹‖ ≤ K` gives the same bound for it. -/
theorem isUnit_det_and_l2_opNorm_inv_diagonal_mul_mul_diagonal_le {u : n → 𝕜ˣ}
    (hu : ∀ i, ‖(u i : 𝕜)‖ = 1) {A : Matrix n n 𝕜} (hA : IsUnit A.det) {K : ℝ}
    (hK : ‖A⁻¹‖ ≤ K) :
    IsUnit (diagonal (fun i ↦ (u i : 𝕜)) * A * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜))).det ∧
      ‖(diagonal (fun i ↦ (u i : 𝕜)) * A * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)))⁻¹‖ ≤ K := by
  have hd : ∀ v : n → 𝕜ˣ, IsUnit (diagonal fun i ↦ (v i : 𝕜)).det := fun v ↦ by
    rw [det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun i _ ↦ (v i).ne_zero).isUnit
  have hQP : diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)) * diagonal (fun i ↦ (u i : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [Units.inv_mul]
    exact diagonal_one
  have hPQ : diagonal (fun i ↦ (u i : 𝕜)) * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [Units.mul_inv]
    exact diagonal_one
  have hinv : (diagonal (fun i ↦ (u i : 𝕜)) * A * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)))⁻¹ =
      diagonal (fun i ↦ (u i : 𝕜)) * A⁻¹ * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)) := by
    refine inv_eq_left_inv ?_
    calc diagonal (fun i ↦ (u i : 𝕜)) * A⁻¹ * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)) *
          (diagonal (fun i ↦ (u i : 𝕜)) * A * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)))
        = diagonal (fun i ↦ (u i : 𝕜)) * (A⁻¹ * (diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)) *
          diagonal (fun i ↦ (u i : 𝕜))) * A) * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜)) := by
          simp only [mul_assoc]
      _ = 1 := by rw [hQP, mul_one, nonsing_inv_mul _ hA, mul_one, hPQ]
  have hP1 : ‖(diagonal fun i ↦ (u i : 𝕜) : Matrix n n 𝕜)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (hu i).le
  have hQ1 : ‖(diagonal fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜) : Matrix n n 𝕜)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    rw [Units.val_inv_eq_inv_val, norm_inv, hu i, inv_one]
  refine ⟨?_, ?_⟩
  · rw [det_mul, det_mul]
    exact ((hd u).mul hA).mul (hd fun i ↦ (u i)⁻¹)
  · rw [hinv]
    calc ‖diagonal (fun i ↦ (u i : 𝕜)) * A⁻¹ * diagonal (fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜))‖
        ≤ ‖diagonal (fun i ↦ (u i : 𝕜)) * A⁻¹‖ *
          ‖(diagonal fun i ↦ (((u i)⁻¹ : 𝕜ˣ) : 𝕜) : Matrix n n 𝕜)‖ := l2_opNorm_mul _ _
      _ ≤ (‖(diagonal fun i ↦ (u i : 𝕜) : Matrix n n 𝕜)‖ * ‖A⁻¹‖) * 1 :=
          mul_le_mul (l2_opNorm_mul _ _) hQ1 (norm_nonneg _) (by positivity)
      _ ≤ (1 * K) * 1 := mul_le_mul_of_nonneg_right
          (mul_le_mul hP1 hK (norm_nonneg _) zero_le_one) zero_le_one
      _ = K := by ring

end Matrix
