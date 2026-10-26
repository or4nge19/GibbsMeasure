/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.Matrix.OrthogonalProjections

/-!
# Operator norms of block compression

For equal block sizes, the norm of the block average times the norm of its reverse is at most
one. Their different fine and coarse normalizations cancel, so `Q A Q♯` has norm at most `‖A‖`.
The phases may be arbitrary circle-valued functions.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {V B s : Type*} [Fintype V] [DecidableEq V] [Fintype B] [Fintype s]
  [DecidableEq B] [DecidableEq s]
  (β : V → B) (φ : V → Circle)

/-- Equal nonempty blocks make the average and lift have reciprocal operator norms. The
inequality also covers an empty coarse or spin index type. -/
theorem l2_opNorm_blockAverage_mul_l2_opNorm_blockLift_le {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) :
    ‖blockAverage (s := s) β φ‖ * ‖blockLift (s := s) β φ‖ ≤ 1 := by
  have hβ : Function.Surjective β := by
    intro e
    have hpos : 0 < #{v | β v = e} := by rw [hN]; exact Nat.pos_of_ne_zero hN0
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hL : blockLift (s := s) β φ = (N : ℂ) • (blockAverage β φ)ᴴ := by
    rw [conjTranspose_blockAverage β φ hN, smul_smul, mul_inv_cancel₀ hNc, one_smul]
  have hQQ : blockAverage (s := s) β φ * (blockAverage β φ)ᴴ =
      (N : ℂ)⁻¹ • (1 : Matrix (B × s) (B × s) ℂ) := by
    rw [conjTranspose_blockAverage β φ hN, Matrix.mul_smul,
      blockAverage_mul_blockLift β φ hβ]
  have hnorm := l2_opNorm_conjTranspose_mul_self (blockAverage (s := s) β φ)ᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, hQQ, norm_smul,
    norm_inv, Complex.norm_natCast] at hnorm
  rw [hL, norm_smul, Complex.norm_natCast, l2_opNorm_conjTranspose]
  calc
    _ = (N : ℝ) * (‖blockAverage (s := s) β φ‖ * ‖blockAverage (s := s) β φ‖) := by ring
    _ = ‖(1 : Matrix (B × s) (B × s) ℂ)‖ := by
      rw [← hnorm, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN0), one_mul]
    _ ≤ 1 := l2_opNorm_one_le

/-- Compressing a fine matrix between the native block average and lift is contractive. -/
theorem l2_opNorm_blockAverage_mul_mul_blockLift_le {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) (A : Matrix (V × s) (V × s) ℂ) :
    ‖blockAverage β φ * A * blockLift (s := s) β φ‖ ≤ ‖A‖ := by
  calc
    _ ≤ (‖blockAverage (s := s) β φ‖ * ‖A‖) * ‖blockLift (s := s) β φ‖ :=
      (l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ = (‖blockAverage (s := s) β φ‖ * ‖blockLift (s := s) β φ‖) * ‖A‖ := by ring
    _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right
      (l2_opNorm_blockAverage_mul_l2_opNorm_blockLift_le β φ hN0 hN) (norm_nonneg _)
    _ = ‖A‖ := one_mul _

omit [Fintype B] [DecidableEq V] in
/-- A block mean gains the inverse square root of the block size from its local `L²` norm,
uniformly in all circle-valued phases. -/
theorem norm_blockMean_mulVec_apply_le (v : V × s → ℂ) (t : V × s) :
    ‖(blockMean β φ *ᵥ v) t‖ ≤ √((#{v' | β v' = β t.1} : ℝ)⁻¹) *
      √(∑ z ∈ {z | β z.1 = β t.1}, ‖v z‖ ^ 2) := by
  have hrow : ∀ z ∉ ({z | β z.1 = β t.1} : Finset (V × s)), blockMean β φ t z = 0 := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    simp only [blockMean_apply, ite_eq_right_iff]
    exact fun h ↦ (hz h.1.symm).elim
  have hdiag : RCLike.re (blockMean (s := s) β φ t t) =
      (#{v' | β v' = β t.1} : ℝ)⁻¹ := by
    have hφ : starRingEnd ℂ (φ t.1 : ℂ) * (φ t.1 : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    simp [blockMean_apply, hφ]
  have h := norm_mulVec_apply_le_of_row_support hrow v
  rwa [sum_norm_apply_sq_eq_re_apply (isHermitian_blockMean β φ)
    (blockMean_mul_self β φ), hdiag] at h

end AffineSignedPerm
