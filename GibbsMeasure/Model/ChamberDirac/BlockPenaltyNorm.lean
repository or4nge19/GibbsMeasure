/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockPenalty
public import GibbsMeasure.Model.ChamberDirac.BlockMeanNorm
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.MatrixLowerBound

/-!
# Covariance bounds for real chamber connections

Strict accretivity of the native chamber operator gives its inverse norm bound. For equal block
sizes, contractivity of block compression then gives `‖(Dᵇˡ)⁻¹‖ ≤ b⁻¹ + m⁻¹`, where
`m = M - (ρ / 2) ∑ w`. This holds for every circle-valued link field and averaging phase, without
a small-field restriction or Clifford relations. The row bound is over coarse indices only.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- Every real connection has the massive chamber inverse bound. -/
theorem l2_opNorm_inv_chamberDirac_le {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    ‖(chamberDirac p γ w ρ M u)⁻¹‖ ≤ (M - ρ / 2 * ∑ i, w i)⁻¹ := by
  apply l2_opNorm_inv_le_of_mul_re_dotProduct_le hm
  intro v
  rw [← re_star_dotProduct_self]
  exact mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec p u w ρ M hγ hρ hw v

variable {B : Type*} [DecidableEq B] [Fintype B]
  (β : X × SignedPerm (Fin (n + 1)) → B) (φ : X × SignedPerm (Fin (n + 1)) → Circle)

/-- Positive mass and penalty make the coarse chamber matrix invertible at every real
connection, including partitions with empty fibres. -/
theorem isUnit_blockPenaltyDirac {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 < b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    IsUnit (blockPenaltyDirac p w ρ M β φ γ u b) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_blockPenaltyDirac p w ρ M β φ hγ hρ hw hm hb.le]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb.ne'))
      (det_chamberDirac_ne_zero p w ρ M hγ hρ hw hm u))
    ((isUnit_iff_isUnit_det _).mp
      (isUnit_chamberDirac_add_smul_blockMean p w ρ M β φ hγ hρ hw hm hb.le u)).ne_zero

/-- Equal block sizes cancel from the norm of the coarse covariance. -/
theorem l2_opNorm_inv_blockPenaltyDirac_le {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 < b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    ‖(blockPenaltyDirac p w ρ M β φ γ u b)⁻¹‖ ≤ b⁻¹ + (M - ρ / 2 * ∑ i, w i)⁻¹ := by
  rw [inv_blockPenaltyDirac p w ρ M β φ hγ hρ hw hm hb]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hb.le) l2_opNorm_one_le
  · exact (l2_opNorm_blockAverage_mul_mul_blockLift_le β φ hN0 hN _).trans
      (l2_opNorm_inv_chamberDirac_le p w ρ M hγ hρ hw hm u)

/-- The covariance row bound contains the number of coarse spinor components, independently
of the number of sites in a block. -/
theorem sum_norm_inv_blockPenaltyDirac_apply_le {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 < b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (a : B × s) :
    ∑ a', ‖(blockPenaltyDirac p w ρ M β φ γ u b)⁻¹ a a'‖ ≤
      Fintype.card (B × s) * (b⁻¹ + (M - ρ / 2 * ∑ i, w i)⁻¹) := by
  calc
    _ ≤ ∑ _a' : B × s, (b⁻¹ + (M - ρ / 2 * ∑ i, w i)⁻¹) :=
      sum_le_sum fun a' _ ↦ (norm_apply_le_l2_opNorm _ a a').trans
        (l2_opNorm_inv_blockPenaltyDirac_le p w ρ M β φ hN0 hN hγ hρ hw hm hb u)
    _ = _ := by simp [mul_add]

end AffineSignedPerm
