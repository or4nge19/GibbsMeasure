/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellBloch
public import GibbsMeasure.Model.ChamberDirac.BlockPenalty

/-!
# The doubled-spin block torus determinant

For `γ = diag (σ, -σ)`, the block torus operator has two adjoint spin blocks. Its determinant
is the squared norm of the determinant for `σ`, without any spectral assumption.
-/

@[expose] public section

noncomputable section

open Matrix Finset Complex

namespace AffineSignedPerm

variable {n ℓ J : ℕ} [NeZero ℓ] [NeZero J] {s : Type*} [Fintype s] [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J)))
  (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ) (θ : Fin (n + 1) → ℝ)
  {σ : Fin (n + 1) → Matrix s s ℂ}

omit [Fintype s] in
/-- Doubled spins split the block torus operator into a matrix and its adjoint. -/
theorem reindex_blockTorusOperator_fromBlocks_neg (hσ : ∀ ν, (σ ν).IsHermitian) :
    let e := Equiv.prodSumDistrib
      ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) s s
    reindex e e (blockTorusOperator p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ μ b θ) =
      fromBlocks (blockTorusOperator p σ w ρ μ b θ) 0 0
        (blockTorusOperator p σ w ρ μ b θ)ᴴ := by
  let e := Equiv.prodSumDistrib
    ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) s s
  let β := fun v ↦ (ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1))) v).1
  let φ := fun v ↦ cellPhaseCircle ℓ θ
    (ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1))) v).2
  have hlin (A B C : Matrix _ _ ℂ) (a b c : ℂ) :
      reindex e e (a • A + b • B + c • C) =
        a • reindex e e A + b • reindex e e B + c • reindex e e C := by
    ext i j
    simp
  have hone : reindex e e (1 : Matrix _ _ ℂ) = 1 := submatrix_one_equiv e.symm
  simp only [blockTorusOperator, cellPhase_ofReal]
  change reindex e e (_ + _ + (b : ℂ) • blockMean β φ) =
    fromBlocks (_ + _ + (b : ℂ) • blockMean β φ) 0 0
      (_ + _ + (b : ℂ) • blockMean β φ)ᴴ
  rw [hlin, hone, reindex_chamberDirac_fromBlocks_neg p w ρ _ _ hσ,
    reindex_blockMean_sum β φ]
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    (isHermitian_blockMean (s := s) β φ).eq, star_def, conj_ofReal, conj_natCast]
  rw [← fromBlocks_one]
  simp only [fromBlocks_smul, fromBlocks_add, smul_zero, add_zero]

/-- The doubled-spin determinant is the squared norm of the single-spin determinant. -/
theorem det_blockTorusOperator_fromBlocks_neg_eq_normSq (hσ : ∀ ν, (σ ν).IsHermitian) :
    (blockTorusOperator p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ μ b θ).det =
      (normSq (blockTorusOperator p σ w ρ μ b θ).det : ℂ) := by
  let e := Equiv.prodSumDistrib
    ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) s s
  rw [← det_reindex_self e, reindex_blockTorusOperator_fromBlocks_neg p w ρ μ b θ hσ,
    det_fromBlocks_zero₂₁, det_conjTranspose, normSq_eq_conj_mul_self, mul_comm]
  rfl

/-- The real logarithm of the doubled determinant is twice the log-norm determinant. -/
theorem log_re_det_blockTorusOperator_fromBlocks_neg (hσ : ∀ ν, (σ ν).IsHermitian) :
    Real.log (blockTorusOperator p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ μ b θ).det.re =
      2 * Real.log ‖(blockTorusOperator p σ w ρ μ b θ).det‖ := by
  rw [det_blockTorusOperator_fromBlocks_neg_eq_normSq p w ρ μ b θ hσ, ofReal_re,
    normSq_eq_norm_sq, Real.log_pow]
  norm_num

end AffineSignedPerm
