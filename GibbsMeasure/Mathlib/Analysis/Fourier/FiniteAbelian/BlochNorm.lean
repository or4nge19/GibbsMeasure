/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Bloch
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Operator norms in the Bloch decomposition

The `L²` operator norm of a translation-invariant matrix is the maximum of the norms of its
Bloch symbols. This also identifies the inverse norm when the matrix is invertible. Parseval
cancels the volume factor, so bounds on the symbols transfer without a loss in the torus size.
-/

@[expose] public section

open Finset ZMod
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
  {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m']
  {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ}

/-- Restriction to one Bloch mode cannot increase the `L²` operator norm. -/
theorem IsTorusInvariant.l2_opNorm_blochSymbol_le (hT : T.IsTorusInvariant)
    (p : ι → ZMod M) : ‖T.blochSymbol p‖ ≤ ‖T‖ := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg _) fun v ↦ ?_
  have h := sum_norm_mulVec_sq_le T (blochWave p v)
  simp only [hT.mulVec_blochWave, Fintype.sum_prod_type, blochWave_apply, norm_mul,
    norm_torusChar, one_mul, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, ZMod.card,
    Nat.cast_pow] at h
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left h (pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) _)

/-- An `L²` operator bound on a torus is equivalent to the same bound on every Bloch symbol. -/
theorem IsTorusInvariant.l2_opNorm_le_iff (hT : T.IsTorusInvariant) {C : ℝ} :
    ‖T‖ ≤ C ↔ ∀ p, ‖T.blochSymbol p‖ ≤ C := by
  refine ⟨fun h p ↦ (hT.l2_opNorm_blochSymbol_le p).trans h, fun h ↦ ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le hC fun v ↦ ?_
  refine le_of_mul_le_mul_left ?_ (pow_pos (Nat.cast_pos.mpr (NeZero.pos M))
    (Fintype.card ι))
  calc (M : ℝ) ^ Fintype.card ι * ∑ a, ‖(T *ᵥ v) a‖ ^ 2
      = ∑ p, ∑ i, ‖(T.blochSymbol p *ᵥ blochCoeff v p) i‖ ^ 2 := by
        rw [← sum_sum_norm_blochCoeff_sq]
        simp only [hT.blochCoeff_mulVec]
    _ ≤ ∑ p, C ^ 2 * ∑ i, ‖blochCoeff v p i‖ ^ 2 := by
        refine sum_le_sum fun p _ ↦ (sum_norm_mulVec_sq_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (h p) 2) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (M : ℝ) ^ Fintype.card ι * (C ^ 2 * ∑ a, ‖v a‖ ^ 2) := by
        rw [← mul_sum, sum_sum_norm_blochCoeff_sq, mul_left_comm]

/-- The `L²` operator norm is the largest Bloch-symbol norm, also for rectangular matrices. -/
theorem IsTorusInvariant.l2_opNorm_eq_iSup_blochSymbol (hT : T.IsTorusInvariant) :
    ‖T‖ = ⨆ p, ‖T.blochSymbol p‖ := by
  refine le_antisymm (hT.l2_opNorm_le_iff.mpr fun p ↦ ?_)
    (ciSup_le fun p ↦ hT.l2_opNorm_blochSymbol_le p)
  exact le_ciSup (Set.finite_range (fun q ↦ ‖T.blochSymbol q‖)).bddAbove p

/-- The inverse norm is the largest inverse norm of the Bloch symbols. -/
theorem IsTorusInvariant.l2_opNorm_inv_eq_iSup_blochSymbol_inv [DecidableEq m]
    {A : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ}
    (hA : A.IsTorusInvariant) (hdet : IsUnit A.det) :
    ‖A⁻¹‖ = ⨆ p, ‖(A.blochSymbol p)⁻¹‖ := by
  rw [hA.inv.l2_opNorm_eq_iSup_blochSymbol]
  simp only [hA.blochSymbol_inv hdet]

end Matrix
