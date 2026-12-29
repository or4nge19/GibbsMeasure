/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.SlabCycle

/-!
# Folds of Hilbert–Schmidt operators

For a Hilbert–Schmidt operator `T` (`∑ᵢ ‖T eᵢ‖² < ∞` in a Hilbert basis) and `N ≥ 1`, the fold
trace `tr ((T⋆ T)^N) = ‖T‖_{2N}^{2N}` is finite (`tsum_enorm_inner_adjoint_comp_pow_apply_ne_top`,
from `‖T‖_{2N} ≤ ‖T‖₂`), so it is the sum of the nonnegative reals `⟪eᵢ, (T⋆ T)^N eᵢ⟫`
(`tsum_inner_adjoint_comp_pow_apply_eq`).
-/

@[expose] public section

open Filter Topology ENNReal
open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The fold trace of a Hilbert–Schmidt operator is finite**: `tr ((T⋆ T)^N) < ∞` for `N ≥ 1`. -/
theorem tsum_enorm_inner_adjoint_comp_pow_apply_ne_top {ι : Type*} (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] F} (hT : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞) {N : ℕ} (hN : N ≠ 0) :
    ∑' i, ‖⟪b i, ((T† ∘L T) ^ N) (b i)⟫_ℂ‖ₑ ≠ ∞ := by
  rw [tsum_enorm_inner_adjoint_comp_pow_apply_eq b
    (tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top b hT) hN]
  have h2 : T.eSchattenNorm 2 ≠ ∞ := fun h ↦ hT (by
    rw [tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq b T, h]
    exact ENNReal.top_rpow_of_pos two_pos)
  have hN1 : (2 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    linarith
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ne_top_of_le_ne_top h2 (eSchattenNorm_le_eSchattenNorm_of_le two_pos hN1 T))

/-- Square-operator form of `tsum_enorm_inner_adjoint_comp_pow_apply_ne_top`. -/
theorem tsum_enorm_inner_adjoint_mul_pow_apply_ne_top {ι : Type*} (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞) {N : ℕ} (hN : N ≠ 0) :
    ∑' i, ‖⟪b i, ((T† * T) ^ N) (b i)⟫_ℂ‖ₑ ≠ ∞ :=
  tsum_enorm_inner_adjoint_comp_pow_apply_ne_top b hT hN

/-- **The fold trace of a Hilbert–Schmidt operator is the nonnegative real `‖T‖_{2N}^{2N}`**:
`∑ᵢ ⟪eᵢ, (T⋆ T)^N eᵢ⟫ = (∑ᵢ |⟪eᵢ, (T⋆ T)^N eᵢ⟫|).toReal` for `N ≥ 1`. -/
theorem tsum_inner_adjoint_comp_pow_apply_eq {ι : Type*} (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] F} (hT : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞) {N : ℕ} (hN : N ≠ 0) :
    ∑' i, ⟪b i, ((T† ∘L T) ^ N) (b i)⟫_ℂ =
      ((∑' i, ‖⟪b i, ((T† ∘L T) ^ N) (b i)⟫_ℂ‖ₑ).toReal : ℂ) :=
  (hasSum_inner_adjoint_comp_pow_apply b T N
    (tsum_enorm_inner_adjoint_comp_pow_apply_ne_top b hT hN)).tsum_eq

/-- Square-operator form of `tsum_inner_adjoint_comp_pow_apply_eq`. -/
theorem tsum_inner_adjoint_mul_pow_apply_eq {ι : Type*} (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] E} (hT : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞) {N : ℕ} (hN : N ≠ 0) :
    ∑' i, ⟪b i, ((T† * T) ^ N) (b i)⟫_ℂ =
      ((∑' i, ‖⟪b i, ((T† * T) ^ N) (b i)⟫_ℂ‖ₑ).toReal : ℂ) :=
  tsum_inner_adjoint_comp_pow_apply_eq b hT hN

/-- Every positive Gram moment of a rectangular Hilbert–Schmidt operator is the
corresponding power of its real Schatten norm. -/
theorem norm_tsum_inner_adjoint_mul_pow_apply_eq {ι : Type*} (b : HilbertBasis ι ℂ E)
    {T : E →L[ℂ] F} (hT : ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞) {N : ℕ} (hN : N ≠ 0) :
    ‖∑' i, ⟪b i, ((T† ∘L T) ^ N) (b i)⟫_ℂ‖ = T.schattenNorm (2 * N) ^ (2 * N) := by
  rw [tsum_inner_adjoint_comp_pow_apply_eq b hT hN, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg,
    tsum_enorm_inner_adjoint_comp_pow_apply_eq b
      (tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top b hT) hN,
    ← ENNReal.toReal_rpow, schattenNorm, Real.rpow_natCast]

end ContinuousLinearMap
