/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer

/-!
# The energy of the constrained minimiser without a rank hypothesis

For a matrix `M : Matrix ι ι K` and a constraint `Q : Matrix κ ι K`, `H = M⁻¹ Qᴴ (Q M⁻¹ Qᴴ)⁻¹`
(`Matrix.constrainedMinimizer M⁻¹ Q`) is the minimiser of `x ↦ xᴴ M x` on `{x | Q x = b}`.
`Matrix.PosDef.isLeast_dotProduct_mulVec_image` states this for `M` positive definite and `Q`
with linearly independent rows. The statements below need neither: with the nonsingular inverse
of Mathlib (`Matrix.nonsing_inv`, `0` at a singular matrix) both sides of the energy identity are
`0` when `M` or `Q M⁻¹ Qᴴ` is singular.

* `Matrix.IsHermitian.dotProduct_mulVec_constrainedMinimizer_inv`: for `M` Hermitian,
  `(H b)ᴴ M (H b) = bᴴ (Q M⁻¹ Qᴴ)⁻¹ b` (the effective form);
* `Matrix.PosSemidef.re_dotProduct_mulVec_constrainedMinimizer_inv_le`: for `M` positive
  semidefinite, `re ((H b)ᴴ M (H b)) ≤ re (yᴴ M y)` for every `y` with `Q y = b`;
* `Matrix.PosSemidef.sum_mul_norm_sq_constrainedMinimizer_inv_mulVec_le`: under a weighted lower
  bound `∑ w ‖v‖² ≤ C re (vᴴ M v)`, `C ≥ 0`, the weighted norm of `H b` is at most `C` times the
  effective form at `b` and at most `C` times the energy of every `y` with `Q y = b`.

These are the energy bounds of the operator `H B = G Q* (Q G Q*)⁻¹ B` of T. Bałaban, CMP 99
(1985), 389, (3.126), p. 420, from a lower bound of `G⁻¹` alone.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.122)–(3.126), p. 420.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [RCLike K]
  {M : Matrix ι ι K} (Q : Matrix κ ι K)

/-- **The energy of the constrained minimiser is the effective form**: for `M` Hermitian and
every `b`, `(H b)ᴴ M (H b) = bᴴ (Q M⁻¹ Qᴴ)⁻¹ b`, `H = constrainedMinimizer M⁻¹ Q`. No rank
hypothesis: when `M` or `Q M⁻¹ Qᴴ` is singular both sides are `0`. -/
theorem IsHermitian.dotProduct_mulVec_constrainedMinimizer_inv (hM : M.IsHermitian)
    (b : κ → K) :
    star (constrainedMinimizer M⁻¹ Q *ᵥ b) ⬝ᵥ M *ᵥ (constrainedMinimizer M⁻¹ Q *ᵥ b) =
      star b ⬝ᵥ (Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ b := by
  by_cases hS : IsUnit (Q * M⁻¹ * Qᴴ).det
  · by_cases hMu : IsUnit M.det
    · have h := dotProduct_mulVec_inv_eq_add hM.inv (isUnit_nonsing_inv_det M hMu) hS
        (constrainedMinimizer M⁻¹ Q *ᵥ b)
      rw [nonsing_inv_nonsing_inv M hMu, mulVec_constrainedMinimizer_mulVec hS, sub_self,
        star_zero, zero_dotProduct, add_zero] at h
      exact h
    · have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M hMu
      simp [constrainedMinimizer, h0]
  · have h0 : (Q * M⁻¹ * Qᴴ)⁻¹ = 0 := nonsing_inv_apply_not_isUnit _ hS
    simp [constrainedMinimizer, h0]

/-- **The constrained minimiser has the least energy**: for `M` positive semidefinite and every
`y` with `Q y = b`, `re ((H b)ᴴ M (H b)) ≤ re (yᴴ M y)`, `H = constrainedMinimizer M⁻¹ Q`. No rank
hypothesis (`Matrix.PosDef.isLeast_dotProduct_mulVec_image` is the form with one). -/
theorem PosSemidef.re_dotProduct_mulVec_constrainedMinimizer_inv_le (hM : M.PosSemidef)
    {b : κ → K} {y : ι → K} (hy : Q *ᵥ y = b) :
    RCLike.re (star (constrainedMinimizer M⁻¹ Q *ᵥ b) ⬝ᵥ
        M *ᵥ (constrainedMinimizer M⁻¹ Q *ᵥ b)) ≤
      RCLike.re (star y ⬝ᵥ M *ᵥ y) := by
  rw [hM.isHermitian.dotProduct_mulVec_constrainedMinimizer_inv Q b]
  by_cases hS : IsUnit (Q * M⁻¹ * Qᴴ).det
  · by_cases hMu : IsUnit M.det
    · have h := dotProduct_mulVec_inv_eq_add hM.isHermitian.inv (isUnit_nonsing_inv_det M hMu)
        hS y
      rw [nonsing_inv_nonsing_inv M hMu, hy] at h
      rw [h, map_add]
      exact le_add_of_nonneg_right (RCLike.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg _)).1
    · have h0 : (Q * M⁻¹ * Qᴴ)⁻¹ = 0 := by
        rw [nonsing_inv_apply_not_isUnit M hMu, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.inv_zero]
      rw [h0, zero_mulVec, dotProduct_zero, map_zero]
      exact (RCLike.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg y)).1
  · rw [nonsing_inv_apply_not_isUnit _ hS, zero_mulVec, dotProduct_zero, map_zero]
    exact (RCLike.nonneg_iff.1 (hM.dotProduct_mulVec_nonneg y)).1

/-- **The weighted norm of the constrained minimiser under a lower bound of the form**: if
`∑ i, w i ‖v i‖² ≤ C re (vᴴ M v)` for every `v`, with `C ≥ 0` and `M` positive semidefinite,
then for every `b`, `∑ i, w i ‖(H b) i‖² ≤ C re (bᴴ (Q M⁻¹ Qᴴ)⁻¹ b)`, and
`∑ i, w i ‖(H b) i‖² ≤ C re (yᴴ M y)` for every `y` with `Q y = b`;
`H = constrainedMinimizer M⁻¹ Q`. -/
theorem PosSemidef.sum_mul_norm_sq_constrainedMinimizer_inv_mulVec_le (hM : M.PosSemidef)
    {w : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ v : ι → K, ∑ i, w i * ‖v i‖ ^ 2 ≤ C * RCLike.re (star v ⬝ᵥ M *ᵥ v)) (b : κ → K) :
    ∑ i, w i * ‖(constrainedMinimizer M⁻¹ Q *ᵥ b) i‖ ^ 2 ≤
        C * RCLike.re (star b ⬝ᵥ (Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ b) ∧
      ∀ y : ι → K, Q *ᵥ y = b →
        ∑ i, w i * ‖(constrainedMinimizer M⁻¹ Q *ᵥ b) i‖ ^ 2 ≤
          C * RCLike.re (star y ⬝ᵥ M *ᵥ y) := by
  have h := hB (constrainedMinimizer M⁻¹ Q *ᵥ b)
  refine ⟨h.trans_eq (by rw [hM.isHermitian.dotProduct_mulVec_constrainedMinimizer_inv Q b]),
    fun y hy ↦ h.trans (mul_le_mul_of_nonneg_left
      (hM.re_dotProduct_mulVec_constrainedMinimizer_inv_le Q hy) hC)⟩

end Matrix
