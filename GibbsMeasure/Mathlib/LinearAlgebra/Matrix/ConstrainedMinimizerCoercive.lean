/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreen
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.MinimalRightInverse

/-!
# The coarse covariance of a coercive operator with a lifted constraint

For a Hermitian matrix `M : Matrix ι ι K` with a weighted lower bound
`∑ i, w i ‖v i‖² ≤ C re (vᴴ M v)` (`w > 0`, `C > 0`) and a constraint matrix `Q : Matrix κ ι K`
with a right inverse `T` (`Q T = 1`, a lift of the constraint values):

* `Matrix.injective_vecMul_of_mul_eq_one`: `Q` has linearly independent rows;
* `Matrix.posDef_mul_inv_mul_conjTranspose_and_sum_mul_norm_sq_le_of_mul_eq_one`: the coarse
  covariance `Q M⁻¹ Qᴴ` is positive definite, hence invertible, and, if the energy of the lift is
  at most `c ∑ ω ‖y‖²`, then `∑ ω ‖y‖² ≤ c re ((ω y)ᴴ Q M⁻¹ Qᴴ (ω y))`: the coarse lower bound in
  the weighted norm (`Matrix.sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec`
  with the lift `y ↦ T y`), the coercivity premise of the block Combes–Thomas bound of
  `(Q M⁻¹ Qᴴ)⁻¹` on the rows.

A constraint matrix with a zero row admits no right inverse.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [RCLike K]

omit [DecidableEq ι] in
/-- **A constraint with a right inverse has linearly independent rows**: if `Q T = 1`, then
`v ↦ v Q` is injective. -/
theorem injective_vecMul_of_mul_eq_one {Q : Matrix κ ι K} {T : Matrix ι κ K} (hT : Q * T = 1) :
    Function.Injective Q.vecMul := fun u v huv ↦ by
  have h := congrArg (fun x ↦ x ᵥ* T) huv
  simpa only [vecMul_vecMul, hT, vecMul_one] using h

/-- The hypotheses are a weighted lower bound `hB` of the Hermitian matrix `M`, a right inverse
`T` of `Q`, and a bound `hE` of the quadratic form of `M` on the image of `T`.

**The coarse covariance of a coercive operator with a lifted constraint**: for `M` Hermitian with
`∑ i, w i ‖v i‖² ≤ C re (vᴴ M v)` (`w > 0`, `C > 0`; `M` is then positive definite,
`Matrix.IsHermitian.posDef_of_sum_mul_norm_sq_le`) and `Q T = 1`, `Q M⁻¹ Qᴴ` is positive
definite, hence invertible; if moreover `re ((T y)ᴴ M (T y)) ≤ c ∑ ω ‖y‖²` with `ω > 0`, then
`∑ ω ‖y‖² ≤ c re ((ω y)ᴴ Q M⁻¹ Qᴴ (ω y))` for every `y`
(`Matrix.sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec`). -/
theorem posDef_mul_inv_mul_conjTranspose_and_sum_mul_norm_sq_le_of_mul_eq_one
    {M : Matrix ι ι K} {w : ι → ℝ} {C : ℝ}
    (hB : ∀ v : ι → K, ∑ i, w i * ‖v i‖ ^ 2 ≤ C * RCLike.re (star v ⬝ᵥ M *ᵥ v))
    (hw : ∀ i, 0 < w i) (hC : 0 < C) (hM : M.IsHermitian) {Q : Matrix κ ι K}
    {T : Matrix ι κ K} (hT : Q * T = 1) {ω : κ → ℝ} (hω : ∀ k, 0 < ω k) {c : ℝ}
    (hE : ∀ y : κ → K,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ M *ᵥ (T *ᵥ y)) ≤ c * ∑ k, ω k * ‖y k‖ ^ 2) :
    (Q * M⁻¹ * Qᴴ).PosDef ∧ ∀ y : κ → K, ∑ k, ω k * ‖y k‖ ^ 2 ≤
      c * RCLike.re (star (fun k ↦ (ω k : K) * y k) ⬝ᵥ
        ((Q * M⁻¹ * Qᴴ) *ᵥ fun k ↦ (ω k : K) * y k)) := by
  have hMp : M.PosDef := hM.posDef_of_sum_mul_norm_sq_le (Γ := fun i ↦ C⁻¹ * w i)
    (fun i ↦ mul_pos (inv_pos.2 hC) (hw i)) fun v ↦ by
      calc ∑ i, C⁻¹ * w i * ‖v i‖ ^ 2 = C⁻¹ * ∑ i, w i * ‖v i‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ C⁻¹ * (C * RCLike.re (star v ⬝ᵥ M *ᵥ v)) :=
            mul_le_mul_of_nonneg_left (hB v) (inv_pos.2 hC).le
        _ = RCLike.re (star v ⬝ᵥ M *ᵥ v) := by
            rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  refine ⟨hMp.inv.mul_mul_conjTranspose_same (injective_vecMul_of_mul_eq_one hT), fun y ↦ ?_⟩
  exact sum_mul_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec hMp.posSemidef
    hMp.isUnit (mulVecLin T)
    (fun y ↦ by rw [mulVecLin_apply, mulVec_mulVec, hT, one_mulVec]) hω hE y

end Matrix
