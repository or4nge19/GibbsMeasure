/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest

/-!
# The weighted Schur test for the quadratic form

For positive weights `ω`, a square matrix whose weighted row sums `∑_j ω_i ‖A_ij‖ ω_j` are at most
`R` and whose weighted column sums are at most `C` has `‖⟨v, A v⟩‖ ≤ √(R C) ∑_i ω_i⁻² ‖v_i‖²`: the
uniform Schur test (`Matrix.norm_star_dotProduct_mulVec_le_of_row_col_sum_le`) for the matrix
`ω A ω` at the vector `ω⁻¹ v`.

## Main results

* `Matrix.norm_star_dotProduct_mulVec_le_of_weighted_row_col_sum_le`: the weighted Schur test for
  the quadratic form.

Searched (pin `d13f23b7`, and the staging files of this library): the uniform test of
`GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest` and the weighted row and column norms of
`GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm` (weights `w i j ≥ 1` for the `ℓ²` bound); no
bound of a quadratic form in a weighted norm by weighted row and column sums.
-/

@[expose] public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- **The weighted Schur test for the quadratic form**: for positive weights `ω`, weighted row sums
`∑_j ω_i ‖A_ij‖ ω_j ≤ R` (`R ≥ 0`) and weighted column sums `∑_i ω_i ‖A_ij‖ ω_j ≤ C` give
`‖⟨v, A v⟩‖ ≤ √(R C) ∑_i ω_i⁻² ‖v_i‖²`: the form of `A` at `v` is the form of `ω A ω` at `ω⁻¹ v`,
and the uniform test (`Matrix.norm_star_dotProduct_mulVec_le_of_row_col_sum_le`) applies. -/
theorem norm_star_dotProduct_mulVec_le_of_weighted_row_col_sum_le {A : Matrix n n 𝕜}
    {ω : n → ℝ} (hω : ∀ i, 0 < ω i) {R C : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i, ∑ j, ω i * ‖A i j‖ * ω j ≤ R) (hC : ∀ j, ∑ i, ω i * ‖A i j‖ * ω j ≤ C)
    (v : n → 𝕜) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ Real.sqrt (R * C) * ∑ i, (ω i ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
  have hω0 : ∀ i, (ω i : 𝕜) ≠ 0 := fun i ↦ RCLike.ofReal_ne_zero.2 (hω i).ne'
  have hnorm : ∀ i j, ‖(Matrix.of fun i j ↦ (ω i : 𝕜) * A i j * (ω j : 𝕜)) i j‖ =
      ω i * ‖A i j‖ * ω j := fun i j ↦ by
    rw [of_apply, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos (hω i), abs_of_pos (hω j)]
  have hs : ∀ i, star ((ω i : 𝕜)⁻¹) = (ω i : 𝕜)⁻¹ := fun i ↦ by
    rw [star_inv₀, RCLike.star_def, RCLike.conj_ofReal]
  have hform : star v ⬝ᵥ (A *ᵥ v) = star (fun i ↦ (ω i : 𝕜)⁻¹ * v i) ⬝ᵥ
      ((Matrix.of fun i j ↦ (ω i : 𝕜) * A i j * (ω j : 𝕜)) *ᵥ fun i ↦ (ω i : 𝕜)⁻¹ * v i) := by
    simp only [dotProduct, mulVec, of_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul', hs i]
    linear_combination (-(star (v i) * A i j * v j) * ((ω j : 𝕜) * (ω j : 𝕜)⁻¹)) *
      inv_mul_cancel₀ (hω0 i) + (-(star (v i) * A i j * v j)) * mul_inv_cancel₀ (hω0 j)
  have hu : ∀ i, ‖(ω i : 𝕜)⁻¹ * v i‖ ^ 2 = (ω i ^ 2)⁻¹ * ‖v i‖ ^ 2 := fun i ↦ by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hω i), mul_pow, inv_pow]
  rw [hform]
  refine (norm_star_dotProduct_mulVec_le_of_row_col_sum_le
    (A := Matrix.of fun i j ↦ (ω i : 𝕜) * A i j * (ω j : 𝕜)) hR0
    (fun i ↦ (Finset.sum_congr rfl fun j _ ↦ hnorm i j).trans_le (hR i))
    (fun j ↦ (Finset.sum_congr rfl fun i _ ↦ hnorm i j).trans_le (hC j))
    fun i ↦ (ω i : 𝕜)⁻¹ * v i).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hu i

end Matrix

/-- info:
'Matrix.norm_star_dotProduct_mulVec_le_of_weighted_row_col_sum_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_star_dotProduct_mulVec_le_of_weighted_row_col_sum_le
