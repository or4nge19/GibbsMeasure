/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest

/-!
# The block Schur test in a weighted `ℓ²` norm

For a square matrix `A` whose index is grouped into blocks by `p : m → Y`, and weights `w > 0`
on the blocks, the weighted norm `∑ w(p i) ‖v i‖²` is the `ℓ²` norm of `√w v`. The block Schur
test (`Matrix.sum_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le`) applied to the conjugate
`√w A √w⁻¹`, whose blocks are the blocks of `A` scaled by `√(w y) / √(w y')`, gives:

* `Matrix.sum_mul_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le`: if the scaled block norms
  `√(w y) / √(w y') ‖A_{yy'}‖` have row sums at most `R` and column sums at most `C`, then
  `∑ w(p i) ‖(A v) i‖² ≤ R C ∑ w(p j) ‖v j‖²`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {Y m 𝕜 : Type*} [Fintype Y] [DecidableEq Y] [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- **The weighted block Schur test**: for weights `w > 0` on the blocks of `p`, if the block
norms of `A` scaled by `√(w y) / √(w y')` have row sums at most `R` and column sums at most `C`,
then `∑ w(p i) ‖(A v) i‖² ≤ R C ∑ w(p j) ‖v j‖²`. -/
theorem sum_mul_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le {p : m → Y} {A : Matrix m m 𝕜}
    {w : Y → ℝ} (hw : ∀ y, 0 < w y) {R C : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ y, ∑ y', √(w y) / √(w y') * blockNorm p p A y y' ≤ R)
    (hC : ∀ y', ∑ y, √(w y) / √(w y') * blockNorm p p A y y' ≤ C) (v : m → 𝕜) :
    ∑ i, w (p i) * ‖(A *ᵥ v) i‖ ^ 2 ≤ R * C * ∑ j, w (p j) * ‖v j‖ ^ 2 := by
  have hs0 : ∀ y, 0 < √(w y) := fun y ↦ Real.sqrt_pos.2 (hw y)
  obtain ⟨A', hA'⟩ : ∃ A' : Matrix m m 𝕜, ∀ i j,
      A' i j = ((√(w (p i)) / √(w (p j)) : ℝ) : 𝕜) * A i j :=
    ⟨of fun i j ↦ ((√(w (p i)) / √(w (p j)) : ℝ) : 𝕜) * A i j, fun _ _ ↦ rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : m → 𝕜, ∀ j, v' j = ((√(w (p j)) : ℝ) : 𝕜) * v j :=
    ⟨fun j ↦ ((√(w (p j)) : ℝ) : 𝕜) * v j, fun _ ↦ rfl⟩
  -- the blocks of the conjugate are the scaled blocks
  have hblock : ∀ y y', blockNorm p p A' y y' = √(w y) / √(w y') * blockNorm p p A y y' := by
    intro y y'
    have h : blockIndicator p p A' y y' =
        ((√(w y) / √(w y') : ℝ) : 𝕜) • blockIndicator p p A y y' := by
      ext i j
      rw [Matrix.smul_apply, blockIndicator_apply, blockIndicator_apply]
      split_ifs with h
      · rw [hA', h.1, h.2, smul_eq_mul]
      · rw [smul_zero]
    unfold blockNorm
    rw [h, norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos (hs0 y) (hs0 y'))]
  -- the conjugate applied to `√w v` is `√w (A v)`
  have hmul : ∀ i, (A' *ᵥ v') i = ((√(w (p i)) : ℝ) : 𝕜) * (A *ᵥ v) i := by
    intro i
    simp only [mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hj : ((√(w (p j)) : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (hs0 (p j)).ne'
    rw [hA', hv', RCLike.ofReal_div,
      show ∀ a b x y : 𝕜, a / b * x * (b * y) = a * (x * y) * (b / b) from
        fun a b x y ↦ by ring, div_self hj, mul_one]
  have hnorm : ∀ (y : Y) (x : 𝕜), ‖((√(w y) : ℝ) : 𝕜) * x‖ ^ 2 = w y * ‖x‖ ^ 2 := by
    intro y x
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hs0 y), mul_pow, Real.sq_sqrt (hw y).le]
  have h := sum_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le (p := p) (q := p) (A := A') hR0
    (fun y ↦ by simpa only [hblock] using hR y) (fun y' ↦ by simpa only [hblock] using hC y') v'
  simpa only [hmul, hv', hnorm] using h

end Matrix

/-- info:
'Matrix.sum_mul_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_mul_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le
