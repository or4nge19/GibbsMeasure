/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive

/-!
# The diagonal of the inverse of a coercive matrix, from below

A matrix `A : Matrix ι ι 𝕜` is `c`-coercive when `c ‖v‖² ≤ Re ⟨v, A v⟩` for every `v`, with
`⟨u, v⟩ = star u ⬝ᵥ v` and `‖v‖² = Re ⟨v, v⟩` (the conventions of
`GibbsMeasure.Mathlib.Analysis.Matrix.Coercive`); `A` need not be Hermitian. That file bounds the
entries of `A⁻¹` from above (`Matrix.norm_inv_apply_le_inv`). Here the diagonal entries are bounded
from below: for `u = A⁻¹ e_x`, `Re (A⁻¹)ₓₓ = Re ⟨e_x, A⁻¹ e_x⟩ = Re ⟨u, A u⟩ ≥ c ‖u‖²`.

* `Matrix.re_inv_apply_self_pos`: `0 < Re (A⁻¹)ₓₓ` for `c > 0`;
* `Matrix.le_mul_re_inv_apply_self`: `c ≤ C Re (A⁻¹)ₓₓ` when moreover `‖A v‖² ≤ C ‖v‖²` for every
  `v` (for instance `C = ‖A‖²` in the `L²` operator norm), since `1 = ‖A u‖² ≤ C ‖u‖²`.

Searched (declaration greps at the pin `d13f23b7` and on this library): Mathlib has
`Matrix.PosDef.diag_pos` and `Matrix.posDef_inv_iff` (Hermitian matrices only); this library has
the identity `Matrix.re_star_dotProduct_nonsing_inv_mulVec` and the accretivity of the inverse
(`Re ⟨v, A⁻¹ v⟩ ≥ 0`, `Matrix.re_star_dotProduct_nonsing_inv_mulVec_nonneg`, over `ℂ`); no
positive lower bound of a diagonal entry of the inverse of a coercive matrix.
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- `A (A⁻¹ e_x) = e_x` and `Re (A⁻¹)ₓₓ = Re ⟨u, A u⟩` for `u = A⁻¹ e_x`, at a `c`-coercive `A`,
`c > 0`. -/
theorem re_inv_apply_self_eq_re_star_dotProduct_mulVec {A : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) (x : ι) :
    A *ᵥ (A⁻¹ *ᵥ Pi.single x 1) = Pi.single x 1 ∧
      re (A⁻¹ x x) = re (star (A⁻¹ *ᵥ Pi.single x 1) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ Pi.single x 1))) := by
  obtain ⟨u, hu⟩ : ∃ u, u = A⁻¹ *ᵥ Pi.single x (1 : 𝕜) := ⟨_, rfl⟩
  have hAu : A *ᵥ u = Pi.single x 1 := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1
      (isUnit_of_mul_re_dotProduct_le hc hA)), one_mulVec]
  have hux : u x = A⁻¹ x x := by
    simp [hu, mulVec_single]
  rw [← hu]
  refine ⟨hAu, ?_⟩
  rw [hAu, dotProduct_single, mul_one, Pi.star_apply, RCLike.star_def, RCLike.conj_re, hux]

/-- **The diagonal of the inverse of a coercive matrix has positive real part**: if
`c ‖v‖² ≤ Re ⟨v, A v⟩` for every `v`, `c > 0`, then `0 < Re (A⁻¹)ₓₓ` for every `x`. `A` need not be
Hermitian. -/
theorem re_inv_apply_self_pos {A : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v))) (x : ι) :
    0 < re (A⁻¹ x x) := by
  obtain ⟨hAu, hdiag⟩ := re_inv_apply_self_eq_re_star_dotProduct_mulVec hc hA x
  obtain ⟨u, hu⟩ : ∃ u, u = A⁻¹ *ᵥ Pi.single x (1 : 𝕜) := ⟨_, rfl⟩
  rw [← hu] at hAu hdiag
  have hu0 : u ≠ 0 := by
    rintro rfl
    have h := congrFun hAu x
    simp at h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
  rw [Pi.zero_apply] at hi
  have hS : 0 < re (star u ⬝ᵥ u) := by
    rw [re_star_dotProduct_self]
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
      (Finset.single_le_sum (f := fun j ↦ ‖u j‖ ^ 2) (fun _ _ ↦ by positivity) (mem_univ i))
  have h2 := hA u
  rw [← hdiag] at h2
  nlinarith [mul_pos hc hS]

/-- **A diagonal entry of the inverse of a coercive matrix, from below**: if
`c ‖v‖² ≤ Re ⟨v, A v⟩` for every `v`, `c > 0`, and `‖A v‖² ≤ C ‖v‖²` for every `v`, then
`c ≤ C Re (A⁻¹)ₓₓ` for every `x` (`1 = ‖A u‖² ≤ C ‖u‖²` and `c ‖u‖² ≤ Re (A⁻¹)ₓₓ` for
`u = A⁻¹ e_x`). `A` need not be Hermitian. -/
theorem le_mul_re_inv_apply_self {A : Matrix ι ι 𝕜} {c C : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (A *ᵥ v)))
    (hC : ∀ v, re (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ C * re (star v ⬝ᵥ v)) (x : ι) :
    c ≤ C * re (A⁻¹ x x) := by
  obtain ⟨hAu, hdiag⟩ := re_inv_apply_self_eq_re_star_dotProduct_mulVec hc hA x
  obtain ⟨u, hu⟩ : ∃ u, u = A⁻¹ *ᵥ Pi.single x (1 : 𝕜) := ⟨_, rfl⟩
  rw [← hu] at hAu hdiag
  have hone : re (star (Pi.single x (1 : 𝕜)) ⬝ᵥ Pi.single x 1) = 1 := by
    rw [re_star_dotProduct_self]
    simp [Pi.single_apply, apply_ite]
  have h1 := hC u
  rw [hAu, hone] at h1
  have h2 := hA u
  rw [← hdiag] at h2
  have hS0 : 0 ≤ re (star u ⬝ᵥ u) := re_star_dotProduct_nonneg u
  have hC0 : 0 ≤ C := by
    by_contra hneg
    have h3 : C * re (star u ⬝ᵥ u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hneg)) hS0
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hC0]

end Matrix
