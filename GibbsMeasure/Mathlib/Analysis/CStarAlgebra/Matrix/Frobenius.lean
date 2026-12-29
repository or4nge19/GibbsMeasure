/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The `L²` operator norm against the trace norm `(Re tr Y*Y)^{1/2}`

For a complex square matrix `Y` and the `L²` operator norm (scope `Matrix.Norms.L2Operator`):

* `Matrix.re_trace_star_mul_self_eq_sum`: `Re tr (Y* Y) = ∑ⱼ ∑ᵢ ‖Y i j‖²`;
* `Matrix.re_trace_star_mul_self_le_card_mul_sq`: `Re tr (Y* Y) ≤ card n ‖Y‖²` (each column is the
  image of a basis vector);
* `Matrix.sq_l2_opNorm_le_re_trace_star_mul_self`: `‖Y‖² ≤ Re tr (Y* Y)` (Cauchy–Schwarz row by
  row);
* `Matrix.sqrt_normalized_trace_le_l2_opNorm`: the normalised Hilbert–Schmidt norm
  `(Re (card n)⁻¹ tr (Y* Y))^{1/2}` is at most `‖Y‖`;
* `Matrix.l2_opNorm_le_sqrt_card_mul_sqrt_normalized_trace`: `‖Y‖` is at most `(card n)^{1/2}`
  times the normalised Hilbert–Schmidt norm.

Searched (pin `d13f23b7`): `Mathlib/Analysis/CStarAlgebra/Matrix.lean` (`l2_opNorm_*`),
`Mathlib/Analysis/Matrix/Normed.lean` (`frobenius_*`: the Frobenius norm is a separate scoped
instance, with no comparison to the `L²` operator norm), `rg "trace.*conjTranspose_mul_self"`:
`trace_conjTranspose_mul_self_eq_zero_iff` only.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `Re tr (Y* Y)` is the sum of the squared norms of the entries. -/
theorem re_trace_star_mul_self_eq_sum (Y : Matrix n n ℂ) :
    ((star Y * Y).trace).re = ∑ j, ∑ i, ‖Y i j‖ ^ 2 := by
  simp only [trace, diag, Matrix.mul_apply, star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- **`Re tr (Y* Y) ≤ card n ‖Y‖²`**: the `j`-th column is the image of the `j`-th basis vector. -/
theorem re_trace_star_mul_self_le_card_mul_sq (Y : Matrix n n ℂ) :
    ((star Y * Y).trace).re ≤ Fintype.card n * ‖Y‖ ^ 2 := by
  rw [re_trace_star_mul_self_eq_sum]
  have hcol (j : n) : ∑ i, ‖Y i j‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    have h := sum_norm_mulVec_sq_le Y (Pi.single j 1)
    have hc : ∀ k, (Y *ᵥ Pi.single j 1) k = Y k j := fun k ↦ by simp [mulVec_single]
    have hone : ∑ l, ‖(Pi.single j (1 : ℂ) : n → ℂ) l‖ ^ 2 = 1 := by
      simp [Pi.single_apply, apply_ite]
    simpa only [hc, hone, mul_one] using h
  calc ∑ j, ∑ i, ‖Y i j‖ ^ 2 ≤ ∑ _j : n, ‖Y‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = Fintype.card n * ‖Y‖ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- **`‖Y‖² ≤ Re tr (Y* Y)`**: `‖(Y v)ᵢ‖² ≤ (∑ⱼ ‖Y i j‖²) ‖v‖²` by Cauchy–Schwarz. -/
theorem sq_l2_opNorm_le_re_trace_star_mul_self (Y : Matrix n n ℂ) :
    ‖Y‖ ^ 2 ≤ ((star Y * Y).trace).re := by
  set F := ((star Y * Y).trace).re with hF
  have hF0 : 0 ≤ F := by
    rw [hF, re_trace_star_mul_self_eq_sum]
    positivity
  have hrow (v : n → ℂ) (i : n) :
      ‖(Y *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖Y i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
    have h1 : ‖(Y *ᵥ v) i‖ ≤ ∑ j, ‖Y i j‖ * ‖v j‖ := by
      simp only [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖Y i j‖) fun j ↦ ‖v j‖
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have key := l2_opNorm_le_of_sum_norm_mulVec_sq_le (A := Y) (C := Real.sqrt F)
    (Real.sqrt_nonneg F) fun v ↦ by
      rw [Real.sq_sqrt hF0]
      calc ∑ i, ‖(Y *ᵥ v) i‖ ^ 2 ≤ ∑ i, (∑ j, ‖Y i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hrow v i
        _ = F * ∑ j, ‖v j‖ ^ 2 := by
          rw [← Finset.sum_mul, hF, re_trace_star_mul_self_eq_sum, Finset.sum_comm]
  calc ‖Y‖ ^ 2 ≤ Real.sqrt F ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = F := Real.sq_sqrt hF0

omit [DecidableEq n] in
/-- The real part of the normalised trace of `Y* Y`. -/
theorem re_normalized_trace_star_mul_self (Y : Matrix n n ℂ) :
    ((Fintype.card n : ℂ)⁻¹ * (star Y * Y).trace).re =
      (Fintype.card n : ℝ)⁻¹ * ((star Y * Y).trace).re := by
  rw [show ((Fintype.card n : ℂ)⁻¹) = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

/-- **The normalised Hilbert–Schmidt norm is at most the operator norm**:
`(Re (card n)⁻¹ tr (Y* Y))^{1/2} ≤ ‖Y‖`. -/
theorem sqrt_normalized_trace_le_l2_opNorm (Y : Matrix n n ℂ) :
    Real.sqrt (((Fintype.card n : ℂ)⁻¹ * (star Y * Y).trace).re) ≤ ‖Y‖ := by
  rw [re_normalized_trace_star_mul_self, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
  · have h0 : (Fintype.card n : ℝ)⁻¹ = 0 := by simp [h]
    rw [h0, zero_mul]
    positivity
  · have hc : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 h
    rw [inv_mul_le_iff₀ hc]
    exact re_trace_star_mul_self_le_card_mul_sq Y

/-- **The operator norm is at most `(card n)^{1/2}` times the normalised Hilbert–Schmidt
norm**: `‖Y‖ ≤ (card n)^{1/2} (Re (card n)⁻¹ tr (Y* Y))^{1/2}`. -/
theorem l2_opNorm_le_sqrt_card_mul_sqrt_normalized_trace [Nonempty n] (Y : Matrix n n ℂ) :
    ‖Y‖ ≤ Real.sqrt (Fintype.card n) *
      Real.sqrt (((Fintype.card n : ℂ)⁻¹ * (star Y * Y).trace).re) := by
  have hc : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  rw [re_normalized_trace_star_mul_self, ← Real.sqrt_mul hc.le, ← mul_assoc,
    mul_inv_cancel₀ hc.ne', one_mul]
  exact Real.le_sqrt_of_sq_le (sq_l2_opNorm_le_re_trace_star_mul_self Y)

end Matrix
