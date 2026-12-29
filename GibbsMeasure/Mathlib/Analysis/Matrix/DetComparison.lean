/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLog

/-!
# The determinant of a nearby matrix from below

For an invertible complex square matrix `Y` and a matrix `X` with `‖Y⁻¹‖ ‖X - Y‖ ≤ 1` in the `L²`
operator norm (scope `Matrix.Norms.L2Operator`), `det X = det Y · det (1 + (X - Y) Y⁻¹)` (the
matrix determinant lemma `Matrix.det_add_mul` at `U = 1`), and the lower bounds of
`‖det (1 + W)‖` at `‖W‖ ≤ 1` (`Matrix.one_sub_norm_pow_card_le_norm_det_one_add`,
`Matrix.one_sub_card_mul_norm_le_norm_det_one_add`) bound `‖det X‖` from below by `‖det Y‖`.

## Main results

* `Matrix.one_sub_mul_pow_card_mul_norm_det_le_norm_det`:
  `(1 - ‖Y⁻¹‖ ‖X - Y‖)^d ‖det Y‖ ≤ ‖det X‖`, `d = card n`;
* `Matrix.one_sub_card_mul_mul_norm_det_le_norm_det`:
  `(1 - d ‖Y⁻¹‖ ‖X - Y‖) ‖det Y‖ ≤ ‖det X‖`;
* `Matrix.sq_one_sub_card_mul_mul_norm_det_le_norm_det`: two steps `X`, `Y`, `Z` with
  `‖Y⁻¹‖ ≤ g`, `‖Z⁻¹‖ ≤ g`, `‖X - Y‖ ≤ κ`, `‖Y - Z‖ ≤ κ` and `d g κ ≤ 1`:
  `(1 - d g κ)² ‖det Z‖ ≤ ‖det X‖`.

Searched (pin d13f23b7, Mathlib master of 2026-11-11, open Mathlib pull requests, the carrier,
lgt, physlib, DeSitterObservers, QuantumlibCore): no lower bound of `‖det X‖` through `‖det Y‖`
and `‖Y⁻¹ (X - Y)‖`; Mathlib has the identity `Matrix.det_add_mul` and the upper bound
`Matrix.det_le`, the carrier the upper bound `Matrix.norm_det_le_l2_opNorm_pow`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The determinant of a perturbed invertible matrix from below**: for an invertible `Y` and
`‖Y⁻¹‖ ‖X - Y‖ ≤ 1` in the `L²` operator norm, `(1 - ‖Y⁻¹‖ ‖X - Y‖)^d ‖det Y‖ ≤ ‖det X‖`,
`d = card n`, since `det X = det Y · det (1 + (X - Y) Y⁻¹)` and
`‖(X - Y) Y⁻¹‖ ≤ ‖Y⁻¹‖ ‖X - Y‖`. -/
theorem one_sub_mul_pow_card_mul_norm_det_le_norm_det {X Y : Matrix n n ℂ} (hY : IsUnit Y.det)
    (h : ‖Y⁻¹‖ * ‖X - Y‖ ≤ 1) :
    (1 - ‖Y⁻¹‖ * ‖X - Y‖) ^ Fintype.card n * ‖Y.det‖ ≤ ‖X.det‖ := by
  have hdet : X.det = Y.det * (1 + (X - Y) * Y⁻¹).det := by
    have h' := det_add_mul (1 : Matrix n n ℂ) (X - Y) hY
    rwa [Matrix.one_mul, add_sub_cancel, Matrix.mul_one] at h'
  have hn : ‖(X - Y) * Y⁻¹‖ ≤ ‖Y⁻¹‖ * ‖X - Y‖ := (norm_mul_le _ _).trans_eq (mul_comm _ _)
  have hp : (1 - ‖Y⁻¹‖ * ‖X - Y‖) ^ Fintype.card n ≤ ‖(1 + (X - Y) * Y⁻¹).det‖ :=
    (pow_le_pow_left₀ (sub_nonneg.2 h) (sub_le_sub_left hn 1) _).trans
      (one_sub_norm_pow_card_le_norm_det_one_add (hn.trans h))
  rw [hdet, norm_mul]
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- **The determinant of a perturbed invertible matrix, linear lower bound**: for an invertible
`Y` and `‖Y⁻¹‖ ‖X - Y‖ ≤ 1` in the `L²` operator norm,
`(1 - d ‖Y⁻¹‖ ‖X - Y‖) ‖det Y‖ ≤ ‖det X‖`, `d = card n` (Bernoulli's inequality after
`one_sub_mul_pow_card_mul_norm_det_le_norm_det`). -/
theorem one_sub_card_mul_mul_norm_det_le_norm_det {X Y : Matrix n n ℂ} (hY : IsUnit Y.det)
    (h : ‖Y⁻¹‖ * ‖X - Y‖ ≤ 1) :
    (1 - Fintype.card n * (‖Y⁻¹‖ * ‖X - Y‖)) * ‖Y.det‖ ≤ ‖X.det‖ := by
  have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(‖Y⁻¹‖ * ‖X - Y‖) by linarith)
    (Fintype.card n)
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hB
  exact (mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans
    (one_sub_mul_pow_card_mul_norm_det_le_norm_det hY h)

/-- **The determinant from below in two steps**: for invertible `Y` and `Z` with `‖Y⁻¹‖ ≤ g`,
`‖Z⁻¹‖ ≤ g`, a matrix `X` with `‖X - Y‖ ≤ κ` and `‖Y - Z‖ ≤ κ` in the `L²` operator norm, and
`d g κ ≤ 1`, `d = card n`: `(1 - d g κ)² ‖det Z‖ ≤ ‖det X‖`
(`one_sub_card_mul_mul_norm_det_le_norm_det` from `Z` to `Y` and from `Y` to `X`). -/
theorem sq_one_sub_card_mul_mul_norm_det_le_norm_det {X Y Z : Matrix n n ℂ} {g κ : ℝ}
    (hY : IsUnit Y.det) (hZ : IsUnit Z.det) (hYg : ‖Y⁻¹‖ ≤ g) (hZg : ‖Z⁻¹‖ ≤ g)
    (hXY : ‖X - Y‖ ≤ κ) (hYZ : ‖Y - Z‖ ≤ κ) (hd : Fintype.card n * (g * κ) ≤ 1) :
    (1 - Fintype.card n * (g * κ)) ^ 2 * ‖Z.det‖ ≤ ‖X.det‖ := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
  · have : IsEmpty n := Fintype.card_eq_zero_iff.1 h0
    rw [det_isEmpty, det_isEmpty, h0, Nat.cast_zero, zero_mul, sub_zero, one_pow, one_mul]
  have hg : 0 ≤ g := (norm_nonneg _).trans hYg
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hXY
  have hgκ : g * κ ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg hg hκ) (Nat.one_le_cast.2 hpos)).trans hd
  have step : ∀ {U V : Matrix n n ℂ}, IsUnit V.det → ‖V⁻¹‖ ≤ g → ‖U - V‖ ≤ κ →
      (1 - Fintype.card n * (g * κ)) * ‖V.det‖ ≤ ‖U.det‖ := fun {U V} hV hVg hUV ↦ by
    have hm : ‖V⁻¹‖ * ‖U - V‖ ≤ g * κ := mul_le_mul hVg hUV (norm_nonneg _) hg
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) 1) (norm_nonneg _)).trans
      (one_sub_card_mul_mul_norm_det_le_norm_det hV (hm.trans hgκ))
  have h1 : 0 ≤ 1 - Fintype.card n * (g * κ) := sub_nonneg.2 hd
  calc (1 - Fintype.card n * (g * κ)) ^ 2 * ‖Z.det‖ =
        (1 - Fintype.card n * (g * κ)) * ((1 - Fintype.card n * (g * κ)) * ‖Z.det‖) := by
        ring
    _ ≤ (1 - Fintype.card n * (g * κ)) * ‖Y.det‖ :=
        mul_le_mul_of_nonneg_left (step hZ hZg hYZ) h1
    _ ≤ ‖X.det‖ := step hY hYg hXY

end Matrix

/-! ### Witnesses -/

/-- WITNESS (the hypotheses of `Matrix.one_sub_mul_pow_card_mul_norm_det_le_norm_det` at
non-constant data): `Y = 1` and `X = 1 + diag(1/2, 0)` on `Fin 2`, `‖Y⁻¹‖ ‖X - Y‖ ≤ 1/2`. -/
example : (1 - ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹‖ *
      ‖(1 + Matrix.diagonal ![(1 / 2 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) - 1‖) ^
        Fintype.card (Fin 2) * ‖(1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ ≤
    ‖(1 + Matrix.diagonal ![(1 / 2 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
  refine Matrix.one_sub_mul_pow_card_mul_norm_det_le_norm_det (by simp) ?_
  rw [inv_one, add_sub_cancel_left, Matrix.l2_opNorm_diagonal]
  have hv : ‖(![(1 / 2 : ℂ), 0] : Fin 2 → ℂ)‖ ≤ 1 / 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num
  calc ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(![(1 / 2 : ℂ), 0] : Fin 2 → ℂ)‖ ≤ 1 * (1 / 2) :=
        mul_le_mul Matrix.l2_opNorm_one_le hv (norm_nonneg _) zero_le_one
    _ ≤ 1 := by norm_num

/-- WITNESS (the hypotheses of `Matrix.one_sub_card_mul_mul_norm_det_le_norm_det` at
non-constant data): `Y = 1` and `X = 1 + diag(1/2, 0)` on `Fin 2`. -/
example : (1 - Fintype.card (Fin 2) * (‖(1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹‖ *
      ‖(1 + Matrix.diagonal ![(1 / 2 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) - 1‖)) *
        ‖(1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ ≤
    ‖(1 + Matrix.diagonal ![(1 / 2 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
  refine Matrix.one_sub_card_mul_mul_norm_det_le_norm_det (by simp) ?_
  rw [inv_one, add_sub_cancel_left, Matrix.l2_opNorm_diagonal]
  have hv : ‖(![(1 / 2 : ℂ), 0] : Fin 2 → ℂ)‖ ≤ 1 / 2 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num
  calc ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(![(1 / 2 : ℂ), 0] : Fin 2 → ℂ)‖ ≤ 1 * (1 / 2) :=
        mul_le_mul Matrix.l2_opNorm_one_le hv (norm_nonneg _) zero_le_one
    _ ≤ 1 := by norm_num

/-- WITNESS (the hypotheses of `Matrix.sq_one_sub_card_mul_mul_norm_det_le_norm_det` at
non-constant data): `Z = Y = 1`, `X = 1 + diag(1/8, 0)` on `Fin 2`, `g = 1`, `κ = 1/8`,
`d g κ = 1/4`, so `(3/4)² ‖det 1‖ ≤ ‖det X‖`. -/
example : (1 - Fintype.card (Fin 2) * (1 * (1 / 8 : ℝ))) ^ 2 *
      ‖(1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ ≤
    ‖(1 + Matrix.diagonal ![(1 / 8 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
  have hu : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by simp
  have hi : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹‖ ≤ 1 := by
    rw [inv_one]
    exact Matrix.l2_opNorm_one_le
  refine Matrix.sq_one_sub_card_mul_mul_norm_det_le_norm_det hu hu hi hi ?_ ?_ ?_
  · rw [add_sub_cancel_left, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num
  · rw [sub_self, norm_zero]
    norm_num
  · rw [Fintype.card_fin]
    norm_num

/-- WITNESS (the print's use of the two-step bound, at abstract data): `4 d g κ ≤ 1` gives
`(9/16) ‖det Z‖ ≤ ‖det X‖`. -/
example {n : Type*} [Fintype n] [DecidableEq n] {X Y Z : Matrix n n ℂ} {g κ : ℝ}
    (hY : IsUnit Y.det) (hZ : IsUnit Z.det) (hYg : ‖Y⁻¹‖ ≤ g) (hZg : ‖Z⁻¹‖ ≤ g)
    (hXY : ‖X - Y‖ ≤ κ) (hYZ : ‖Y - Z‖ ≤ κ) (hd : 4 * (Fintype.card n * (g * κ)) ≤ 1) :
    9 / 16 * ‖Z.det‖ ≤ ‖X.det‖ := by
  have hd1 : Fintype.card n * (g * κ) ≤ 1 / 4 := by linarith
  have h0 : 0 ≤ Fintype.card n * (g * κ) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ((norm_nonneg _).trans hYg)
      ((norm_nonneg _).trans hXY))
  have h916 : 9 / 16 ≤ (1 - Fintype.card n * (g * κ)) ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right h916 (norm_nonneg _)).trans
    (Matrix.sq_one_sub_card_mul_mul_norm_det_le_norm_det hY hZ hYg hZg hXY hYZ (by linarith))

/-! ### Axiom guards -/

/-- info:
'Matrix.one_sub_mul_pow_card_mul_norm_det_le_norm_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.one_sub_mul_pow_card_mul_norm_det_le_norm_det

/-- info:
'Matrix.one_sub_card_mul_mul_norm_det_le_norm_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.one_sub_card_mul_mul_norm_det_le_norm_det

/-- info:
'Matrix.sq_one_sub_card_mul_mul_norm_det_le_norm_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sq_one_sub_card_mul_mul_norm_det_le_norm_det
