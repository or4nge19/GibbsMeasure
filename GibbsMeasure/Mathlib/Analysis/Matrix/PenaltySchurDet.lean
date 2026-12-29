/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurIter
public import Mathlib.Analysis.Matrix.Order

/-!
# The penalty Schur complement: its determinant and its upper bound

For `A : Matrix ι ι 𝕜`, `Q : Matrix κ ι 𝕜` and a real penalty `b`, with `F = A + b QᴴQ` and
`D = penaltySchur A Q b = b - b² Q F⁻¹ Qᴴ` (the coarse operator of one Gaussian block-spin step):

* `Matrix.det_add_smul_conjTranspose_mul_mul_det_penaltySchur`: **the determinant of one step**,
  `det F · det D = b^{#κ} det A` for `b ≠ 0` and `F` invertible: the two Schur complements of
  the penalty block matrix `fromBlocks F (-(b Qᴴ)) (-(b Qᴴ))ᴴ b` (Mathlib's
  `Matrix.det_fromBlocks₁₁`, `Matrix.det_fromBlocks₂₂`); the Gaussian normaliser
  `det F^{-1/2}` of the fine field at a fixed coarse field is `(b^{#κ} det A / det D)^{-1/2}`;
  `Matrix.PosDef.det_add_smul_conjTranspose_mul_mul_det_penaltySchur`: its hypotheses hold for
  `A > 0`, `b > 0`;
* `Matrix.PosSemidef.penaltySchur_le`: **the penalty is an upper bound**, `D ≤ b` in the Loewner
  order for `A ≥ 0` and `b ≥ 0` (`b - D = b² Q F⁻¹ Qᴴ ≥ 0`);
* `Matrix.PosSemidef.penaltySchurIter`: the iterate `D_k` of a positive semidefinite `A` with
  nonnegative penalties is positive semidefinite (`Matrix.PosSemidef.penaltySchur`), and
  `Matrix.PosSemidef.penaltySchurIter_succ_le`: `D_{k+1} ≤ b_k`.

Searched (pin `d13f23b7`, Mathlib master 2026-11-11, open PRs "Schur complement determinant",
physlib, QuantumlibCore, DeSitterObservers, the carrier): the carrier has the two-step identity
`Matrix.det_penalty_mul_det_coarseComposition` (`LinearAlgebra/Matrix/CoarseComposition.lean`)
and the quadratic-form bound `Matrix.re_star_dotProduct_penaltySchur_mulVec_le`, not these.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [RCLike 𝕜]

/-- **The determinant of one Gaussian block-spin step**: for `b ≠ 0` and `F = A + b QᴴQ`
invertible, `det F · det (penaltySchur A Q b) = b^{#κ} det A`. -/
theorem det_add_smul_conjTranspose_mul_mul_det_penaltySchur {A : Matrix ι ι 𝕜}
    (Q : Matrix κ ι 𝕜) {b : ℝ} (hb : b ≠ 0) (hF : IsUnit (A + (b : 𝕜) • (Qᴴ * Q)).det) :
    (A + (b : 𝕜) • (Qᴴ * Q)).det * (penaltySchur A Q b).det =
      (b : 𝕜) ^ Fintype.card κ * A.det := by
  have hb' : (b : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hb
  have _ : Invertible (A + (b : 𝕜) • (Qᴴ * Q)) := invertibleOfIsUnitDet _ hF
  have hD : ((b : 𝕜)⁻¹ • (1 : Matrix κ κ 𝕜)) * ((b : 𝕜) • 1) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hb', one_smul, Matrix.one_mul]
  have _ : Invertible ((b : 𝕜) • (1 : Matrix κ κ 𝕜)) := invertibleOfLeftInverse _ _ hD
  have h1 := det_fromBlocks₁₁ (A + (b : 𝕜) • (Qᴴ * Q)) (-((b : 𝕜) • Qᴴ)) (-((b : 𝕜) • Qᴴ))ᴴ
    ((b : 𝕜) • (1 : Matrix κ κ 𝕜))
  have h2 := det_fromBlocks₂₂ (A + (b : 𝕜) • (Qᴴ * Q)) (-((b : 𝕜) • Qᴴ)) (-((b : 𝕜) • Qᴴ))ᴴ
    ((b : 𝕜) • (1 : Matrix κ κ 𝕜))
  have hinv : ⅟((b : 𝕜) • (1 : Matrix κ κ 𝕜)) = (b : 𝕜)⁻¹ • 1 := by
    rw [invOf_eq_nonsing_inv]
    exact inv_eq_left_inv hD
  have e : (-((b : 𝕜) • Qᴴ)) * ((b : 𝕜)⁻¹ • (1 : Matrix κ κ 𝕜)) * (-((b : 𝕜) • Qᴴ))ᴴ =
      (b : 𝕜) • (Qᴴ * Q) := by
    simp only [conjTranspose_neg, conjTranspose_smul, conjTranspose_conjTranspose,
      RCLike.star_def, RCLike.conj_ofReal, Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_neg,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hb', one_smul]
  rw [h1, hinv, e, add_sub_cancel_right, det_smul, det_one, mul_one, invOf_eq_nonsing_inv,
    ← penaltySchur_eq_sub_conjTranspose_mul_inv_mul] at h2
  exact h2

/-- **The determinant of one Gaussian block-spin step at a positive definite fine operator**:
for `A > 0` and `b > 0`, `det (A + b QᴴQ) · det (penaltySchur A Q b) = b^{#κ} det A` (the
hypotheses of `det_add_smul_conjTranspose_mul_mul_det_penaltySchur` hold: `A + b QᴴQ > 0`). -/
theorem PosDef.det_add_smul_conjTranspose_mul_mul_det_penaltySchur {A : Matrix ι ι 𝕜}
    (hA : A.PosDef) (Q : Matrix κ ι 𝕜) {b : ℝ} (hb : 0 < b) :
    (A + (b : 𝕜) • (Qᴴ * Q)).det * (penaltySchur A Q b).det =
      (b : 𝕜) ^ Fintype.card κ * A.det := by
  have hb' : (0 : 𝕜) ≤ b := RCLike.ofReal_nonneg.2 hb.le
  have hF : (A + (b : 𝕜) • (Qᴴ * Q)).PosDef :=
    hA.add_posSemidef ((posSemidef_conjTranspose_mul_self Q).smul hb')
  exact Matrix.det_add_smul_conjTranspose_mul_mul_det_penaltySchur Q hb.ne'
    ((isUnit_iff_isUnit_det _).1 hF.isUnit)

/-- **The penalty is an upper bound of the penalty Schur complement**: for `A ≥ 0` and `b ≥ 0`,
`penaltySchur A Q b ≤ b` in the Loewner order. -/
theorem PosSemidef.penaltySchur_le {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (Q : Matrix κ ι 𝕜)
    {b : ℝ} (hb : 0 ≤ b) : Matrix.penaltySchur A Q b ≤ b • (1 : Matrix κ κ 𝕜) := by
  have hb' : (0 : 𝕜) ≤ b := RCLike.ofReal_nonneg.2 hb
  have hF : (A + (b : 𝕜) • (Qᴴ * Q)).PosSemidef :=
    hA.add ((posSemidef_conjTranspose_mul_self Q).smul hb')
  have e : b • (1 : Matrix κ κ 𝕜) = (b : 𝕜) • 1 := by
    ext i j
    simp only [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
  have hb2 : (0 : 𝕜) ≤ (b : 𝕜) ^ 2 := by
    rw [← RCLike.ofReal_pow]
    exact RCLike.ofReal_nonneg.2 (sq_nonneg b)
  rw [Matrix.le_iff, e, Matrix.penaltySchur, sub_sub_cancel]
  exact (hF.inv.mul_mul_conjTranspose_same Q).smul hb2

variable {X : ℕ → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]

/-- **The iterated penalty Schur complement of a positive semidefinite matrix with nonnegative
penalties is positive semidefinite.** -/
theorem PosSemidef.penaltySchurIter {A : Matrix (X 0) (X 0) 𝕜} (hA : A.PosSemidef)
    (Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (k : ℕ) :
    (Matrix.penaltySchurIter A Q b k).PosSemidef := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    rw [penaltySchurIter_succ]
    exact ih.penaltySchur (Q k) (hb k)

/-- **Each iterated step is bounded by its penalty**: `D_{k+1} ≤ b_k` for `A ≥ 0` and
nonnegative penalties. -/
theorem PosSemidef.penaltySchurIter_succ_le {A : Matrix (X 0) (X 0) 𝕜} (hA : A.PosSemidef)
    (Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (k : ℕ) :
    Matrix.penaltySchurIter A Q b (k + 1) ≤ b k • (1 : Matrix (X (k + 1)) (X (k + 1)) 𝕜) := by
  rw [penaltySchurIter_succ]
  exact (hA.penaltySchurIter Q hb k).penaltySchur_le (Q k) (hb k)

end Matrix

/-- info:
'Matrix.det_add_smul_conjTranspose_mul_mul_det_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_add_smul_conjTranspose_mul_mul_det_penaltySchur

/-- info:
'Matrix.PosDef.det_add_smul_conjTranspose_mul_mul_det_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.det_add_smul_conjTranspose_mul_mul_det_penaltySchur

/-- info:
'Matrix.PosSemidef.penaltySchur_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosSemidef.penaltySchur_le

/-- info:
'Matrix.PosSemidef.penaltySchurIter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosSemidef.penaltySchurIter

/-- info:
'Matrix.PosSemidef.penaltySchurIter_succ_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosSemidef.penaltySchurIter_succ_le
