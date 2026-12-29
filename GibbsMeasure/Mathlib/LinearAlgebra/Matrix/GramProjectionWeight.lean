/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Gram projections and the weight of a constraint

Over a commutative star ring, let `A_a = Δ + q* a q` for a matrix `Δ`, a constraint `q` and
matrix weight `a`. The column span of `X_a = A_a⁻¹ q*` does not depend on the weight:
`X_a = X_b (1 + (b - a) q A_a⁻¹ q*)` (`Matrix.inv_add_mul_mul_conjTranspose_eq`). Hence the Gram
projection `X_a (X_a* X_a)⁻¹ X_a*` is the same for all weights
(`Matrix.gram_inv_add_mul_eq`); a Gram projection only depends on the column space
(`Matrix.mul_inv_conjTranspose_mul_eq_of_eq_mul`). For Hermitian `Δ` and self-adjoint
weights, this gives independence of the Landau projection `R = 1 - G′ Q′* (Q′ G′² Q′*)⁻¹ Q′ G′`,
`G′ = (Δ + Q′* a Q′)⁻¹`, of the weight `a` (T. Bałaban, CMP 99 (1985), (3.25)), in a form that
needs neither an invertible `Δ` nor a real structure. The constrained inverse `G′ R` is
independent of arbitrary matrix weights as well (`Matrix.inv_mul_one_sub_gram_inv_add_mul_eq`),
The reference operator must be Hermitian, both regularized operators invertible,
and the reference Gram matrix invertible.
The old scalar-weight forms are corollaries of the matrix-weight statements. This complements
`GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjection` (the Gram projection as a star
projection, and Bałaban's (3.25) for the real constrained range).
-/

@[expose] public section

open Matrix

namespace Matrix

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n m : Type*} [Fintype n] [Fintype m]
  [DecidableEq n] [DecidableEq m]

omit [DecidableEq n] in
/-- **The Gram projection depends only on the column space**: if `X = Y Λ` with `Λ` invertible,
then `X (X* X)⁻¹ X* = Y (Y* Y)⁻¹ Y*`. -/
theorem mul_inv_conjTranspose_mul_eq_of_eq_mul {X Y : Matrix n m 𝕜} {Λ : Matrix m m 𝕜}
    (hXY : X = Y * Λ) (hΛ : IsUnit Λ.det) :
    X * (Xᴴ * X)⁻¹ * Xᴴ = Y * (Yᴴ * Y)⁻¹ * Yᴴ := by
  have hΛs : IsUnit Λᴴ.det := by rw [det_conjTranspose]; exact hΛ.star
  have hG : Xᴴ * X = Λᴴ * (Yᴴ * Y) * Λ := by
    rw [hXY, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hG, mul_inv_rev, mul_inv_rev, hXY, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Λ, mul_nonsing_inv _ hΛ, Matrix.one_mul, ← Matrix.mul_assoc Λᴴ⁻¹,
    nonsing_inv_mul _ hΛs, Matrix.one_mul]

/-- The resolvent identity for arbitrary matrix weights of the same constraint. -/
theorem inv_add_mul_mul_conjTranspose_eq (Δ : Matrix n n 𝕜) (q : Matrix m n 𝕜) {a b : Matrix m m 𝕜}
    (ha : IsUnit (Δ + qᴴ * a * q).det) (hb : IsUnit (Δ + qᴴ * b * q).det) :
    (Δ + qᴴ * a * q)⁻¹ * qᴴ =
      (Δ + qᴴ * b * q)⁻¹ * qᴴ * (1 + (b - a) * q * (Δ + qᴴ * a * q)⁻¹ * qᴴ) := by
  have h : (Δ + qᴴ * b * q) * ((Δ + qᴴ * a * q)⁻¹ * qᴴ) =
      qᴴ * (1 + (b - a) * q * (Δ + qᴴ * a * q)⁻¹ * qᴴ) := by
    have e : Δ + qᴴ * b * q = (Δ + qᴴ * a * q) + qᴴ * (b - a) * q := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e, Matrix.add_mul, ← Matrix.mul_assoc, mul_nonsing_inv _ ha, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  calc (Δ + qᴴ * a * q)⁻¹ * qᴴ
      = (Δ + qᴴ * b * q)⁻¹ * ((Δ + qᴴ * b * q) * ((Δ + qᴴ * a * q)⁻¹ * qᴴ)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hb, Matrix.one_mul]
    _ = _ := by rw [h, ← Matrix.mul_assoc]

/-- The Gram projection of a constraint is independent of its matrix weight.
Only one of the two Gram matrices is assumed invertible. -/
theorem gram_inv_add_mul_eq (Δ : Matrix n n 𝕜) (q : Matrix m n 𝕜) {a b : Matrix m m 𝕜}
    (ha : IsUnit (Δ + qᴴ * a * q).det) (hb : IsUnit (Δ + qᴴ * b * q).det)
    (hXa : IsUnit (((Δ + qᴴ * a * q)⁻¹ * qᴴ)ᴴ * ((Δ + qᴴ * a * q)⁻¹ * qᴴ)).det) :
    (Δ + qᴴ * a * q)⁻¹ * qᴴ *
        (((Δ + qᴴ * a * q)⁻¹ * qᴴ)ᴴ * ((Δ + qᴴ * a * q)⁻¹ * qᴴ))⁻¹ *
        ((Δ + qᴴ * a * q)⁻¹ * qᴴ)ᴴ =
      (Δ + qᴴ * b * q)⁻¹ * qᴴ *
        (((Δ + qᴴ * b * q)⁻¹ * qᴴ)ᴴ * ((Δ + qᴴ * b * q)⁻¹ * qᴴ))⁻¹ *
        ((Δ + qᴴ * b * q)⁻¹ * qᴴ)ᴴ := by
  set Xa := (Δ + qᴴ * a * q)⁻¹ * qᴴ
  set Xb := (Δ + qᴴ * b * q)⁻¹ * qᴴ
  set Λ := 1 + (b - a) * q * (Δ + qᴴ * a * q)⁻¹ * qᴴ
  set Λ' := 1 + (a - b) * q * (Δ + qᴴ * b * q)⁻¹ * qᴴ
  have h1 : Xa = Xb * Λ := inv_add_mul_mul_conjTranspose_eq Δ q ha hb
  have h2 : Xb = Xa * Λ' := inv_add_mul_mul_conjTranspose_eq Δ q hb ha
  have h3 : Xa * (Λ' * Λ) = Xa * (1 : Matrix m m 𝕜) := by
    rw [← Matrix.mul_assoc, ← h2, ← h1, Matrix.mul_one]
  have h4 : Λ' * Λ = 1 := by
    have := congrArg (fun Z ↦ (Xaᴴ * Xa)⁻¹ * (Xaᴴ * Z)) h3
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hXa, Matrix.one_mul] using this
  have hΛ : IsUnit Λ.det := by
    have := congrArg det h4
    rw [det_mul, det_one] at this
    rw [mul_comm] at this
    exact IsUnit.of_mul_eq_one (det Λ') this
  exact mul_inv_conjTranspose_mul_eq_of_eq_mul h1 hΛ

/-- The constrained inverse `G R` is independent of the matrix weight.
The reference operator is Hermitian; the second weight needs only an invertible operator.
This is the matrix algebra behind rs17 (52.22), including nonconstant cell weights. -/
theorem inv_mul_one_sub_gram_inv_add_mul_eq (Δ : Matrix n n 𝕜) (q : Matrix m n 𝕜)
    {a b : Matrix m m 𝕜}
    (hH : (Δ + qᴴ * a * q).IsHermitian)
    (ha : IsUnit (Δ + qᴴ * a * q).det) (hb : IsUnit (Δ + qᴴ * b * q).det)
    (hXa : IsUnit (((Δ + qᴴ * a * q)⁻¹ * qᴴ)ᴴ * ((Δ + qᴴ * a * q)⁻¹ * qᴴ)).det) :
    (Δ + qᴴ * a * q)⁻¹ *
        (1 - (Δ + qᴴ * a * q)⁻¹ * qᴴ *
          (((Δ + qᴴ * a * q)⁻¹ * qᴴ)ᴴ * ((Δ + qᴴ * a * q)⁻¹ * qᴴ))⁻¹ *
          ((Δ + qᴴ * a * q)⁻¹ * qᴴ)ᴴ) =
      (Δ + qᴴ * b * q)⁻¹ *
        (1 - (Δ + qᴴ * b * q)⁻¹ * qᴴ *
          (((Δ + qᴴ * b * q)⁻¹ * qᴴ)ᴴ * ((Δ + qᴴ * b * q)⁻¹ * qᴴ))⁻¹ *
          ((Δ + qᴴ * b * q)⁻¹ * qᴴ)ᴴ) := by
  let Ba := Δ + qᴴ * a * q
  let Bb := Δ + qᴴ * b * q
  let X := Ba⁻¹ * qᴴ
  let R := 1 - X * (Xᴴ * X)⁻¹ * Xᴴ
  have hs : Xᴴ = q * Ba⁻¹ := by
    dsimp only [X]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hH.inv.eq]
  have hkill : q * (Ba⁻¹ * R) = 0 := by
    rw [← Matrix.mul_assoc, ← hs]
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [← Matrix.mul_assoc]
    rw [mul_nonsing_inv _ hXa, Matrix.one_mul, sub_self]
  have he : Bb = Ba + qᴴ * (b - a) * q := by
    dsimp only [Ba, Bb]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hp : Bb * (Ba⁻¹ * R) = R := by
    calc
      _ = (Ba * Ba⁻¹) * R + qᴴ * (b - a) * (q * (Ba⁻¹ * R)) := by
        rw [he, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [mul_nonsing_inv _ ha, hkill, Matrix.mul_zero, Matrix.one_mul, add_zero]
  change Ba⁻¹ * R = _
  calc
    _ = Bb⁻¹ * (Bb * (Ba⁻¹ * R)) := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hb, Matrix.one_mul]
    _ = Bb⁻¹ * R := by rw [hp]
    _ = _ := by
      dsimp only [R, X, Ba, Bb]
      rw [gram_inv_add_mul_eq Δ q ha hb hXa]

/-- The scalar-weight specialization of `inv_add_mul_mul_conjTranspose_eq`. -/
theorem inv_add_smul_mul_conjTranspose_eq (Δ : Matrix n n 𝕜) (q : Matrix m n 𝕜) {a b : 𝕜}
    (ha : IsUnit (Δ + a • (qᴴ * q)).det) (hb : IsUnit (Δ + b • (qᴴ * q)).det) :
    (Δ + a • (qᴴ * q))⁻¹ * qᴴ =
      (Δ + b • (qᴴ * q))⁻¹ * qᴴ * (1 + (b - a) • (q * (Δ + a • (qᴴ * q))⁻¹ * qᴴ)) := by
  have ha' : IsUnit (Δ + qᴴ * (a • (1 : Matrix m m 𝕜)) * q).det := by
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] using ha
  have hb' : IsUnit (Δ + qᴴ * (b • (1 : Matrix m m 𝕜)) * q).det := by
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] using hb
  simpa only [← sub_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one] using inv_add_mul_mul_conjTranspose_eq Δ q ha' hb'

/-- The scalar-weight specialization of `gram_inv_add_mul_eq`. -/
theorem gram_inv_add_smul_eq (Δ : Matrix n n 𝕜) (q : Matrix m n 𝕜) {a b : 𝕜}
    (ha : IsUnit (Δ + a • (qᴴ * q)).det) (hb : IsUnit (Δ + b • (qᴴ * q)).det)
    (hXa : IsUnit (((Δ + a • (qᴴ * q))⁻¹ * qᴴ)ᴴ * ((Δ + a • (qᴴ * q))⁻¹ * qᴴ)).det) :
    (Δ + a • (qᴴ * q))⁻¹ * qᴴ *
        (((Δ + a • (qᴴ * q))⁻¹ * qᴴ)ᴴ * ((Δ + a • (qᴴ * q))⁻¹ * qᴴ))⁻¹ *
        ((Δ + a • (qᴴ * q))⁻¹ * qᴴ)ᴴ =
      (Δ + b • (qᴴ * q))⁻¹ * qᴴ *
        (((Δ + b • (qᴴ * q))⁻¹ * qᴴ)ᴴ * ((Δ + b • (qᴴ * q))⁻¹ * qᴴ))⁻¹ *
        ((Δ + b • (qᴴ * q))⁻¹ * qᴴ)ᴴ := by
  have ha' : IsUnit (Δ + qᴴ * (a • (1 : Matrix m m 𝕜)) * q).det := by
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] using ha
  have hb' : IsUnit (Δ + qᴴ * (b • (1 : Matrix m m 𝕜)) * q).det := by
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] using hb
  have hXa' : IsUnit (((Δ + qᴴ * (a • (1 : Matrix m m 𝕜)) * q)⁻¹ * qᴴ)ᴴ *
      ((Δ + qᴴ * (a • (1 : Matrix m m 𝕜)) * q)⁻¹ * qᴴ)).det := by
    simpa only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] using hXa
  simpa only [← sub_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one] using gram_inv_add_mul_eq Δ q ha' hb' hXa'

end Matrix
