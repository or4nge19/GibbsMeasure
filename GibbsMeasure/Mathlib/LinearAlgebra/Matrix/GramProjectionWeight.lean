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

For `A_a = Δ + a q* q` (a form `Δ` on `ℂ^n`, a constraint `q : ℂ^n → ℂ^m`, a weight `a`),
the columns of `X_a = A_a⁻¹ q*` span a space that does not depend on the weight:
`X_a = X_b (1 + (b - a) q A_a⁻¹ q*)` (`Matrix.inv_add_smul_mul_conjTranspose_eq`). Hence the Gram
projection `X_a (X_a* X_a)⁻¹ X_a*` is the same for all weights
(`Matrix.gram_inv_add_smul_eq`); a Gram projection only depends on the column space
(`Matrix.mul_inv_conjTranspose_mul_eq_of_eq_mul`). For the averaged complex this is the
independence of the Landau projection `R = 1 - G′ Q′* (Q′ G′² Q′*)⁻¹ Q′ G′`,
`G′ = (Δ + a Q′* Q′)⁻¹`, of the weight `a` (T. Bałaban, CMP 99 (1985), (3.25)), in a form that
needs neither an invertible `Δ` nor a real structure. It complements
`GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjection` (the Gram projection as a star
projection, and Bałaban's (3.25) for the real constrained range).
-/

@[expose] public section

open Matrix

namespace Matrix

variable {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] {n m : Type*} [Fintype n] [Fintype m]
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

/-- **The resolvent identity along a rank-`m` perturbation**: for `A_a = Δ + a q* q`,
`A_a⁻¹ q* = A_b⁻¹ q* (1 + (b - a) q A_a⁻¹ q*)` when `A_a`, `A_b` are invertible. -/
theorem inv_add_smul_mul_conjTranspose_eq (Δ : Matrix n n 𝕜) (q : Matrix m n 𝕜) {a b : 𝕜}
    (ha : IsUnit (Δ + a • (qᴴ * q)).det) (hb : IsUnit (Δ + b • (qᴴ * q)).det) :
    (Δ + a • (qᴴ * q))⁻¹ * qᴴ =
      (Δ + b • (qᴴ * q))⁻¹ * qᴴ * (1 + (b - a) • (q * (Δ + a • (qᴴ * q))⁻¹ * qᴴ)) := by
  have h : (Δ + b • (qᴴ * q)) * ((Δ + a • (qᴴ * q))⁻¹ * qᴴ) =
      qᴴ * (1 + (b - a) • (q * (Δ + a • (qᴴ * q))⁻¹ * qᴴ)) := by
    have e : Δ + b • (qᴴ * q) = (Δ + a • (qᴴ * q)) + (b - a) • (qᴴ * q) := by
      rw [sub_smul]; abel
    rw [e, Matrix.add_mul, ← Matrix.mul_assoc, mul_nonsing_inv _ ha, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  calc (Δ + a • (qᴴ * q))⁻¹ * qᴴ
      = (Δ + b • (qᴴ * q))⁻¹ * ((Δ + b • (qᴴ * q)) * ((Δ + a • (qᴴ * q))⁻¹ * qᴴ)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hb, Matrix.one_mul]
    _ = _ := by rw [h, ← Matrix.mul_assoc]

/-- **The Gram projection of the constraint does not depend on its weight**: for `A_a = Δ + a q* q`
invertible for `a` and `b`, with `X_a = A_a⁻¹ q*` of full column rank (`X_a* X_a` invertible),
the Gram projections of `X_a` and `X_b` agree. -/
theorem gram_inv_add_smul_eq (Δ : Matrix n n 𝕜) (q : Matrix m n 𝕜) {a b : 𝕜}
    (ha : IsUnit (Δ + a • (qᴴ * q)).det) (hb : IsUnit (Δ + b • (qᴴ * q)).det)
    (hXa : IsUnit (((Δ + a • (qᴴ * q))⁻¹ * qᴴ)ᴴ * ((Δ + a • (qᴴ * q))⁻¹ * qᴴ)).det) :
    (Δ + a • (qᴴ * q))⁻¹ * qᴴ *
        (((Δ + a • (qᴴ * q))⁻¹ * qᴴ)ᴴ * ((Δ + a • (qᴴ * q))⁻¹ * qᴴ))⁻¹ *
        ((Δ + a • (qᴴ * q))⁻¹ * qᴴ)ᴴ =
      (Δ + b • (qᴴ * q))⁻¹ * qᴴ *
        (((Δ + b • (qᴴ * q))⁻¹ * qᴴ)ᴴ * ((Δ + b • (qᴴ * q))⁻¹ * qᴴ))⁻¹ *
        ((Δ + b • (qᴴ * q))⁻¹ * qᴴ)ᴴ := by
  set Xa := (Δ + a • (qᴴ * q))⁻¹ * qᴴ
  set Xb := (Δ + b • (qᴴ * q))⁻¹ * qᴴ
  set Λ := 1 + (b - a) • (q * (Δ + a • (qᴴ * q))⁻¹ * qᴴ)
  set Λ' := 1 + (a - b) • (q * (Δ + b • (qᴴ * q))⁻¹ * qᴴ)
  have h1 : Xa = Xb * Λ := inv_add_smul_mul_conjTranspose_eq Δ q ha hb
  have h2 : Xb = Xa * Λ' := inv_add_smul_mul_conjTranspose_eq Δ q hb ha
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

end Matrix
