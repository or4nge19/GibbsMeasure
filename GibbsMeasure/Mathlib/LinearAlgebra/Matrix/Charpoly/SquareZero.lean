/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# Determinants of perturbations of square-zero matrices

For a square matrix `C` with `C * C = 0` and rectangular `U`, `V`, the factorization
`1 + U V + C = (1 + C) (1 + (1 - C) U V)` and Sylvester's identity give
`det (1 + (U V + C)) = det (1 + C) det (1 + V U - V C U)`
(`Matrix.det_one_add_mul_add_of_mul_self_eq_zero`). Over a domain a nilpotent matrix has
reversed characteristic polynomial `1` (`Matrix.charpolyRev_eq_one_of_isNilpotent`), so
`det (1 + X • C) = 1` when `C * C = 0` (`Matrix.det_one_add_X_smul_of_mul_self_eq_zero`);
`Matrix.eval_det_one_add_X_smul` evaluates `det (1 + X • M)`. The
first coefficient of a power of a polynomial with constant coefficient one is
`Polynomial.coeff_one_pow_of_coeff_zero_eq_one`.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R]

/-- **A rank-structured perturbation of a square-zero matrix**: if `C * C = 0`, then
`det (1 + (U V + C)) = det (1 + C) det (1 + V U - V C U)`. -/
theorem det_one_add_mul_add_of_mul_self_eq_zero (U : Matrix n m R) (V : Matrix m n R)
    (C : Matrix n n R) (hC : C * C = 0) :
    det (1 + (U * V + C)) = det (1 + C) * det (1 + V * U - V * C * U) := by
  have h1 : (1 + C) * (1 - C) = 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hC, sub_zero,
      sub_add_cancel]
  have h2 : 1 + (U * V + C) = (1 + C) * (1 + (1 - C) * U * V) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
    abel
  rw [h2, det_mul, det_one_add_mul_comm, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, ← Matrix.mul_assoc, add_sub_assoc]

/-- **A nilpotent matrix over a domain has reversed characteristic polynomial `1`**. -/
theorem charpolyRev_eq_one_of_isNilpotent [IsDomain R] {M : Matrix n n R} (hM : IsNilpotent M) :
    M.charpolyRev = 1 := by
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 (isUnit_charpolyRev_of_isNilpotent hM)
  have h0 := eval_charpolyRev (M := M)
  rw [← hr, eval_C] at h0
  rw [← hr, h0, map_one]

/-- **`det (1 + X • C) = 1` for a square-zero matrix over a domain**. -/
theorem det_one_add_X_smul_of_mul_self_eq_zero [IsDomain R] {C : Matrix n n R}
    (hC : C * C = 0) : det (1 + (X : R[X]) • C.map Polynomial.C) = 1 := by
  have hN : IsNilpotent (-C) := ⟨2, by rw [pow_two, neg_mul_neg, hC]⟩
  have h := charpolyRev_eq_one_of_isNilpotent hN
  rwa [charpolyRev, Matrix.map_neg _ (map_neg Polynomial.C), smul_neg, sub_neg_eq_add] at h

/-- **Evaluating `det (1 + X • M)`** at `t` gives `det (1 + t • M)`. -/
theorem eval_det_one_add_X_smul (M : Matrix n n R) (t : R) :
    (det (1 + (X : R[X]) • M.map Polynomial.C)).eval t = det (1 + t • M) := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, one_apply_eq,
      Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_one, eval_mul, eval_X, eval_C]
  · simp only [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, one_apply_ne h,
      Matrix.smul_apply,
      smul_eq_mul, coe_evalRingHom, eval_add, eval_zero, eval_mul, eval_X, eval_C]

end Matrix

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- **The first coefficient of a power**: if `f.coeff 0 = 1`, then
`(f ^ k).coeff 1 = k f.coeff 1`. -/
theorem coeff_one_pow_of_coeff_zero_eq_one {f : R[X]} (hf : f.coeff 0 = 1) (k : ℕ) :
    (f ^ k).coeff 1 = k * f.coeff 1 := by
  induction k with
  | zero => simp [coeff_one]
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, zero_add, coeff_zero_eq_eval_zero (f ^ k), eval_pow,
      ← coeff_zero_eq_eval_zero, hf, one_pow, ih]
    push_cast
    ring

end Polynomial
