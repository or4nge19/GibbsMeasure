/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# The Woodbury identity from two resolvents

Let `A` and `A_y = A - U C V` both be invertible, with inverses `S` and `S_y`, and let `C` have a
two-sided inverse `C'`. Without assuming that the "coarse" matrix `C' - V S U` is invertible,
it is, with inverse

  `Γ = C + C V S_y U C`,

and the fine inverses are related by `S_y = S + S U Γ V S` (`coarse_mul_resolvent_eq_one`,
`resolvent_mul_coarse_eq_one`, `resolvent_eq_add`). The proof uses only the two resolvent
identities `S_y - S = S (U C V) S_y = S_y (U C V) S`.

This is FBM1 Proposition 4.2 (`prop:fine-coarse-resolvents`) in abstract form: `A = F_∞`,
`A_y = F_y`, `U = b 𝒬♯`, `V = b 𝒬`, `C = 𝓑_{k,y}`, `C' = b + b_L P_L + i γ₅ y`.

Searched (pin `d13f23b7`): `Matrix.add_mul_mul_inv_eq_sub` (Woodbury) assumes `C` and
`C⁻¹ + V A⁻¹ U` invertible; `Matrix.coarse_inv_eq`
(`GibbsMeasure/Mathlib/LinearAlgebra/Matrix/AccretiveInverse.lean`) is the scalar case
`C = b⁻¹`, `y = ∞`, stated through `G = A - b Q♯Q`.
-/

@[expose] public section

namespace Matrix

variable {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Ring R]
  {A Ay S Sy : Matrix n n R} {U : Matrix n m R} {V : Matrix m n R} {C C' : Matrix m m R}

omit [DecidableEq m] in
/-- The two resolvent identities `S_y - S = S (U C V) S_y = S_y (U C V) S`. -/
theorem resolvent_sub_eq (hA : S * A = 1) (hA' : A * S = 1) (hAy : Ay * Sy = 1)
    (hAy' : Sy * Ay = 1) (hy : Ay = A - U * C * V) :
    Sy - S = S * (U * C * V) * Sy ∧ Sy - S = Sy * (U * C * V) * S := by
  constructor
  · have h : S * Ay * Sy = S := by rw [Matrix.mul_assoc, hAy, Matrix.mul_one]
    rw [hy, Matrix.mul_sub, Matrix.sub_mul, hA, Matrix.one_mul] at h
    calc Sy - S = Sy - (Sy - S * (U * C * V) * Sy) := by rw [h]
      _ = S * (U * C * V) * Sy := sub_sub_cancel _ _
  · have h : Sy * Ay * S = S := by rw [hAy', Matrix.one_mul]
    rw [hy, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Sy A, hA', Matrix.mul_one] at h
    calc Sy - S = Sy - (Sy - Sy * (U * C * V) * S) := by rw [h]
      _ = Sy * (U * C * V) * S := sub_sub_cancel _ _

/-- **The coarse matrix times its inverse**: `(C' - V S U) (C + C V S_y U C) = 1`. -/
theorem coarse_mul_resolvent_eq_one (hA : S * A = 1) (hA' : A * S = 1) (hAy : Ay * Sy = 1)
    (hAy' : Sy * Ay = 1) (hy : Ay = A - U * C * V) (hC' : C' * C = 1) :
    (C' - V * S * U) * (C + C * V * Sy * U * C) = 1 := by
  obtain ⟨h1, -⟩ := resolvent_sub_eq hA hA' hAy hAy' hy
  have key : V * (Sy - S - S * (U * C * V) * Sy) * U * C = 0 := by
    rw [h1, sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  calc (C' - V * S * U) * (C + C * V * Sy * U * C)
      = C' * C + C' * C * V * Sy * U * C - V * S * U * C -
          V * S * (U * C * V) * Sy * U * C := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
    _ = 1 + V * (Sy - S - S * (U * C * V) * Sy) * U * C := by
        rw [hC', Matrix.one_mul]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
    _ = 1 := by rw [key, add_zero]

/-- **The inverse times the coarse matrix**: `(C + C V S_y U C) (C' - V S U) = 1`. -/
theorem resolvent_mul_coarse_eq_one (hA : S * A = 1) (hA' : A * S = 1) (hAy : Ay * Sy = 1)
    (hAy' : Sy * Ay = 1) (hy : Ay = A - U * C * V) (hC : C * C' = 1) :
    (C + C * V * Sy * U * C) * (C' - V * S * U) = 1 := by
  obtain ⟨-, h2⟩ := resolvent_sub_eq hA hA' hAy hAy' hy
  have key : C * V * (Sy - S - Sy * (U * C * V) * S) * U = 0 := by
    rw [h2, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  calc (C + C * V * Sy * U * C) * (C' - V * S * U)
      = C * C' - C * V * S * U + C * V * Sy * U * (C * C') -
          C * V * Sy * (U * C * V) * S * U := by
        simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
        abel
    _ = 1 + C * V * (Sy - S - Sy * (U * C * V) * S) * U := by
        rw [hC, Matrix.mul_one]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
    _ = 1 := by rw [key, add_zero]

omit [DecidableEq m] in
/-- **The fine inverses through the coarse one**: `S_y = S + S U (C + C V S_y U C) V S`. -/
theorem resolvent_eq_add (hA : S * A = 1) (hA' : A * S = 1) (hAy : Ay * Sy = 1)
    (hAy' : Sy * Ay = 1) (hy : Ay = A - U * C * V) :
    Sy = S + S * U * (C + C * V * Sy * U * C) * V * S := by
  obtain ⟨h1, h2⟩ := resolvent_sub_eq hA hA' hAy hAy' hy
  have e : S * U * (C + C * V * Sy * U * C) * V * S =
      S * (U * C * V) * (S + Sy * (U * C * V) * S) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hS : S + Sy * (U * C * V) * S = Sy := by
    rw [← h2]
    abel
  rw [e, hS, ← h1]
  abel

end Matrix
