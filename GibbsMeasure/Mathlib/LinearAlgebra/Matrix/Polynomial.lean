/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Evaluating the determinant of a polynomial matrix

A square matrix `P` with entries in `R[X]` evaluated at `z` is `P.map (eval z)`; its determinant
is the evaluation of `det P` (`Matrix.det_map_eval`). Over an integral domain, if the evaluated
determinant is non-zero at one point, `det P ≠ 0` and the evaluated determinant vanishes at
finitely many points only (`Matrix.finite_setOf_det_map_eval_eq_zero`). This is how a matrix
pencil `A + z B + z² C` with `det A ≠ 0` is shown to be invertible at all but finitely many `z`.

Searched (pin `d13f23b7`): `Polynomial.eval_det` (`Mathlib/RingTheory/MatrixPolynomialAlgebra`)
evaluates through `matPolyEquiv` at a scalar matrix, not entrywise; `RingHom.map_det` is the
entrywise statement for a ring hom, specialized here to `Polynomial.evalRingHom`.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Evaluation commutes with the determinant**: `det (P (z)) = (det P)(z)`. -/
theorem det_map_eval (P : Matrix n n R[X]) (z : R) : (P.map (eval z)).det = eval z P.det :=
  ((evalRingHom z).map_det P).symm

/-- **A polynomial matrix invertible at one point is invertible at all but finitely many
points**: if `det (P (z₀)) ≠ 0`, then `det (P (z)) = 0` for finitely many `z` only. -/
theorem finite_setOf_det_map_eval_eq_zero [IsDomain R] {P : Matrix n n R[X]} {z₀ : R}
    (h : (P.map (eval z₀)).det ≠ 0) : {z | (P.map (eval z)).det = 0}.Finite := by
  simp only [det_map_eval] at h ⊢
  exact finite_setOfPred_isRoot fun hP ↦ h (by rw [hP, eval_zero])

end Matrix
