/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The adjugate of a `2 × 2` matrix

For a square matrix indexed by a type with two elements the adjugate has the same trace as the
matrix (`Matrix.trace_adjugate_of_card_eq_two`), so a matrix of determinant `1` and its inverse
have the same trace (`Matrix.trace_inv_of_card_eq_two`): `tr V⁻¹ = tr V` on `SL(2)`. On
`Fin 2` the adjugate is `tr M • 1 - M` (`Matrix.adjugate_fin_two_eq_trace_smul_one_sub`).
-/

@[expose] public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **The adjugate of a `2 × 2` matrix has the same trace.** -/
theorem trace_adjugate_of_card_eq_two (hn : Fintype.card n = 2) (A : Matrix n n R) :
    A.adjugate.trace = A.trace := by
  let e : Fin 2 ≃ n := (Fintype.equivFinOfCardEq hn).symm
  have h (B : Matrix n n R) : (B.submatrix e e).trace = B.trace := by
    simp only [trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp e fun i ↦ B i i
  rw [← h A.adjugate, ← adjugate_submatrix_equiv_self, ← h A, adjugate_fin_two, trace_fin_two,
    trace_fin_two]
  simp [add_comm]

/-- **On `SL(2)` the inverse has the same trace**: `tr A⁻¹ = tr A` for `det A = 1`. -/
theorem trace_inv_of_card_eq_two (hn : Fintype.card n = 2) {A : Matrix n n R} (hA : A.det = 1) :
    A⁻¹.trace = A.trace := by
  rw [inv_def, hA, Ring.inverse_one, one_smul, trace_adjugate_of_card_eq_two hn]

/-- **The adjugate of a `2 × 2` matrix** is `tr M • 1 - M`. -/
theorem adjugate_fin_two_eq_trace_smul_one_sub {S : Type*} [CommRing S]
    (M : Matrix (Fin 2) (Fin 2) S) : adjugate M = trace M • 1 - M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two]

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.adjugate_fin_two_eq_trace_smul_one_sub' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.adjugate_fin_two_eq_trace_smul_one_sub
