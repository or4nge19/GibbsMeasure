/-
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FinCases

/-!
# Pauli matrices

`Matrix.pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ` are the Pauli matrices `σˣ, σʸ, σᶻ`: Hermitian
(`Matrix.pauli_isHermitian`), involutive (`Matrix.pauli_mul_self`) and traceless
(`Matrix.trace_pauli`).

Ported from LieDynamics, `LieDynamics/ToMathlib/LinearAlgebra/Matrix/Pauli.lean` at `086a8cc`
(the definition and these three facts; the product identity, the `su(2)` bracket and the Pauli
basis stay there). Staged for `Mathlib.LinearAlgebra.Matrix.Pauli`; to be deleted when LieDynamics
or Mathlib is consumed at this pin.
-/

@[expose] public section

open Complex

namespace Matrix

/-- The Pauli matrices `σˣ = !![0, 1; 1, 0]`, `σʸ = !![0, -i; i, 0]`, `σᶻ = !![1, 0; 0, -1]`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

theorem pauli_mul_self (i : Fin 3) : pauli i * pauli i = 1 := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [pauli]

theorem pauli_isHermitian (i : Fin 3) : (pauli i).IsHermitian := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [pauli]

@[simp]
theorem trace_pauli (i : Fin 3) : trace (pauli i) = 0 := by
  fin_cases i <;> simp [pauli, trace, Fin.sum_univ_two]

end Matrix
