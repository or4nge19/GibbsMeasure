/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Hadamard frame of the Pauli matrices

The Hadamard matrix `H = (σ₁ + σ₃)/√2 = !![1, 1; 1, -1]/√2` (`Matrix.pauliHadamard`) is a
Hermitian involution (`conjTranspose_pauliHadamard`, `pauliHadamard_mul_self`), hence unitary,
and conjugates `σ₁` to `σ₃` (`pauliHadamard_mul_pauli_zero_mul`): it is the spin frame in which
`σ₁`, the Pauli matrix of the first coordinate direction, is diagonal.

Searched (pin `d13f23b7`): Mathlib's `Matrix.hadamard` is the entrywise product, not this matrix;
no Hadamard gate is in Mathlib.
-/

@[expose] public section

namespace Matrix

/-- **The Hadamard frame** `H = (σ₁ + σ₃)/√2 = !![1, 1; 1, -1]/√2`: a Hermitian involution
exchanging `σ₁` and `σ₃` by conjugation. -/
noncomputable def pauliHadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  (((√2)⁻¹ : ℝ) : ℂ) • (pauli 0 + pauli 2)

theorem conjTranspose_pauliHadamard : pauliHadamardᴴ = pauliHadamard := by
  rw [pauliHadamard, conjTranspose_smul, conjTranspose_add, (isHermitian_pauli 0).eq,
    (isHermitian_pauli 2).eq]
  simp [Complex.conj_ofReal]

theorem ofReal_inv_sqrt_two_mul_self : ((((√2)⁻¹ : ℝ) : ℂ)) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
  push_cast
  ring

theorem pauliHadamard_mul_self : pauliHadamard * pauliHadamard = 1 := by
  have h := pauli_mul_add_pauli_mul 0 2
  simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h
  rw [pauliHadamard, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ofReal_inv_sqrt_two_mul_self,
    add_mul, mul_add, mul_add, pauli_mul_self, pauli_mul_self,
    show (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauli 0 * pauli 2 + (pauli 2 * pauli 0 + 1) =
      (pauli 0 * pauli 2 + pauli 2 * pauli 0) + (1 + 1) by abel, h, zero_add, smul_add,
    ← add_smul]
  norm_num

/-- **The Hadamard frame carries `σ₁` to `σ₃`**: `H σ₁ H = σ₃`. -/
theorem pauliHadamard_mul_pauli_zero_mul : pauliHadamard * pauli 0 * pauliHadamard = pauli 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliHadamard, pauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp only [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two] <;> push_cast <;> ring

end Matrix
