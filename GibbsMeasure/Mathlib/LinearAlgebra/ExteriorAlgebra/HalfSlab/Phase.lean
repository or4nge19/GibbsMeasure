/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# Boundary phase changes in half-slab matrices

Changing the phases of the boundary modes transports the existing slab fermion matrix
by the corresponding exterior occupation matrices. Its magnetic weights obey the same
transport law. These identities retain the boundary monomials in the Berezin integral.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ExteriorAlgebra

/-- Boundary phase changes act on the two indices of the native slab fermion matrix.
The reflected boundary carries conjugate phases. No change of the slab integrand is made. -/
theorem fockWeight_mul_slabFermionMatrix_mul_conjTranspose
    {R κ : Type*} [CommRing R] [StarRing R] [LinearOrder κ] [Fintype κ]
    (d d' : κ ×ₗ Fin 2 → R) (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    fockWeight d * slabFermionMatrix x * (fockWeight d')ᴴ =
      Matrix.of fun I I' ↦ berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (((∏ m ∈ I, d m) • upMonomial I) * x *
          CliffordAlgebra.reverse ((star (∏ m ∈ I', d' m)) • loMonomial I')) := by
  ext I I'
  simp only [fockWeight, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Pi.star_apply, slabFermionMatrix_apply, Matrix.of_apply,
    map_smul, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  ring

/-- Crossing weights commute with boundary phase changes, so the weighted half-slab matrix
is the same Berezin boundary transport between its original square-root weights. -/
theorem fockWeight_mul_weightedSlabFermionMatrix_mul_conjTranspose
    {κ : Type*} [LinearOrder κ] [Fintype κ]
    (d d' : κ ×ₗ Fin 2 → ℂ) (ω ω' : κ ×ₗ Fin 2 → ℝ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    fockWeight d * weightedSlabFermionMatrix ω ω' x * (fockWeight d')ᴴ =
      fockWeight (fun m ↦ (√(ω m) : ℂ)) *
        (Matrix.of fun I I' ↦ berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
          (((∏ m ∈ I, d m) • upMonomial I) * x *
            CliffordAlgebra.reverse ((star (∏ m ∈ I', d' m)) • loMonomial I'))) *
        fockWeight (fun m ↦ (√(ω' m) : ℂ)) := by
  rw [← fockWeight_mul_slabFermionMatrix_mul_conjTranspose]
  ext I I'
  simp only [weightedSlabFermionMatrix, fockWeight, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

end ExteriorAlgebra
