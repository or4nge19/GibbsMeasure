/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Chart

/-!
# Transposes of walk expansions

The transpose of a right walk product `P ω₀ T ω₁ ⋯ T ωₙ` is the left walk product
`T ωₙᵀ ⋯ T ω₁ᵀ P ω₀ᵀ` of the transposed pieces along the same walk, so transposition exchanges
the right and the left polymer kernels. This is the exchange behind FBM1's symmetrized polymer
propagator `S^{sy} = (S + S_L) / 2` and the transpose identities for the fermion kernels used in
NLM1's charge symmetry (QED3.tex:12461–12470 at 31a47c5).

* `Parametrix.transpose_walkProd`, `Parametrix.transpose_walkProdLeft`: the walk products.
* `Parametrix.transpose_polymerPart`, `Parametrix.transpose_weakenedSum`: transposition commutes
  with the polymer parts and the weakened sums.
* `Matrix.transpose_polymerKernel_one`, `Matrix.transpose_polymerKernelLeft`: the right polymer
  kernel (with `D = 1`) and the left one are exchanged.
* `Matrix.transpose_rowRestrict`, `Matrix.transpose_localOfRef`, `Matrix.transpose_localOfRefCol`:
  the row-local and the column-local operators are exchanged.
* `Matrix.transpose_chartInverse`: the local inverse on a chart commutes with transposition.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix

namespace Parametrix

section Walk

variable {ι m R : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]

/-- **The transpose of a right walk product is the left walk product of the transposes**:
`(P ω₀ T ω₁ ⋯ T ωₙ)ᵀ = T ωₙᵀ ⋯ T ω₁ᵀ P ω₀ᵀ`. -/
theorem transpose_walkProd (P T : ι → Matrix m m R) {n : ℕ} (ω : Fin (n + 1) → ι) :
    (walkProd P T ω)ᵀ = walkProdLeft (fun i ↦ (P i)ᵀ) (fun i ↦ (T i)ᵀ) ω := by
  rw [walkProd, walkProdLeft, Matrix.transpose_mul, Matrix.transpose_list_prod, List.map_ofFn]
  rfl

/-- **The transpose of a left walk product is the right walk product of the transposes**:
`(T ωₙ ⋯ T ω₁ P ω₀)ᵀ = P ω₀ᵀ T ω₁ᵀ ⋯ T ωₙᵀ`. -/
theorem transpose_walkProdLeft (P T : ι → Matrix m m R) {n : ℕ} (ω : Fin (n + 1) → ι) :
    (walkProdLeft P T ω)ᵀ = walkProd (fun i ↦ (P i)ᵀ) (fun i ↦ (T i)ᵀ) ω := by
  rw [walkProdLeft, walkProd, Matrix.transpose_mul, Matrix.transpose_list_prod,
    List.map_reverse, List.reverse_reverse, List.map_ofFn]
  rfl

end Walk

/-- **Transposition commutes with the polymer parts**: `(∑_{supp ω = Z} G ω)ᵀ =
∑_{supp ω = Z} (G ω)ᵀ`. -/
theorem transpose_polymerPart {α κ m n R : Type*} [DecidableEq κ] [AddCommMonoid R]
    [TopologicalSpace R] [T2Space R] (supp : α → Finset κ) (G : α → Matrix m n R)
    (Z : Finset κ) :
    (polymerPart supp G Z)ᵀ = polymerPart supp (fun ω ↦ (G ω)ᵀ) Z := by
  rw [polymerPart, polymerPart, Matrix.transpose_tsum]
  congr 1
  funext ω
  split_ifs <;> simp

/-- **Transposition commutes with the weakened sums**: `(∑_Z s_Z S(Z))ᵀ = ∑_Z s_Z S(Z)ᵀ`. -/
theorem transpose_weakenedSum {κ m n R 𝕜 : Type*} [Fintype κ] [AddCommMonoid R] [CommMonoid 𝕜]
    [SMul 𝕜 R] (S : Finset κ → Matrix m n R) (t : κ → 𝕜) :
    (weakenedSum S t)ᵀ = weakenedSum (fun Z ↦ (S Z)ᵀ) t := by
  simp only [weakenedSum, Matrix.transpose_sum, Matrix.transpose_smul]

end Parametrix

namespace Matrix

open Parametrix

variable {ι κ X R : Type*} [Fintype X] [DecidableEq X] [DecidableEq κ] [NormedCommRing R]

/-- **The transpose of a right polymer kernel is the left polymer kernel of the transposes**:
`S(Z; P, T)ᵀ = S_L(Z; Pᵀ, Tᵀ)` (with `D = 1`). -/
theorem transpose_polymerKernel_one (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (P T : ι → Matrix X X R) (Z : Finset κ) :
    (polymerKernel supp 1 P T Z)ᵀ =
      polymerKernelLeft supp (fun i ↦ (P i)ᵀ) (fun i ↦ (T i)ᵀ) Z := by
  rw [polymerKernel, polymerKernelLeft, transpose_polymerPart]
  simp only [Matrix.one_mul, transpose_walkProd]

/-- **The transpose of a left polymer kernel is the right polymer kernel of the transposes**:
`S_L(Z; P, T)ᵀ = S(Z; Pᵀ, Tᵀ)` (with `D = 1`). -/
theorem transpose_polymerKernelLeft (supp : (k : ℕ) × (Fin (k + 1) → ι) → Finset κ)
    (P T : ι → Matrix X X R) (Z : Finset κ) :
    (polymerKernelLeft supp P T Z)ᵀ =
      polymerKernel supp 1 (fun i ↦ (P i)ᵀ) (fun i ↦ (T i)ᵀ) Z := by
  rw [polymerKernel, polymerKernelLeft, transpose_polymerPart]
  simp only [Matrix.one_mul, transpose_walkProdLeft]

section Local

variable {m m' : Type*} [DecidableEq m]

/-- **The transpose of a row restriction is the column restriction of the transpose.** -/
theorem transpose_rowRestrict (S : Finset m) (M : Matrix m m ℂ) :
    (rowRestrict S M)ᵀ = colRestrict S Mᵀ := by
  ext i j
  simp [rowRestrict_apply, colRestrict_apply]

/-- **The transpose of a row-local operator is the column-local operator of the transposes**:
`(R + 1_S (A - R))ᵀ = Rᵀ + (Aᵀ - Rᵀ) 1_S`. -/
theorem transpose_localOfRef (S : Finset m) (A R : Matrix m m ℂ) :
    (localOfRef S A R)ᵀ = localOfRefCol S Aᵀ Rᵀ := by
  rw [localOfRef, localOfRefCol, transpose_add, transpose_rowRestrict, transpose_sub]

/-- **The transpose of a column-local operator is the row-local operator of the transposes.** -/
theorem transpose_localOfRefCol (S : Finset m) (A R : Matrix m m ℂ) :
    (localOfRefCol S A R)ᵀ = localOfRef S Aᵀ Rᵀ := by
  rw [← transpose_transpose (localOfRef S Aᵀ Rᵀ), transpose_localOfRef, transpose_transpose,
    transpose_transpose]

variable [Fintype m'] [DecidableEq m']

/-- **The local inverse on a chart commutes with transposition**:
`(res A'⁻¹ ext)ᵀ = res (A'ᵀ)⁻¹ ext`. -/
theorem transpose_chartInverse (π : m' ≃. m) (A' : Matrix m' m' ℂ) :
    (chartInverse π A')ᵀ = chartInverse π A'ᵀ := by
  have h₁ : (π.toMatrix : Matrix m' m ℂ)ᵀ = π.symm.toMatrix := (PEquiv.toMatrix_symm π).symm
  have h₂ : (π.symm.toMatrix : Matrix m m' ℂ)ᵀ = π.toMatrix := by
    rw [PEquiv.toMatrix_symm, transpose_transpose]
  rw [chartInverse, chartInverse, transpose_mul, transpose_mul, h₁, h₂,
    ← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, transpose_nonsing_inv,
    Matrix.mul_assoc]

end Local

end Matrix
