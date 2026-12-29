/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbationLeft
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Transpose

/-!
# Transposes of the perturbed polymer propagators

FBM1 §4.3: the symmetrized polymer propagator `S'^{sy}(Z) = (S'(Z) + S'_L(Z)) / 2` of a
perturbation `F'` with auxiliary operators `R` is exchanged with that of the transposes,
`S'^{sy}(Z; R, F')ᵀ = S'^{sy}(Z; Rᵀ, F'ᵀ)`: transposition exchanges the right local operators
(row-local, `localOfRef`) with the left ones (column-local, `localOfRefCol`), the right pieces
`h S h` and defects `⁅h, F'⁆ S h` with the left pieces `h S_L h` and defects `h S_L ⁅F', h⁆`
(the cutoffs are diagonal and the charts are partial bijections), and the right walk products with
the left ones. This is the kernel part of NLM1's "transpose identities for the fermion kernels"
(QED3.tex:12461–12470 at 31a47c5).

* `transpose_cutoffMatrix`, `transpose_lie_cutoffMatrix`, `transpose_lie_cutoffMatrix_right`.
* `transpose_perturbedLocalOperator`, `transpose_perturbedLocalOperatorLeft`.
* `transpose_perturbedParametrixPiece`, `transpose_perturbedParametrixDefect` and the left ones.
* `transpose_perturbedPolymerKernel`, `transpose_perturbedPolymerKernelLeft`,
  `transpose_perturbedPolymerKernelSym`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N]

omit [Fintype s] [NeZero N] in
/-- **The cutoffs are symmetric** (diagonal). -/
theorem transpose_cutoffMatrix (sc : ℕ) (k : Fin (n + 1) → ZMod K) :
    (cutoffMatrix (s := s) (N := N) sc k)ᵀ = cutoffMatrix sc k :=
  diagonal_transpose _

/-- **The transpose of a cutoff commutator**: `⁅h, F'⁆ᵀ = ⁅F'ᵀ, h⁆`. -/
theorem transpose_lie_cutoffMatrix (sc : ℕ) (k : Fin (n + 1) → ZMod K)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    ⁅cutoffMatrix (s := s) (N := N) sc k, F'⁆ᵀ = ⁅F'ᵀ, cutoffMatrix sc k⁆ := by
  rw [Ring.lie_def, Ring.lie_def, transpose_sub, transpose_mul, transpose_mul,
    transpose_cutoffMatrix]

/-- **The transpose of a cutoff commutator on the right**: `⁅F', h⁆ᵀ = ⁅h, F'ᵀ⁆`. -/
theorem transpose_lie_cutoffMatrix_right (sc : ℕ) (k : Fin (n + 1) → ZMod K)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    ⁅F', cutoffMatrix (s := s) (N := N) sc k⁆ᵀ = ⁅cutoffMatrix (s := s) (N := N) sc k, F'ᵀ⁆ := by
  rw [Ring.lie_def, Ring.lie_def, transpose_sub, transpose_mul, transpose_mul,
    transpose_cutoffMatrix]

variable (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
  (R : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)

/-- **The transpose of a corner-chart transport**: `(π F' π⁻¹)ᵀ = π F'ᵀ π⁻¹` for the partial
bijection `π` of the corner chart. -/
theorem transpose_cornerChart_mul_mul (k : Fin (n + 1) → ZMod K) :
    ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix * F' *
        (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix)ᵀ =
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix * F'ᵀ *
        (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix := by
  have h₁ : ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix : Matrix _ _ ℂ)ᵀ =
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix :=
    (PEquiv.toMatrix_symm _).symm
  have h₂ : ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix : Matrix _ _ ℂ)ᵀ =
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix := by
    rw [PEquiv.toMatrix_symm, transpose_transpose]
  rw [transpose_mul, transpose_mul, h₁, h₂, Matrix.mul_assoc]

/-- **The transpose of the right local operator is the left local operator of the transposes.** -/
theorem transpose_perturbedLocalOperator (k : Fin (n + 1) → ZMod K) :
    (perturbedLocalOperator L ℓ₁ J sc R F' k)ᵀ =
      perturbedLocalOperatorLeft L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ k := by
  rw [perturbedLocalOperator, perturbedLocalOperatorLeft, transpose_localOfRef,
    transpose_cornerChart_mul_mul]

/-- **The transpose of the left local operator is the right local operator of the transposes.** -/
theorem transpose_perturbedLocalOperatorLeft (k : Fin (n + 1) → ZMod K) :
    (perturbedLocalOperatorLeft L ℓ₁ J sc R F' k)ᵀ =
      perturbedLocalOperator L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ k := by
  rw [perturbedLocalOperator, perturbedLocalOperatorLeft, transpose_localOfRefCol,
    transpose_cornerChart_mul_mul]

/-- **The transpose of a right piece is the left piece of the transposes**:
`(h S_k h)ᵀ = h S_{L,k} h` at `Rᵀ`, `F'ᵀ`. -/
theorem transpose_perturbedParametrixPiece (k : Fin (n + 1) → ZMod K) :
    (perturbedParametrixPiece L ℓ₁ J sc R F' k)ᵀ =
      perturbedParametrixPieceLeft L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ k := by
  rw [perturbedParametrixPiece, perturbedParametrixPieceLeft, transpose_mul, transpose_mul,
    transpose_cutoffMatrix, transpose_chartInverse, transpose_perturbedLocalOperator,
    Matrix.mul_assoc]

/-- **The transpose of a left piece is the right piece of the transposes.** -/
theorem transpose_perturbedParametrixPieceLeft (k : Fin (n + 1) → ZMod K) :
    (perturbedParametrixPieceLeft L ℓ₁ J sc R F' k)ᵀ =
      perturbedParametrixPiece L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ k := by
  rw [perturbedParametrixPiece, perturbedParametrixPieceLeft, transpose_mul, transpose_mul,
    transpose_cutoffMatrix, transpose_chartInverse, transpose_perturbedLocalOperatorLeft,
    Matrix.mul_assoc]

/-- **The transpose of a right defect is the left defect of the transposes**:
`(⁅h, F'⁆ S_k h)ᵀ = h S_{L,k} ⁅F'ᵀ, h⁆` at `Rᵀ`. -/
theorem transpose_perturbedParametrixDefect (k : Fin (n + 1) → ZMod K) :
    (perturbedParametrixDefect L ℓ₁ J sc R F' k)ᵀ =
      perturbedParametrixDefectLeft L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ k := by
  rw [perturbedParametrixDefect, perturbedParametrixDefectLeft, transpose_mul, transpose_mul,
    transpose_cutoffMatrix, transpose_chartInverse, transpose_perturbedLocalOperator,
    transpose_lie_cutoffMatrix, Matrix.mul_assoc]

/-- **The transpose of a left defect is the right defect of the transposes**:
`(h S_{L,k} ⁅F', h⁆)ᵀ = ⁅h, F'ᵀ⁆ S_k h` at `Rᵀ`. -/
theorem transpose_perturbedParametrixDefectLeft (k : Fin (n + 1) → ZMod K) :
    (perturbedParametrixDefectLeft L ℓ₁ J sc R F' k)ᵀ =
      perturbedParametrixDefect L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ k := by
  rw [perturbedParametrixDefect, perturbedParametrixDefectLeft, transpose_mul, transpose_mul,
    transpose_cutoffMatrix, transpose_chartInverse, transpose_perturbedLocalOperatorLeft,
    transpose_lie_cutoffMatrix_right, Matrix.mul_assoc]

variable [NeZero K] {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')

/-- **The transpose of the right polymer propagator is the left one of the transposes**:
`S'(Z; R, F')ᵀ = S'_L(Z; Rᵀ, F'ᵀ)`. -/
theorem transpose_perturbedPolymerKernel (Z : Finset κ') :
    (perturbedPolymerKernel L ℓ₁ J sc R F' X' Z)ᵀ =
      perturbedPolymerKernelLeft L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ X' Z := by
  rw [perturbedPolymerKernel, perturbedPolymerKernelLeft, transpose_polymerKernel_one]
  simp only [transpose_perturbedParametrixPiece, transpose_perturbedParametrixDefect]

/-- **The transpose of the left polymer propagator is the right one of the transposes.** -/
theorem transpose_perturbedPolymerKernelLeft (Z : Finset κ') :
    (perturbedPolymerKernelLeft L ℓ₁ J sc R F' X' Z)ᵀ =
      perturbedPolymerKernel L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ X' Z := by
  rw [perturbedPolymerKernel, perturbedPolymerKernelLeft, transpose_polymerKernelLeft]
  simp only [transpose_perturbedParametrixPieceLeft, transpose_perturbedParametrixDefectLeft]

/-- **The symmetrized polymer propagator commutes with transposition** (FBM1 §4.3, `S^{sy}`):
`S'^{sy}(Z; R, F')ᵀ = S'^{sy}(Z; Rᵀ, F'ᵀ)`. -/
theorem transpose_perturbedPolymerKernelSym (Z : Finset κ') :
    (perturbedPolymerKernelSym L ℓ₁ J sc R F' X' Z)ᵀ =
      perturbedPolymerKernelSym L ℓ₁ J sc (fun k ↦ (R k)ᵀ) F'ᵀ X' Z := by
  rw [perturbedPolymerKernelSym, perturbedPolymerKernelSym, transpose_smul, transpose_add,
    transpose_perturbedPolymerKernel, transpose_perturbedPolymerKernelLeft]
  exact congrArg _ (add_comm _ _)

end AffineSignedPerm
