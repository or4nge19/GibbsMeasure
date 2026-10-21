/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Simultaneous diagonalization of a positive definite and a symmetric form

A real positive definite matrix `B` and a real symmetric matrix `C` are simultaneously congruent
to the identity and to a diagonal matrix: there is an invertible `P` with `Pᵀ B P = 1` and
`Pᵀ C P = diagonal d` (`Matrix.PosDef.exists_transpose_mul_mul_eq_one_and_diagonal`). This is
the change of variables that splits a Gaussian integral with the complex symmetric quadratic form
`B + i C` into one-dimensional integrals.

The proof composes two spectral decompositions (`Matrix.IsHermitian.spectral_theorem`): first
`B = U D Uᵀ` gives `R = U D^{-1/2}` with `Rᵀ B R = 1`; then the symmetric `Rᵀ C R = V E Vᵀ` gives
`P = R V`.

Mathlib's `Mathlib.Analysis.InnerProductSpace.JointEigenspace` diagonalizes commuting symmetric
operators by a common orthonormal basis (similarity); congruence diagonalization of a pair of
quadratic forms, one of them definite, is not in Mathlib at the pin (searched `simultaneous`,
`congruent`, `transpose_mul_mul_eq_one`).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The real spectral theorem in transpose form.** A real symmetric matrix `K` is
`U * diagonal (eigenvalues) * Uᵀ` with `Uᵀ U = 1`, for `U` the eigenvector matrix. -/
theorem IsHermitian.eq_mul_diagonal_mul_transpose {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * hK.eigenvectorUnitary = 1 ∧
      K = hK.eigenvectorUnitary * diagonal hK.eigenvalues *
        (hK.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have hUtr : star (hK.eigenvectorUnitary : Matrix ι ι ℝ) = (hK.eigenvectorUnitary)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_⟩
  · rw [← hUtr]
    exact Matrix.mem_unitaryGroup_iff'.mp hK.eigenvectorUnitary.2
  · have hspec := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, hUtr] at hspec
    simpa [Function.comp_def] using hspec

/-- **Simultaneous diagonalization by congruence.** For `B` real positive definite and `C` real
symmetric there are `P` and `d` with `Pᵀ B P = 1` and `Pᵀ C P = diagonal d`; such a `P` is
invertible (`Matrix.isUnit_det_of_transpose_mul_mul_eq_one`). -/
theorem PosDef.exists_transpose_mul_mul_eq_one_and_diagonal {B C : Matrix ι ι ℝ}
    (hB : B.PosDef) (hC : C.IsSymm) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ), Pᵀ * B * P = 1 ∧ Pᵀ * C * P = diagonal d := by
  obtain ⟨hUU, hBeq⟩ := hB.isHermitian.eq_mul_diagonal_mul_transpose
  obtain ⟨U, hU⟩ : ∃ U, U = (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) := ⟨_, rfl⟩
  obtain ⟨ev, hev⟩ : ∃ ev, ev = hB.isHermitian.eigenvalues := ⟨_, rfl⟩
  rw [← hU] at hUU hBeq
  rw [← hev] at hBeq
  have hevpos : ∀ i, 0 < ev i := fun i ↦ hev ▸ hB.eigenvalues_pos i
  obtain ⟨s, hsdef⟩ : ∃ s : ι → ℝ, s = fun i ↦ Real.sqrt (ev i)⁻¹ := ⟨_, rfl⟩
  have hs : ∀ i, s i * ev i * s i = 1 := fun i ↦ by
    have : s i * s i = (ev i)⁻¹ := by
      rw [hsdef]; exact Real.mul_self_sqrt (inv_nonneg.mpr (hevpos i).le)
    rw [mul_comm (s i) (ev i), mul_assoc, this, mul_inv_cancel₀ (hevpos i).ne']
  obtain ⟨R, hR⟩ : ∃ R, R = U * diagonal s := ⟨_, rfl⟩
  have hRBR : Rᵀ * B * R = 1 := by
    rw [hR, hBeq, transpose_mul, diagonal_transpose]
    calc diagonal s * Uᵀ * (U * diagonal ev * Uᵀ) * (U * diagonal s)
        = diagonal s * (Uᵀ * U) * diagonal ev * (Uᵀ * U) * diagonal s := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal,
            show (fun i ↦ s i * ev i * s i) = fun _ ↦ 1 from funext hs, diagonal_one]
  have hK : (Rᵀ * C * R).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, hC.eq, Matrix.mul_assoc]
  obtain ⟨hVV, hKeq⟩ := hK.eq_mul_diagonal_mul_transpose
  obtain ⟨V, hV⟩ : ∃ V, V = (hK.eigenvectorUnitary : Matrix ι ι ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = hK.eigenvalues := ⟨_, rfl⟩
  rw [← hV] at hVV hKeq
  rw [← hE] at hKeq
  refine ⟨R * V, E, ?_, ?_⟩
  · calc (R * V)ᵀ * B * (R * V) = Vᵀ * (Rᵀ * B * R) * V := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRBR, Matrix.mul_one, hVV]
  · calc (R * V)ᵀ * C * (R * V) = Vᵀ * (Rᵀ * C * R) * V := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Vᵀ * V) * diagonal E * (Vᵀ * V) := by
          rw [hKeq]; simp only [Matrix.mul_assoc]
      _ = diagonal E := by rw [hVV, Matrix.one_mul, Matrix.mul_one]

/-- A congruence `Pᵀ B P = 1` forces `P` to be invertible. -/
theorem isUnit_det_of_transpose_mul_mul_eq_one {R : Type*} [CommRing R] {B P : Matrix ι ι R}
    (h : Pᵀ * B * P = 1) : IsUnit P.det := by
  have := congrArg det h
  rw [det_mul, det_mul, det_transpose, det_one] at this
  exact IsUnit.of_mul_eq_one (B.det * P.det) (by rw [← this]; ring)

end Matrix
