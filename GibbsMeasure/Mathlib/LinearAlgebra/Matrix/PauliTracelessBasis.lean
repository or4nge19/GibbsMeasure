/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The Pauli basis of the traceless Hermitian `2 × 2` matrices

A traceless Hermitian `2 × 2` matrix is a unique real combination `x σ₁ + y σ₂ + z σ₃` of the
Pauli matrices: `x = re X₁₀`, `y = im X₁₀`, `z = re X₀₀`. So the Pauli matrices are a basis of the
real space `tracelessSelfAdjoint (Fin 2)` (the Lie algebra `𝔰𝔲(2)` in the convention `U = exp (iX)`)
(`Matrix.pauliTracelessBasis`, `Matrix.coe_pauliTracelessBasis`), orthonormal for the pairing
`½ tr (X Y)` (`Matrix.trace_pauli_mul_pauli`). This is the colour basis `t₁, t₂, t₃` of YM3_main
(ethanwsussman/Yang--Mills-LLM-experiment, `YM3/YM3_main.tex` at `5d883a6`), L42730–42735 (rs113
§7.2: `½ Tr(t_a t_b) = δ_ab`).

Searched (pin `d13f23b7`): no Pauli matrices in Mathlib; the carrier's `Matrix.pauli` has no basis;
LieDynamics' `Matrix.pauliBasis` is the complex basis `{1, σ₁, σ₂, σ₃}` of `M₂(ℂ)`, a different
object.
-/

@[expose] public section

noncomputable section

namespace Matrix

theorem pauli_mem_tracelessSelfAdjoint (a : Fin 3) : pauli a ∈ tracelessSelfAdjoint (Fin 2) :=
  ⟨isHermitian_pauli a, trace_pauli a⟩

/-- **The Pauli coordinates** of a traceless Hermitian `2 × 2` matrix `X = x σ₁ + y σ₂ + z σ₃`:
`(x, y, z) = (re X₁₀, im X₁₀, re X₀₀)`. -/
def pauliCoordEquiv : tracelessSelfAdjoint (Fin 2) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re, ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im,
    ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re]
  map_add' X Y := by
    ext a
    fin_cases a <;> simp
  map_smul' r X := by
    ext a
    fin_cases a <;> simp
  invFun c := ⟨∑ a, c a • pauli a,
    Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (pauli_mem_tracelessSelfAdjoint a)⟩
  left_inv X := by
    obtain ⟨hH, htr⟩ := X.2
    have hst : star (X : Matrix (Fin 2) (Fin 2) ℂ) = X := hH
    have h01 : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = star ((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
      have h := congrFun (congrFun hst 0) 1
      rw [star_apply] at h
      exact h.symm
    have h00 : ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = 0 := by
      have h := congrFun (congrFun hst 0) 0
      rw [star_apply] at h
      exact Complex.conj_eq_iff_im.1 h
    have h11 : (X : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      rw [trace_fin_two] at htr
      linear_combination htr
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, pauli, h01, h11, Complex.ext_iff, h00]
  right_inv c := by
    ext a
    fin_cases a <;> simp [Fin.sum_univ_three, pauli]

/-- **The Pauli basis** `σ₁, σ₂, σ₃` of the traceless Hermitian `2 × 2` matrices over `ℝ`. -/
def pauliTracelessBasis : Module.Basis (Fin 3) ℝ (tracelessSelfAdjoint (Fin 2)) :=
  Module.Basis.ofEquivFun pauliCoordEquiv

@[simp]
theorem coe_pauliTracelessBasis (a : Fin 3) :
    (pauliTracelessBasis a : Matrix (Fin 2) (Fin 2) ℂ) = pauli a := by
  rw [pauliTracelessBasis, Module.Basis.coe_ofEquivFun]
  change ∑ b, (Pi.single a (1 : ℝ) : Fin 3 → ℝ) b • pauli b = pauli a
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
    (fun h ↦ (h (Finset.mem_univ a)).elim)]
  simp

/-- **Orthonormality for `½ tr`**: `tr (σ_a σ_b) = 2 δ_ab`. -/
theorem trace_pauli_mul_pauli (a b : Fin 3) :
    trace (pauli a * pauli b) = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli, trace_fin_two, Complex.I_mul_I] <;> ring_nf

end Matrix
