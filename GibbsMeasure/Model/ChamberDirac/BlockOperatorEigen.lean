/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperator
public import Mathlib.Tactic.LinearCombination

/-!
# A coarse block operator on the block vector of an eigenvector, and at a singular fine operator

For a fine operator `R`, a block average `Q` and its reverse `Q♯`, the coarse operator is
`b - b² Q (R + b Q♯ Q)⁻¹ Q♯` (`ChamberDirac.terminalCoarseMaps`). This file owns:

* `ChamberDirac.terminalCoarseMaps_mulVec_eq_smul`: the coarse operator acts as
  `b μ / (μ + b)` on a block vector whose lift is an eigenvector of the fine operator with the
  eigenvalue `μ`;
* `ChamberDirac.terminalCoarseMaps_of_det_eq_zero`: where `R + b Q♯ Q` is singular its matrix
  inverse is `0`, and the coarse operator is `b • 1`.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace ChamberDirac

section Eigen

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The coarse operator on the block vector of an eigenvector**: if the fine operator `R` has
the eigenvector `f` with the real eigenvalue `μ`, `f` is the lift `Q♯ v` of a block vector `v`
and `Q f = v`, then the coarse operator `b - b² Q (R + b Q♯ Q)⁻¹ Q♯` acts on `v` as
`b μ / (μ + b)`, where `R + b Q♯ Q` is invertible and `μ + b ≠ 0`. -/
theorem terminalCoarseMaps_mulVec_eq_smul {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ}
    {Q' : Matrix ι κ ℂ} {b μ : ℝ} (hF : IsUnit (terminalFineMaps R Q Q' b).det)
    (hμ : μ + b ≠ 0) {f : ι → ℂ} {v : κ → ℂ} (hR : R *ᵥ f = (μ : ℂ) • f) (hQ' : Q' *ᵥ v = f)
    (hQ : Q *ᵥ f = v) :
    terminalCoarseMaps R Q Q' b *ᵥ v = ((b * μ / (μ + b) : ℝ) : ℂ) • v := by
  have hc : (μ : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hFf : terminalFineMaps R Q Q' b *ᵥ f = ((μ : ℂ) + (b : ℂ)) • f := by
    rw [terminalFineMaps, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQ, hQ',
      hR, ← add_smul]
  have h1 : (terminalFineMaps R Q Q' b)⁻¹ *ᵥ (terminalFineMaps R Q Q' b *ᵥ f) = f := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hF, Matrix.one_mulVec]
  rw [hFf, Matrix.mulVec_smul] at h1
  have hinv : (terminalFineMaps R Q Q' b)⁻¹ *ᵥ f = ((μ : ℂ) + (b : ℂ))⁻¹ • f := by
    calc (terminalFineMaps R Q Q' b)⁻¹ *ᵥ f
        = ((μ : ℂ) + (b : ℂ))⁻¹ • (((μ : ℂ) + (b : ℂ)) •
            ((terminalFineMaps R Q Q' b)⁻¹ *ᵥ f)) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = ((μ : ℂ) + (b : ℂ))⁻¹ • f := by rw [h1]
  rw [terminalCoarseMaps_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ', hinv,
    Matrix.mulVec_smul, hQ, smul_smul, ← sub_smul]
  congr 1
  push_cast
  rw [eq_div_iff hc]
  linear_combination (-(b : ℂ) ^ 2) * inv_mul_cancel₀ hc

/-- **The coarse operator at a singular fine operator**: where `det (R + b Q♯ Q) = 0` the matrix
inverse is `0`, so the coarse operator `b - b² Q (R + b Q♯ Q)⁻¹ Q♯` is `b • 1`. -/
theorem terminalCoarseMaps_of_det_eq_zero {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ}
    {Q' : Matrix ι κ ℂ} {b : ℝ} (h : (terminalFineMaps R Q Q' b).det = 0) :
    terminalCoarseMaps R Q Q' b = (b : ℂ) • 1 := by
  have hinv : (terminalFineMaps R Q Q' b)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by rw [h]; exact not_isUnit_zero)
  rw [terminalCoarseMaps_eq, hinv, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero]

end Eigen

end ChamberDirac
