/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperatorEigen

/-!
# The block field map on the block vector of an eigenvector

For a fine operator `R`, a block average `Q` and its reverse `Q♯`, the field map is
`b (R + b Q♯ Q)⁻¹ Q♯` (`ChamberDirac.terminalFieldMaps`). QED3_supplement.tex 4c4750b,
Proposition 6.3, proof, Step 2 (l.5007): `H_k(Ω_k) Ψ_u = Z_k^{1/2} f`, the field-map twin of
`D_k(Ω_k) Ψ_u = d_k Ψ_u` (`ChamberDirac.terminalCoarseMaps_mulVec_eq_smul`). This file owns:

* `ChamberDirac.terminalFieldMaps_mulVec_eq_smul`: the field map sends a block vector whose lift
  is an eigenvector `f` of the fine operator with the eigenvalue `μ` to `b / (μ + b)` times `f`;
* `ChamberDirac.terminalFieldMaps_mulVec_eq_smul_witness`: its hypotheses hold at a non-scalar
  fine operator on two sites with one block.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace ChamberDirac

section Eigen

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- **The field map on the block vector of an eigenvector** (QED3_supplement.tex 4c4750b l.5007,
`H_k(Ω_k) Ψ_u = Z_k^{1/2} f`): if the fine operator `R` has the eigenvector `f` with the real
eigenvalue `μ`, `f` is the lift `Q♯ v` of a block vector `v` and `Q f = v`, then the field map
`b (R + b Q♯ Q)⁻¹ Q♯` sends `v` to `b / (μ + b)` times `f`, where `R + b Q♯ Q` is invertible and
`μ + b ≠ 0`. -/
theorem terminalFieldMaps_mulVec_eq_smul {R : Matrix ι ι ℂ} {Q : Matrix κ ι ℂ}
    {Q' : Matrix ι κ ℂ} {b μ : ℝ} (hF : IsUnit (terminalFineMaps R Q Q' b).det)
    (hμ : μ + b ≠ 0) {f : ι → ℂ} {v : κ → ℂ} (hR : R *ᵥ f = (μ : ℂ) • f) (hQ' : Q' *ᵥ v = f)
    (hQ : Q *ᵥ f = v) :
    terminalFieldMaps R Q Q' b *ᵥ v = ((b / (μ + b) : ℝ) : ℂ) • f := by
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
  rw [terminalFieldMaps, terminalPropagatorMaps, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQ',
    hinv, smul_smul]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_add, div_eq_mul_inv]

end Eigen

/-- **The hypotheses of `terminalFieldMaps_mulVec_eq_smul` hold at a non-scalar operator**: on two
sites forming one block, the fine operator `!![2, -1; -1, 2]` has the constant vector as an
eigenvector with the eigenvalue `1`, the lift of the block value `1` is the constant vector and
its average is `1`; at the penalty `1` the field map sends `1` to `1/2` times the constant
vector. -/
theorem terminalFieldMaps_mulVec_eq_smul_witness :
    terminalFieldMaps (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℂ)
        (Matrix.of fun (_ : Unit) (_ : Fin 2) ↦ (1 / 2 : ℂ))
        (Matrix.of fun (_ : Fin 2) (_ : Unit) ↦ (1 : ℂ)) 1 *ᵥ (fun _ ↦ (1 : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) • fun _ ↦ (1 : ℂ) := by
  have hF : IsUnit (terminalFineMaps (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.of fun (_ : Unit) (_ : Fin 2) ↦ (1 / 2 : ℂ))
      (Matrix.of fun (_ : Fin 2) (_ : Unit) ↦ (1 : ℂ)) 1).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    norm_num [terminalFineMaps, Matrix.mul_apply]
  have hR : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (fun _ ↦ (1 : ℂ)) =
      ((1 : ℝ) : ℂ) • fun _ ↦ (1 : ℂ) := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hQ' : (Matrix.of fun (_ : Fin 2) (_ : Unit) ↦ (1 : ℂ)) *ᵥ (fun _ ↦ (1 : ℂ)) =
      fun _ ↦ (1 : ℂ) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hQ : (Matrix.of fun (_ : Unit) (_ : Fin 2) ↦ (1 / 2 : ℂ)) *ᵥ (fun _ ↦ (1 : ℂ)) =
      fun _ ↦ (1 : ℂ) := by
    ext u
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := terminalFieldMaps_mulVec_eq_smul hF (by norm_num : (1 : ℝ) + 1 ≠ 0) hR hQ' hQ
  rw [show ((1 : ℝ) / (1 + 1) : ℝ) = 1 / 2 by norm_num] at h
  exact h

end ChamberDirac

/-! ### Axiom guards -/

/-- info:
'ChamberDirac.terminalFieldMaps_mulVec_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.terminalFieldMaps_mulVec_eq_smul

/-- info:
'ChamberDirac.terminalFieldMaps_mulVec_eq_smul_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.terminalFieldMaps_mulVec_eq_smul_witness
