/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberCoarseOperatorEnergy

/-!
# A nonconstant two-site witness for the weighted Schur energy

The fine operator is diagonal with distinct entries, the average has two equal weights,
and its reverse has scale two. The fine and coarse fields are computed exactly. Replacing
the inverse fiber coefficient by one fails at this instance.
-/

@[expose] public section

noncomputable section

open Matrix

-- A two-site nonconstant fine operator with the genuine averaging/lift factor two.
example :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    let Q : Matrix (Fin 1) (Fin 2) ℂ := !![1 / 2, 1 / 2]
    let u := ChamberDirac.terminalFieldMaps R Q ((2 : ℂ) • Qᴴ) 1 *ᵥ ![1]
    let Φ := ChamberDirac.terminalCoarseMaps R Q ((2 : ℂ) • Qᴴ) 1 *ᵥ ![1]
    (star ![(1 : ℂ)] ⬝ᵥ Φ).re = ∑ i, ‖Φ i‖ ^ 2 +
      (1 / 2 : ℝ) * (star u ⬝ᵥ (R *ᵥ u)).re := by
  dsimp only
  have hF : IsUnit (ChamberDirac.terminalFineMaps
      (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ)
      (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)
      ((2 : ℂ) • (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ) 1).det := by
    norm_num [ChamberDirac.terminalFineMaps, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
  simpa using ChamberDirac.re_star_dotProduct_terminalCoarseMaps_eq
    (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ)
    (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ) 1 2 hF ![1]

example :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    let Q : Matrix (Fin 1) (Fin 2) ℂ := !![1 / 2, 1 / 2]
    ChamberDirac.terminalFieldMaps R Q ((2 : ℂ) • Qᴴ) 1 *ᵥ ![1] = ![4 / 7, 2 / 7] ∧
      ChamberDirac.terminalCoarseMaps R Q ((2 : ℂ) • Qᴴ) 1 *ᵥ ![1] = ![4 / 7] := by
  dsimp only
  have hi : (ChamberDirac.terminalFineMaps
      (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ)
      (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)
      ((2 : ℂ) • (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ) 1)⁻¹ =
        !![5 / 7, -1 / 7; -1 / 7, 3 / 7] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ChamberDirac.terminalFineMaps, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_one]
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    change star (2 : ℂ) = 2
    exact star_ofNat 2
  have hf : ChamberDirac.terminalFieldMaps
      (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ)
      (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)
      ((2 : ℂ) • (!![1 / 2, 1 / 2] : Matrix (Fin 1) (Fin 2) ℂ)ᴴ) 1 *ᵥ ![1] =
        ![4 / 7, 2 / 7] := by
    rw [ChamberDirac.terminalFieldMaps, ChamberDirac.terminalPropagatorMaps, hi]
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
        dotProduct, Fin.sum_univ_two, Fin.sum_univ_one] <;> norm_num [h2]
  refine ⟨hf, ?_⟩
  rw [ChamberDirac.terminalCoarseMaps_mulVec_eq_smul_sub, hf]
  ext i
  fin_cases i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, Pi.sub_apply]
  norm_num

example : (4 / 7 : ℝ) = (4 / 7) ^ 2 + (1 / 2) * ((4 / 7) ^ 2 + 2 * (2 / 7) ^ 2) ∧
    (4 / 7 : ℝ) ≠ (4 / 7) ^ 2 + ((4 / 7) ^ 2 + 2 * (2 / 7) ^ 2) := by
  norm_num
