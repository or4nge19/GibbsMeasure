/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalLocal
public import GibbsMeasure.Mathlib.Analysis.Matrix.RowSum

/-!
# Component row bounds for the complex blocked field

A block majorant bound for the fine inverse controls the actual field `H = b S Q♯` and coarse
matrix `D = b - b Q H`. The averaging phases may be complex. The bounds retain the penalty
coefficient, so its mesh factor cancels the inverse's scale in renormalization applications.
-/

@[expose] public section

noncomputable section

open Matrix Finset AffineSignedPerm
open scoped NNReal

namespace ChamberDirac

variable {V B s : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Fintype s] [DecidableEq s] (β : V → B) (ψ : V → ℂˣ)
  (R : Matrix (V × s) (V × s) ℂ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
  {ω : B → B → ℝ≥0} (hω1 : ∀ y y', 1 ≤ ω y y') (hωd : ∀ y, ω y y ≤ 1)
  {S : ℝ≥0}
  (hS : blockMajorantNorm ω (fun a : V × s ↦ β a.1) (fun a ↦ β a.1)
    (terminalPropagatorMaps R (blockAverageUnits β ψ) (blockLiftUnits β ψ) b) ≤ S)

include hb hc hω1 hωd hS

/-- The field row bound follows from the fine inverse and the reverse averaging phases. -/
theorem sum_norm_terminalFieldMaps_blockAverageUnits_le
    (hψ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c) (a : V × s) :
    ∑ j, ‖terminalFieldMaps R (blockAverageUnits β ψ) (blockLiftUnits β ψ) b a j‖ ≤
      b * S * c := by
  have hL (i : V × s) : ∑ j, ‖blockLiftUnits (s := s) β ψ i j‖ ≤ c :=
    (sum_norm_le_blockMajorantNorm (p := fun a : V × s ↦ β a.1) (q := Prod.fst)
      hω1 _ i).trans (blockMajorantNorm_blockLiftUnits_le β hωd ψ hc hψ)
  have hSr : ∑ i, ‖terminalPropagatorMaps R (blockAverageUnits β ψ)
      (blockLiftUnits β ψ) b a i‖ ≤ S :=
    (sum_norm_le_blockMajorantNorm hω1 _ a).trans (NNReal.coe_le_coe.mpr hS)
  simp only [terminalFieldMaps, Matrix.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hb, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (sum_norm_mul_apply_le_of_row_sum_le _ _ hL a) hb).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hSr hc]

/-- The coarse row bound costs one coarse row, independently of the number of fine sites. -/
theorem sum_norm_terminalCoarseMaps_blockAverageUnits_le
    (hψ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c) (hψ' : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c)
    (a : B × s) :
    ∑ j, ‖terminalCoarseMaps R (blockAverageUnits β ψ) (blockLiftUnits β ψ) b a j‖ ≤
      b + b ^ 2 * S * c ^ 2 := by
  have hQ : ∑ i, ‖blockAverageUnits (s := s) β ψ a i‖ ≤ c :=
    (sum_norm_le_blockMajorantNorm (p := Prod.fst) (q := fun a : V × s ↦ β a.1)
      hω1 _ a).trans (blockMajorantNorm_blockAverageUnits_le β hωd ψ hc hψ)
  have hH := sum_norm_terminalFieldMaps_blockAverageUnits_le β ψ R hb hc hω1 hωd hS hψ'
  have hQH := (sum_norm_mul_apply_le_of_row_sum_le (blockAverageUnits β ψ) _ hH a).trans
    (mul_le_mul_of_nonneg_right hQ (by positivity))
  calc
    _ ≤ ∑ j, (b * ‖(1 : Matrix (B × s) (B × s) ℂ) a j‖ +
        b * ‖(blockAverageUnits (s := s) β ψ *
          terminalFieldMaps R (blockAverageUnits β ψ) (blockLiftUnits β ψ) b) a j‖) := by
      refine sum_le_sum fun j _ ↦ ?_
      simpa only [terminalCoarseMaps, Matrix.sub_apply, Matrix.smul_apply, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hb] using norm_sub_le
          ((b : ℂ) • (1 : Matrix (B × s) (B × s) ℂ) a j)
          ((b : ℂ) • (blockAverageUnits (s := s) β ψ *
            terminalFieldMaps R (blockAverageUnits β ψ) (blockLiftUnits β ψ) b) a j)
    _ = b + b * ∑ j, ‖(blockAverageUnits (s := s) β ψ *
        terminalFieldMaps R (blockAverageUnits β ψ) (blockLiftUnits β ψ) b) a j‖ := by
      simp [sum_add_distrib, ← mul_sum, Matrix.one_apply, apply_ite norm]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hQH hb]

end ChamberDirac
