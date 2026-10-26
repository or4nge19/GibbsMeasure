/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant

/-!
# Exponentially decaying block matrices on a torus

Exponential block decay controls the weighted block-majorant norm at any strictly smaller
rate. The constant is independent of the torus side and of the numbers of indices in each
block. Both row and column summability follow from the native torus distance.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped NNReal

namespace LatticeGauge

/-- Exponential decay on torus blocks gives a volume-independent weighted norm at every
smaller rate. The fine row and column spaces may differ. -/
theorem blockMajorantNorm_expWeight_torusDist_le
    {ι m n R : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R] {J : ℕ} [NeZero J]
    {p : m → (ι → ZMod J)} {q : n → (ι → ZMod J)} {A : Matrix m n R}
    {a b C : ℝ} (hab : b < a) (hC : 0 ≤ C)
    (hA : ∀ y y', blockMajorant p q A y y' ≤ C * Real.exp (-(a * torusDist y y'))) :
    (blockMajorantNorm (expWeight b torusDist) p q A : ℝ) ≤
      C * (2 / (1 - Real.exp (-(a - b)))) ^ Fintype.card ι := by
  have he : 0 < 1 - Real.exp (-(a - b)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  have hK : 0 ≤ (2 / (1 - Real.exp (-(a - b)))) ^ Fintype.card ι := by positivity
  have hrow (y : ι → ZMod J) : ∑ y', Real.exp (-((a - b) * torusDist y y')) ≤
      Real.toNNReal ((2 / (1 - Real.exp (-(a - b)))) ^ Fintype.card ι) := by
    rw [Real.coe_toNNReal _ hK]
    exact sum_exp_neg_mul_torusDist_le y (sub_pos.mpr hab)
  have hcol (y' : ι → ZMod J) : ∑ y, Real.exp (-((a - b) * torusDist y y')) ≤
      Real.toNNReal ((2 / (1 - Real.exp (-(a - b)))) ^ Fintype.card ι) := by
    simpa only [torusDist_comm y'] using hrow y'
  have h := blockMajorantNorm_expWeight_le_of_le (c := Real.toNNReal C)
    (fun y y' ↦ by simpa only [Real.coe_toNNReal _ hC] using hA y y') hrow hcol
  simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hC,
    Real.coe_toNNReal _ hK] using h

end LatticeGauge
