/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ratios of Gaussian densities

The density ratio retains its exact normalization for arbitrary means and variances.
Variance one-half against variance one gives the factor used in the slice variance trace.
-/

@[expose] public section

open scoped NNReal

namespace ProbabilityTheory

/-- The ratio of two real Gaussian densities, including Mathlib's zero-variance convention. -/
theorem gaussianPDFReal_div_gaussianPDFReal (μ ν : ℝ) (v w : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x / gaussianPDFReal ν w x =
      Real.sqrt ((w : ℝ) / v) * Real.exp
        ((x - ν) ^ 2 / (2 * w) - (x - μ) ^ 2 / (2 * v)) := by
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hw' : 0 < (w : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
  have hs : Real.sqrt (2 * Real.pi * w) / Real.sqrt (2 * Real.pi * v) =
      Real.sqrt ((w : ℝ) / v) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  rw [gaussianPDFReal, gaussianPDFReal, ← div_mul_div_comm, inv_div_inv, hs, ← Real.exp_sub]
  congr 2
  ring

/-- The exact variance-change factor in the slice variance trace. -/
theorem gaussianPDFReal_half_div_one (x : ℝ) :
    gaussianPDFReal 0 (1 / 2) x / gaussianPDFReal 0 1 x =
      Real.sqrt 2 * Real.exp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal_div_gaussianPDFReal]
  norm_num
  ring

/-- The Gaussian variance ratio is bounded by its exact normalization factor. -/
theorem gaussianPDFReal_half_div_one_le_sqrt_two (x : ℝ) :
    gaussianPDFReal 0 (1 / 2) x / gaussianPDFReal 0 1 x ≤ Real.sqrt 2 := by
  rw [gaussianPDFReal_half_div_one]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))

/-- The selected-link Gaussian correction has the exact power of two for every finite set. -/
theorem prod_sqrt_two_mul_exp_neg_sq_div_two_le
    {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    ∏ i ∈ S, Real.sqrt 2 * Real.exp (-x i ^ 2 / 2) ≤
      (2 : ℝ) ^ ((S.card : ℝ) / 2) := by
  have hpow : Real.sqrt 2 ^ S.card = (2 : ℝ) ^ ((S.card : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [← hpow, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_pos _).le)
    (fun i _ ↦ by
      rw [← gaussianPDFReal_half_div_one]
      exact gaussianPDFReal_half_div_one_le_sqrt_two (x i))


end ProbabilityTheory
