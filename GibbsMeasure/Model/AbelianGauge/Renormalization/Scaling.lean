/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedScaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The constants of the block scaling

The block scaling `S_L` of [RN1, §4] sends ordinary generators `ψ ↦ L⁻¹ψ'` and pair generators
`χ ↦ L^{-1-α}χ'`, with generator weights `h_{k,1} = e_k^{-1/4}`, `h_{k,2} = e_k^{-1/4+ε}` and
`e_{k+1} = L^{1/2} e_k`. The weight relations `|λ| h_{k+1} = κ h_k` of
`ExteriorAlgebra.weightedCoeffNorm_map_le_prod_pow` hold with `κ₁ = L^{-9/8}`
(`scalingFactor_ordinary`) and `κ₂ = L^{-1-α-1/8+ε/2}` (`scalingFactor_pair`), and
`κ₁ⁿ κ₂ᵐ = L^{-p(n, m)}`, `p(n, m) = n + (1 + α) m + (n + m)/8 - m ε/2` (`scalingFactor_pow`):
`‖(S_L F)^{[n,m]}‖_{h_{k+1}} ≤ L^{-p(n,m)} ‖F^{[n,m]}‖_{h_k}`. The adjustment constant
`e² (1 + 3 c_X L M e_k^ε)² ≤ 10` of [RN1, eq:rg-adjustment-norm] is `exp_two_mul_one_add_sq_le`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §4.
-/

@[expose] public section

namespace AbelianGauge.Extraction

variable {L e : ℝ}

theorem scalingFactor_ordinary (hL : 0 < L) (he : 0 < e) :
    L ^ (-1 : ℝ) * (L ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ) =
      L ^ (-9 / 8 : ℝ) * e ^ (-1 / 4 : ℝ) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hL.le _) he.le, ← Real.rpow_mul hL.le, ← mul_assoc,
    ← Real.rpow_add hL]
  norm_num

theorem scalingFactor_pair (hL : 0 < L) (he : 0 < e) (α ε : ℝ) :
    L ^ (-1 - α) * (L ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε) =
      L ^ (-1 - α - 1 / 8 + ε / 2) * e ^ (-1 / 4 + ε) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hL.le _) he.le, ← Real.rpow_mul hL.le, ← mul_assoc,
    ← Real.rpow_add hL]
  congr 2
  ring

theorem scalingFactor_pow (hL : 0 < L) (α ε : ℝ) (n m : ℕ) :
    (L ^ (-9 / 8 : ℝ)) ^ n * (L ^ (-1 - α - 1 / 8 + ε / 2)) ^ m =
      L ^ (-(n + (1 + α) * m + (n + m) / 8 - m * ε / 2)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le,
    ← Real.rpow_add hL]
  congr 1
  ring

/-- **The adjustment constant** ([RN1, eq:rg-adjustment-norm]): if `3 c_X L M e_k^ε ≤ 1/30`,
then `e² (1 + 3 c_X L M e_k^ε)² ≤ 10`. -/
theorem exp_two_mul_one_add_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 30) :
    Real.exp 2 * (1 + t) ^ 2 ≤ 10 := by
  have he : Real.exp 2 < 7.4 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have h3 : (1 + t) ^ 2 ≤ (31 / 30) ^ 2 := by
    have : 1 + t ≤ 31 / 30 := by linarith
    nlinarith
  nlinarith [Real.exp_pos 2]

end AbelianGauge.Extraction
