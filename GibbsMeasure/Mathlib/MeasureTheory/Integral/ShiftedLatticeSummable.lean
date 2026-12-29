/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.ShiftedLatticeSum

/-!
# Summability of `(1 + |p|)⁻⁴` over the half-shifted lattice in `ℝ³`

For `R > 0` and the antiperiodic momenta `p_k = (2π/R)(k + ½)`, `k ∈ ℤ³`,
`∑_k (1 + |p_k|)⁻⁴ < ∞` (`EuclideanSpace.summable_inv_one_add_norm_shiftedLatticePoint_pow_four`),
from the momentum sum `R⁻³ ∑_k ((1 + |p_k|²)²)⁻¹ ≤ π⁻¹`
(`EuclideanSpace.tsum_ofReal_inv_sq_add_norm_sq_sq_le`) and `(1 + t²)² ≤ (1 + t)⁴`.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`, L15990:
  "`∑_{P ∈ 𝒫_R} (1 + |P|)⁻⁴ < ∞`".
-/

@[expose] public section

open scoped ENNReal

namespace EuclideanSpace

/-- **`∑_{P ∈ 𝒫_R} (1 + |P|)⁻⁴ < ∞`** over the momenta `P = (2π/R)(k + ½)`, `k ∈ ℤ³`. -/
theorem summable_inv_one_add_norm_shiftedLatticePoint_pow_four {R : ℝ} (hR : 0 < R) :
    Summable fun k : Fin 3 → ℤ ↦ ((1 + ‖shiftedLatticePoint (Real.pi / R) k‖) ^ 4)⁻¹ := by
  have h := tsum_ofReal_inv_sq_add_norm_sq_sq_le hR one_pos
  have key : ∀ {S : ℝ≥0∞}, (ENNReal.ofReal R ^ 3)⁻¹ * S ≤ ENNReal.ofReal ((Real.pi * 1)⁻¹) →
      S ≠ ⊤ := by
    intro S hS htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
      at hS
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hS)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (ENNReal.summable_toReal (key h))
  have hx := norm_nonneg (shiftedLatticePoint (Real.pi / R) k)
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  have h1 : 1 ^ 2 + ‖shiftedLatticePoint (Real.pi / R) k‖ ^ 2 ≤
      (1 + ‖shiftedLatticePoint (Real.pi / R) k‖) ^ 2 := by nlinarith
  calc (1 ^ 2 + ‖shiftedLatticePoint (Real.pi / R) k‖ ^ 2) ^ 2 ≤
        ((1 + ‖shiftedLatticePoint (Real.pi / R) k‖) ^ 2) ^ 2 := by gcongr
    _ = (1 + ‖shiftedLatticePoint (Real.pi / R) k‖) ^ 4 := by ring

end EuclideanSpace
