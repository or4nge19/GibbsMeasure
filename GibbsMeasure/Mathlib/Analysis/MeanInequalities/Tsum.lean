/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.MeanInequalities

/-!
# Hölder and Cauchy–Schwarz for `ℝ≥0∞`-valued series

Mathlib has Hölder's inequality for finite `ℝ≥0∞` sums (`ENNReal.inner_le_Lp_mul_Lq`) and for
summable `ℝ≥0` series (`NNReal.inner_le_Lp_mul_Lq_tsum`). In `ℝ≥0∞` every series converges, so
the finite inequality passes to `tsum` with no summability hypothesis: a `tsum` is the supremum
of its finite partial sums.

## Main statements

* `ENNReal.inner_le_Lp_mul_Lq_tsum`: Hölder's inequality for `ℝ≥0∞`-valued series.
* `ENNReal.tsum_mul_sq_le`: its Cauchy–Schwarz case `(∑ f g)² ≤ (∑ f²)(∑ g²)`.
* `ENNReal.tsum_mul_le_of_tsum_sq_le`: `∑ f g ≤ a b c` from `∑ f² ≤ a² c` and `∑ g² ≤ b² c`.

## Provenance

Ported verbatim from DeSitterObservers `ToMathlib/Analysis/MeanInequalities.lean` (`a049523`),
the same staged Mathlib object; both copies go when it is upstreamed. In Mathlib it belongs in
`Mathlib/Analysis/MeanInequalities.lean`; it is a separate file here because
`GibbsMeasure/Mathlib/Analysis/MeanInequalities.lean` stages Mathlib PR #44816 verbatim.
-/

public section

open scoped ENNReal

namespace ENNReal

variable {ι : Type*}

/-- **Hölder's inequality for `ℝ≥0∞`-valued series**, with no summability hypothesis. -/
theorem inner_le_Lp_mul_Lq_tsum (f g : ι → ℝ≥0∞) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∑' i, f i * g i ≤ (∑' i, f i ^ p) ^ (1 / p) * (∑' i, g i ^ q) ^ (1 / q) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => (ENNReal.inner_le_Lp_mul_Lq s f g hpq).trans ?_
  gcongr
  · exact one_div_nonneg.mpr hpq.nonneg
  · exact ENNReal.sum_le_tsum s
  · exact one_div_nonneg.mpr hpq.symm.nonneg
  · exact ENNReal.sum_le_tsum s

/-- **Cauchy–Schwarz for `ℝ≥0∞`-valued series**: `(∑ f g)² ≤ (∑ f²)(∑ g²)`. -/
theorem tsum_mul_sq_le (f g : ι → ℝ≥0∞) :
    (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
  have h := inner_le_Lp_mul_Lq_tsum f g Real.HolderConjugate.two_two
  simp only [ENNReal.rpow_two] at h
  calc (∑' i, f i * g i) ^ 2
      ≤ ((∑' i, f i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, g i ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

/-- **`∑ f g ≤ a b c` from `∑ f² ≤ a² c` and `∑ g² ≤ b² c`**: Cauchy–Schwarz with the weights
split evenly. -/
theorem tsum_mul_le_of_tsum_sq_le {f g : ι → ℝ≥0∞} {a b c : ℝ≥0∞}
    (hf : ∑' i, f i ^ 2 ≤ a ^ 2 * c) (hg : ∑' i, g i ^ 2 ≤ b ^ 2 * c) :
    ∑' i, f i * g i ≤ a * b * c := by
  refine le_of_not_gt fun h => (ENNReal.pow_lt_pow_left two_ne_zero h).not_ge ?_
  calc (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := tsum_mul_sq_le f g
    _ ≤ a ^ 2 * c * (b ^ 2 * c) := by gcongr
    _ = (a * b * c) ^ 2 := by ring

end ENNReal
