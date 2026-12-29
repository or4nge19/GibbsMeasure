/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog

/-!
# The logarithmic series at a unipotent element

For `a` in a normed algebra with `(a - 1)^k = 0`, the logarithmic series
`NormedSpace.seriesLog 𝕂 a = ∑_{r ≥ 1} (-1)^{r-1} / r • (a - 1)^r` is the finite sum of its first
`k` terms: no norm condition on `a - 1` is needed.

* `NormedSpace.seriesLog_eq_sum_of_pow_eq_zero`.
-/

@[expose] public section

namespace NormedSpace

variable (𝕂 : Type*) {𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- **The logarithmic series at a unipotent element is a finite sum**: if `(a - 1)^k = 0`, then
`log a = ∑_{n < k} (-1)^{n+1} / n • (a - 1)^n`, whatever the norm of `a - 1`. -/
theorem seriesLog_eq_sum_of_pow_eq_zero {a : 𝔸} {k : ℕ} (hk : (a - 1) ^ k = 0) :
    seriesLog 𝕂 a = ∑ n ∈ Finset.range k, ((-1) ^ (n + 1) / n : 𝕂) • (a - 1) ^ n := by
  rw [seriesLog_eq_tsum]
  exact tsum_eq_sum fun n hn ↦ by
    rw [pow_eq_zero_of_le (by simpa using hn) hk, smul_zero]

end NormedSpace
