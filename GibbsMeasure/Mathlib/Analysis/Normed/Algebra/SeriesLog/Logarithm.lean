/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog

/-!
# The logarithmic series is Mathlib's logarithm

The carrier's `NormedSpace.seriesLog 𝕂` (`…/Normed/Algebra/SeriesLog.lean`) and Mathlib's
`NormedSpace.log` (`Mathlib/Analysis/Normed/Algebra/Logarithm.lean`) are the same function:
both are the sum `∑ ((-1)^(n+1)/n) • (a - 1)^n` (with the junk value `0` where it does not
converge), and `NormedSpace.log_eq_tsum 𝕂` reads Mathlib's sum with its coefficients in any
field `𝕂` of characteristic zero.

* `NormedSpace.seriesLog_eq_log`: `seriesLog 𝕂 = log` for every `RCLike 𝕂`; in particular
  `seriesLog 𝕂` does not depend on `𝕂`.
-/

@[expose] public section

namespace NormedSpace

variable (𝕂 : Type*) {𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- **The logarithmic series is Mathlib's logarithm**: `seriesLog 𝕂 = log` for every `RCLike 𝕂`,
on and off the ball of convergence (both take the value `0` where the series does not converge).
-/
theorem seriesLog_eq_log : seriesLog 𝕂 (𝔸 := 𝔸) = log := by
  funext a
  rw [seriesLog_eq_tsum, log_eq_tsum 𝕂]

end NormedSpace
