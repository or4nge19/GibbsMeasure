/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLog

/-!
# The logarithmic series of the traces under a norm bound

For a complex square matrix `X` with `‖X‖ < 1` in the `L²` operator norm (scope
`Matrix.Norms.L2Operator`), the logarithmic series of the traces
`∑_{k ≥ 1} (-1)^{k+1} tr (X^k) / k` converges absolutely: the norm bound gives spectral radius
`< 1` (`spectralRadius_lt_one_of_norm_lt_one`) and `Matrix.summable_norm_trace_log` applies.

* `Matrix.summable_norm_trace_log_of_norm_lt_one`: absolute convergence for `‖X‖ < 1`.
* `Matrix.summable_trace_log_of_norm_lt_one`: convergence for `‖X‖ < 1`.

The composition is stated with the series as the expected type. Written as
`(summable_norm_trace_log (spectralRadius_lt_one_of_norm_lt_one hX)).of_norm`, the application is
elaborated without expected type: the matrix and its index type are then metavariables while the
instances that `spectralRadius_lt_one_of_norm_lt_one` takes from the scope (the `C⋆`-algebra
`Matrix.instCStarAlgebra`) are unified with the matrix instances of
`Matrix.summable_norm_trace_log`, and the elaboration does not finish within the default
heartbeats; with the matrix known the same check is immediate.

Searched (pin d13f23b7): Mathlib declares nothing named with `trace_log`, `summable…trace` or
`trace…summable`; the carrier has the summability of this series at spectral radius `< 1` only
(`Matrix.summable_norm_trace_log`).
-/

@[expose] public section

open Complex Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Absolute convergence of the logarithmic series of the traces for `‖X‖ < 1`** (`L²` operator
norm): `∑_k ‖(-1)^{k+1} tr (X^k) / k‖ < ∞`. -/
theorem summable_norm_trace_log_of_norm_lt_one {X : Matrix n n ℂ} (hX : ‖X‖ < 1) :
    Summable fun k : ℕ ↦ ‖(-1) ^ (k + 1) * (X ^ k).trace / k‖ :=
  summable_norm_trace_log (spectralRadius_lt_one_of_norm_lt_one hX)

/-- **Convergence of the logarithmic series of the traces for `‖X‖ < 1`** (`L²` operator norm):
`∑_k (-1)^{k+1} tr (X^k) / k` is summable. -/
theorem summable_trace_log_of_norm_lt_one {X : Matrix n n ℂ} (hX : ‖X‖ < 1) :
    Summable fun k : ℕ ↦ (-1) ^ (k + 1) * (X ^ k).trace / k :=
  (summable_norm_trace_log_of_norm_lt_one hX).of_norm

end Matrix
