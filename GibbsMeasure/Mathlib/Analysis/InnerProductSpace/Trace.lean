/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The trace is bounded by the dimension times the operator norm

`ContinuousLinearMap.norm_trace_le_finrank_mul`: on a finite-dimensional inner product space,
`‖tr A‖ ≤ dim E · ‖A‖`, from `LinearMap.trace_eq_sum_inner` in an orthonormal basis.

Intended home: `Mathlib/Analysis/InnerProductSpace/Trace.lean`.

## Searches

Mathlib `d13f23b7` has `LinearMap.trace_eq_sum_inner` and `Matrix.trace`; no operator-norm bound
of the trace of a continuous linear map.
-/

@[expose] public section

open scoped InnerProductSpace

/-- `‖tr A‖ ≤ dim E · ‖A‖` on a finite-dimensional inner product space. -/
theorem ContinuousLinearMap.norm_trace_le_finrank_mul {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (A : E →L[𝕜] E) :
    ‖LinearMap.trace 𝕜 E A‖ ≤ Module.finrank 𝕜 E * ‖A‖ := by
  set b := stdOrthonormalBasis 𝕜 E
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖⟪b i, (A : E →ₗ[𝕜] E) (b i)⟫_𝕜‖ ≤ ∑ _i : Fin (Module.finrank 𝕜 E), ‖A‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (norm_inner_le_norm _ _).trans ?_
        rw [b.orthonormal.1 i, one_mul]
        refine (A.le_opNorm _).trans ?_
        rw [b.orthonormal.1 i, mul_one]
    _ = Module.finrank 𝕜 E * ‖A‖ := by simp
