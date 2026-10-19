/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The trace of a unitary matrix is bounded by the dimension

The entries of a unitary matrix have norm at most `1` (`entry_norm_bound_of_unitary`), so the real
part of its trace is at most the dimension in absolute value:
`|re tr U| ≤ card n` (`Matrix.UnitaryGroup.abs_re_trace_le_card`). This bounds the Wilson action
of a unitary representation plaquette by plaquette.
-/

public section

namespace Matrix.UnitaryGroup

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

theorem abs_re_trace_le_card (U : unitaryGroup n 𝕜) :
    |RCLike.re (trace (U : Matrix n n 𝕜))| ≤ Fintype.card n := by
  refine (RCLike.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ entry_norm_bound_of_unitary U.2 i i

end Matrix.UnitaryGroup
