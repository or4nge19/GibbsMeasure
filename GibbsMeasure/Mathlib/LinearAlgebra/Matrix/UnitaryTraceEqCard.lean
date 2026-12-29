/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic

/-!
# A unitary matrix whose trace has real part `n` is the identity

For a unitary `U` of size `n`, `‖U - 1‖²_F = tr ((U - 1)ᴴ (U - 1)) = 2 n - 2 Re tr U`, so
`Re tr U ≤ n` with equality only at `U = 1` (`Matrix.UnitaryGroup.eq_one_of_re_trace_eq_card`).
For the Wilson energy `1 - Re tr U / n` of a plaquette: zero energy is a trivial holonomy.

Searched (pin `d13f23b7`): Mathlib has `Matrix.trace_conjTranspose_mul_self_eq_zero_iff` and the
entry bound `Matrix.entry_norm_bound_of_unitary`; the carrier has `Re tr U ≤ n`
(`Matrix.UnitaryGroup.abs_re_trace_le_card`); neither has the equality case.
-/

@[expose] public section

open scoped ComplexOrder

namespace Matrix.UnitaryGroup

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **A unitary matrix with `Re tr U = n` is the identity**: `tr ((U - 1)ᴴ (U - 1)) = 2 n -
2 Re tr U`. -/
theorem eq_one_of_re_trace_eq_card (U : unitaryGroup n 𝕜)
    (h : RCLike.re (trace (U : Matrix n n 𝕜)) = Fintype.card n) : U = 1 := by
  have hu : star (U : Matrix n n 𝕜) * U = 1 := star_mul_self U
  have hstar : star (trace (U : Matrix n n 𝕜)) =
      2 * (Fintype.card n : 𝕜) - trace (U : Matrix n n 𝕜) := by
    have h2 := RCLike.add_conj (trace (U : Matrix n n 𝕜))
    rw [h] at h2
    rw [RCLike.star_def]
    push_cast at h2
    linear_combination h2
  have htr : (((U : Matrix n n 𝕜) - 1)ᴴ * ((U : Matrix n n 𝕜) - 1)).trace = 0 := by
    rw [conjTranspose_sub, conjTranspose_one, ← star_eq_conjTranspose, sub_mul, mul_sub, mul_sub,
      hu, mul_one, one_mul, one_mul, trace_sub, trace_sub, trace_sub, trace_one,
      star_eq_conjTranspose, trace_conjTranspose, hstar]
    ring
  exact Subtype.ext (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 htr))

end Matrix.UnitaryGroup
