/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Unitary operators through their adjoints

A bounded operator `u` on a Hilbert space is unitary iff its adjoint is a two-sided inverse
(`ContinuousLinearMap.mem_unitary_iff_adjoint`), and the adjoint of a unitary is any of its right
inverses (`ContinuousLinearMap.adjoint_eq_of_mem_unitary`). Both restate `Unitary.mem_iff` with
the adjoint and composition of operators in place of `star` and the multiplication of the
`C⋆`-algebra `H →L[𝕜] H`, so that they apply to families of operators given by compositions.

## Searches

Mathlib `d13f23b7`: `Unitary.mem_iff`, `Unitary.star_mul_self_of_mem`,
`ContinuousLinearMap.star_eq_adjoint`, `ContinuousLinearMap.norm_map_of_mem_unitary`,
`ContinuousLinearMap.inner_map_map_of_mem_unitary`; no characterisation by the adjoint.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **An operator is unitary iff its adjoint is a two-sided inverse.** -/
theorem mem_unitary_iff_adjoint {u : H →L[𝕜] H} :
    u ∈ unitary (H →L[𝕜] H) ↔ adjoint u ∘L u = 1 ∧ u ∘L adjoint u = 1 := by
  rw [Unitary.mem_iff, star_eq_adjoint]
  rfl

/-- **The adjoint of a unitary is its right inverse**: `u T = 1` gives `u† = T`. -/
theorem adjoint_eq_of_mem_unitary {u T : H →L[𝕜] H} (hu : u ∈ unitary (H →L[𝕜] H))
    (h : u ∘L T = 1) : adjoint u = T := by
  have h' : u * T = 1 := h
  calc adjoint u = star u * (u * T) := by rw [h', mul_one, star_eq_adjoint]
    _ = T := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]

end ContinuousLinearMap
