/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential of a square-zero element

In a topological `ℂ`-algebra the exponential series of an element `x` with `x² = 0` stops at its
linear term: `exp x = 1 + x`. (`IsNilpotent.exp_eq_one_add_of_sq_eq_zero` is the same statement for
the algebraic exponential `IsNilpotent.exp`; the analytic `NormedSpace.exp` is a different
function.)

## Searches

Mathlib `d13f23b7`: `NormedSpace.exp_eq_tsum`, `tsum_eq_sum`; no `NormedSpace.exp` lemma for
square-zero or nilpotent elements (`Mathlib/Analysis/Normed/Algebra/Exponential.lean`).
-/

@[expose] public section

namespace NormedSpace

/-- **The exponential of a square-zero element**: in a topological `ℂ`-algebra, `x² = 0` gives
`exp x = 1 + x`. -/
theorem exp_eq_one_add_of_sq_eq_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] {x : 𝔸} (hx : x ^ 2 = 0) : exp x = 1 + x := by
  have h : exp x = ∑' n : ℕ, ((n.factorial : ℂ))⁻¹ • x ^ n := by
    rw [exp_eq_tsum ℂ]
  have hz : ∀ n ∉ Finset.range 2, ((n.factorial : ℂ))⁻¹ • x ^ n = 0 := by
    intro n hn
    have h2 : 2 ≤ n := by
      rw [Finset.mem_range, not_lt] at hn
      exact hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [pow_add, hx, zero_mul, smul_zero]
  rw [h, tsum_eq_sum hz]
  simp [Finset.sum_range_succ]

end NormedSpace
