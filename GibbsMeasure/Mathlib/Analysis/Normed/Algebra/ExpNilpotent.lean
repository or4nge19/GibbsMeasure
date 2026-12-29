/-
Copyright (c) 2026 Anirudh Vegesana, Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anirudh Vegesana, Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The exponential of a nilpotent element

At a nilpotent element of a topological algebra the exponential series is a finite sum, and
`NormedSpace.exp` is Mathlib's algebraic exponential `IsNilpotent.exp`:

* `NormedSpace.exp_eq_finset_sum_of_isNilpotent`: `exp x = ∑_{i < nilpotencyClass x} (i!)⁻¹ • x^i`,
  with the coefficients in any field `𝕂` of characteristic zero;
* `NormedSpace.exp_eq_isNilpotent_exp`: `exp x = IsNilpotent.exp x` in a topological `ℚ`-algebra,
  commutative or not.

The first two are the statements of the open Mathlib PR #33948 (Anirudh Vegesana) for
`Mathlib/Analysis/Normed/Algebra/Exponential.lean`, where the exponential `exp 𝕂` carries its
field and `exp_eq_isNilpotent_exp` is stated over a division ring and, in
`Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean`, for matrices over a division ring. At
the pin `NormedSpace.exp` has no field argument (its `ℚ`-structure is chosen), so both are stated
in the topological-algebra section of `Exponential.lean`, at any ring: the PR's division-ring and
matrix statements are its cases.
-/

@[expose] public section

open scoped Nat

namespace NormedSpace

variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

variable (𝕂 : Type*) [Field 𝕂] [Algebra 𝕂 𝔸] in
/-- **The exponential of a nilpotent element is a finite sum**:
`exp x = ∑_{i < nilpotencyClass x} (i!)⁻¹ • x^i`, with the coefficients in any field `𝕂` of
characteristic zero. -/
theorem exp_eq_finset_sum_of_isNilpotent [CharZero 𝕂] {x : 𝔸} (ha : IsNilpotent x) :
    exp x = ∑ i ∈ Finset.range (nilpotencyClass x), (i ! : 𝕂)⁻¹ • x ^ i := by
  rw [exp_eq_tsum 𝕂]
  exact tsum_eq_sum fun i hi ↦ by
    rw [pow_eq_zero_of_le (by simpa using hi) (pow_nilpotencyClass ha), smul_zero]

/-- **The exponential of a nilpotent element is its algebraic exponential**:
`exp x = IsNilpotent.exp x` in a topological `ℚ`-algebra, commutative or not. -/
theorem exp_eq_isNilpotent_exp [Algebra ℚ 𝔸] {x : 𝔸} (ha : IsNilpotent x) :
    exp x = IsNilpotent.exp x := by
  rw [exp_eq_finset_sum_of_isNilpotent ℚ ha, IsNilpotent.exp_eq_sum (pow_nilpotencyClass ha)]

end NormedSpace

/-- The finite exponential of a nilpotent element agrees with its analytic exponential. -/
theorem IsNilpotent.exp_eq_normedSpace_exp {A : Type*} [NormedRing A] [Algebra ℚ A]
    {x : A} (hx : IsNilpotent x) : IsNilpotent.exp x = NormedSpace.exp x := by
  obtain ⟨n, hn⟩ := hx
  rw [IsNilpotent.exp_eq_sum hn, NormedSpace.exp_eq_tsum_rat]
  exact (tsum_eq_sum fun k hk ↦ by
    rw [pow_eq_zero_of_le (by simpa using hk) hn, smul_zero]).symm
