/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Pi

/-!
# The product of `Pi.mulSingle` over a finite set is a multiplicative indicator

The function-level form of `Finset.prod_pi_mulSingle`: the product over `j ∈ s` of the functions
`Pi.mulSingle j (f j)` is `Set.mulIndicator ↑s f`; additively, the sum of the functions
`Pi.single j (f j)` is `Set.indicator ↑s f`. The analogue for finitely supported functions is
`Finsupp.indicator_eq_sum_single`.
-/

@[expose] public section

namespace Finset

variable {ι M : Type*} [DecidableEq ι] [CommMonoid M]

/-- The product of the functions `Pi.mulSingle j (f j)`, `j ∈ s`, is the multiplicative indicator
of `s` applied to `f`. -/
@[to_additive /-- The sum of the functions `Pi.single j (f j)`, `j ∈ s`, is the indicator of `s`
applied to `f`. -/]
theorem prod_pi_mulSingle_eq_mulIndicator (s : Finset ι) (f : ι → M) :
    ∏ j ∈ s, Pi.mulSingle j (f j) = Set.mulIndicator (↑s) f := by
  funext a
  rw [Finset.prod_apply, Finset.prod_pi_mulSingle]
  by_cases h : a ∈ s <;> simp [h]

end Finset
