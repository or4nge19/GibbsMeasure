/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# A weighted pullback of the standard basis vectors

For a map `ρ : J → I` and a weight `w : J → R`, the linear map `v ↦ w * (v ∘ ρ)` from `I → R` to
`J → R` sends the standard basis vector `e_i` to `c • e_j` when `j` lies over `i` with weight `c`
and is the only point over `i` with a nonzero weight. The decidable equalities are implicit
arguments, so that the lemma applies to the basis vectors of any decidable structure.

* `LinearMap.mulLeft_comp_funLeft_single`.
-/

@[expose] public section

namespace LinearMap

variable {R I J : Type*} [CommSemiring R]

/-- **A weighted pullback on a standard basis vector**: if `ρ j = i`, `w j = c`, and every `j'`
with `w j' ≠ 0` and `ρ j' = i` is `j`, then `w * (e_i ∘ ρ) = c • e_j`. -/
theorem mulLeft_comp_funLeft_single {_dI : DecidableEq I} {_dJ : DecidableEq J} (ρ : J → I)
    (w : J → R) {i : I} {j : J} {c : R}
    (hρ : ρ j = i) (hw : w j = c) (h : ∀ j', w j' ≠ 0 → ρ j' = i → j' = j) :
    (mulLeft R w ∘ₗ funLeft R R ρ) (Pi.single i 1) = c • Pi.single j 1 := by
  funext j'
  rw [comp_apply, mulLeft_apply, Pi.mul_apply, funLeft_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j' = j
  · subst hj
    rw [hρ, Pi.single_eq_same, Pi.single_eq_same, hw]
  · rw [Pi.single_eq_of_ne hj, mul_zero]
    by_cases hi : ρ j' = i
    · by_cases hw' : w j' = 0
      · rw [hw', zero_mul]
      · exact absurd (h j' hw' hi) hj
    · rw [Pi.single_eq_of_ne hi, mul_zero]

end LinearMap
