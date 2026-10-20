/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# Powers of a sum in a noncommutative semiring

`(∑ i, f i) ^ n = ∑ p : Fin n → ι, f (p 0) * ⋯ * f (p (n - 1))`, the product taken in order
(`Fintype.sum_pow_eq_sum_prod_ofFn`). In a commutative semiring this is `Finset.sum_pow'`; the
ordered form is the expansion of a power of a sum of operators into a sum over sequences (walks).

Searched (pin `d13f23b7`): `Finset.sum_pow'`, `Finset.prod_univ_sum` (`CommSemiring`),
`Finset.sum_pow_of_commute` (pairwise commuting summands); no ordered form.
-/

@[expose] public section

namespace Fintype

variable {ι R : Type*} [Fintype ι] [Semiring R]

/-- **The ordered expansion of a power of a sum**: in a semiring,
`(∑ i, f i) ^ n = ∑ p : Fin n → ι, (List.ofFn fun k ↦ f (p k)).prod`. -/
theorem sum_pow_eq_sum_prod_ofFn (f : ι → R) (n : ℕ) :
    (∑ i, f i) ^ n = ∑ p : Fin n → ι, (List.ofFn fun k ↦ f (p k)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv fun _ ↦ ι) _ _ fun x ↦ by
      simp [Fin.consEquiv, List.ofFn_succ]

end Fintype
