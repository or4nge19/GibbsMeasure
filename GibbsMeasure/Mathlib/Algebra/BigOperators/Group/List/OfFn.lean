/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Scalars in ordered products

In an algebra `M` over a commutative semiring `S`, scalars factor out of an ordered product
(`List.prod_ofFn_smul`): `(r₀ • f₀) ⋯ (rₙ • fₙ) = (r₀ ⋯ rₙ) • (f₀ ⋯ fₙ)`.
-/

@[expose] public section

namespace List

/-- Scalars factor out of an ordered product. -/
theorem prod_ofFn_smul {S M : Type*} [CommSemiring S] [Semiring M] [Algebra S M] :
    ∀ {n : ℕ} (r : Fin n → S) (f : Fin n → M),
      (ofFn fun j ↦ r j • f j).prod = (∏ j, r j) • (ofFn f).prod
  | 0, r, f => by simp
  | n + 1, r, f => by
    rw [ofFn_succ, prod_cons, prod_ofFn_smul, ofFn_succ (f := f), prod_cons,
      Fin.prod_univ_succ, smul_mul_smul_comm]

end List
