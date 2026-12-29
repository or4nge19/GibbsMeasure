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

For a commutative monoid `M` acting on a monoid `N` with `M`, `N` commuting and the action a tower,
scalars factor out of an ordered product (`List.prod_ofFn_smul`):
`(r₀ • f₀) ⋯ (rₙ • fₙ) = (r₀ ⋯ rₙ) • (f₀ ⋯ fₙ)`; in particular in an algebra over a commutative
semiring. The list of the values of `f` read backwards is the list of the values of `f ∘ Fin.rev`
(`List.reverse_ofFn`).

## Provenance

`List.prod_ofFn_smul` has the statement of QuantumlibCore's (HEAD `6a7a0222`,
`QuantumlibCore/ToMathlib/Algebra/BigOperators/ListSmul.lean`, Axiomatic AI, Matteo Cipollina and
Benjamin Breen; a monoid action), more general than the carrier's earlier algebra form; the proof
is the carrier's.
-/

@[expose] public section

namespace List

/-- Scalars factor out of an ordered product. -/
theorem prod_ofFn_smul {M N : Type*} [CommMonoid M] [Monoid N] [MulAction M N]
    [IsScalarTower M N N] [SMulCommClass M N N] :
    ∀ {n : ℕ} (r : Fin n → M) (f : Fin n → N),
      (ofFn fun i ↦ r i • f i).prod = (∏ i, r i) • (ofFn f).prod
  | 0, r, f => by simp
  | n + 1, r, f => by
    rw [ofFn_succ, prod_cons, prod_ofFn_smul, ofFn_succ (f := f), prod_cons,
      Fin.prod_univ_succ, smul_mul_smul_comm]

/-- **The list of the values of `f` read backwards** is the list of the values of `f ∘ Fin.rev`. -/
theorem reverse_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (ofFn f).reverse = ofFn fun i ↦ f i.rev := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  rw [getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev, length_ofFn]
  simp only [length_reverse, length_ofFn] at h₁
  omega

end List
