/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn

/-!
# Ordered products of alternating factors

In a monoid, the ordered product of `2 (k + 1)` factors listed backwards, `A` at the even and `B`
at the odd positions, is `(B A)^{k+1}` (`List.prod_ofFn_rev_ite_even`). This is the product of
the slab operators of a fold, `A = 𝔖` on the even slabs and `B = 𝔖⋆` on the reflected ones,
listed from the top.
-/

@[expose] public section

namespace List

/-- **The ordered product of alternating factors**, listed backwards:
`f (2k+1) ⋯ f 1 f 0 = (B A)^{k+1}` for `f l = A` at the even `l` and `B` at the odd `l`. -/
theorem prod_ofFn_rev_ite_even {M : Type*} [Monoid M] (A B : M) :
    ∀ k : ℕ, (ofFn fun l : Fin (2 * k + 2) ↦ if Even (l.rev : ℕ) then A else B).prod =
      (B * A) ^ (k + 1)
  | 0 => by
    change (ofFn fun l : Fin 2 ↦ if Even (l.rev : ℕ) then A else B).prod = (B * A) ^ 1
    rw [ofFn_succ, ofFn_succ, ofFn_zero, prod_cons, prod_cons, prod_nil, mul_one, pow_one]
    have h0 : ¬Even ((0 : Fin 2).rev : ℕ) := by decide
    have h1 : Even ((Fin.succ 0 : Fin 2).rev : ℕ) := by decide
    simp only [h0, h1, ↓reduceIte]
  | k + 1 => by
    change (ofFn fun l : Fin (2 * k + 2 + 1 + 1) ↦ if Even (l.rev : ℕ) then A else B).prod =
      (B * A) ^ (k + 1 + 1)
    rw [ofFn_succ, ofFn_succ, prod_cons, prod_cons]
    have e : ∀ i : Fin (2 * k + 2),
        (((Fin.succ (Fin.succ i)) : Fin (2 * k + 2 + 1 + 1)).rev : ℕ) = (i.rev : ℕ) := fun i ↦ by
      rw [Fin.val_rev, Fin.val_rev, Fin.val_succ, Fin.val_succ]
      omega
    simp only [e]
    rw [prod_ofFn_rev_ite_even A B k, pow_succ' (B * A) (k + 1), mul_assoc]
    have h0 : ¬Even ((0 : Fin (2 * k + 2 + 1 + 1)).rev : ℕ) := by
      rw [Fin.val_rev, Fin.val_zero, Nat.even_iff]
      omega
    have h1 : Even (((Fin.succ 0 : Fin (2 * k + 2 + 1 + 1))).rev : ℕ) := by
      rw [Fin.val_rev, Fin.val_succ, Fin.val_zero]
      exact ⟨k + 1, by omega⟩
    simp only [h0, h1, ↓reduceIte]

end List
