/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# Big operators over finite dependent products

This file stages a small `Fintype` wrapper around Mathlib's `Finset.prod_univ_sum`, specialized to
dependent function types, and the product over the functions on a one-point type.

## Tags

big operators, finite types, dependent products

Ported from ManyBody `ManyBody/ToMathlib/Algebra/BigOperators/Pi.lean`
at `1a9977c0` (module patch `99c9a1fe`).
-/

@[expose] public section


namespace Fintype

variable {ι R M : Type*} {β : ι → Type*}

/-- Sum a product of independent factors over a finite dependent function type.

This is the `Fintype` form of `Finset.prod_univ_sum`, with all fibers taken to be `Finset.univ`. -/
theorem sum_pi_prod [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)] [CommSemiring R]
    (f : ∀ i, β i → R) :
    (∑ x : ∀ i, β i, ∏ i, f i (x i)) = ∏ i, ∑ x : β i, f i x := by
  classical
  calc
    (∑ x : ∀ i, β i, ∏ i, f i (x i)) =
        ∑ x ∈ Fintype.piFinset (fun i => (Finset.univ : Finset (β i))), ∏ i, f i (x i) := by
      rw [Fintype.piFinset_univ]
    _ = ∏ i, ∑ x ∈ (Finset.univ : Finset (β i)), f i x := by
      exact (Finset.prod_univ_sum (t := fun i => (Finset.univ : Finset (β i))) f).symm
    _ = ∏ i, ∑ x : β i, f i x := by
      simp

/-- Split a finite product into one chosen factor and the product over the complement subtype.

This is the subtype-domain form of `Fintype.prod_eq_mul_prod_compl`; it is useful for recursive
arguments that move from a finite type to `{x // x ∈ ({a}ᶜ : Set ι)}` after removing `a`. -/
theorem prod_eq_mul_prod_compl_subtype [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (a : ι) (f : ι → M) :
    f a * (∏ x : {x // x ∈ ({a}ᶜ : Set ι)}, f x) = ∏ x : ι, f x := by
  rw [← Finset.prod_subtype ({a}ᶜ : Finset ι) (by intro x; simp) f]
  exact (Fintype.prod_eq_mul_prod_compl (a := a) (f := f)).symm

@[to_additive]
theorem prod_fun_unique [Unique ι] [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    [CommMonoid M] (f : (ι → κ) → M) : ∏ x, f x = ∏ b, f fun _ => b :=
  prod_equiv (Equiv.funUnique ι κ) f _ fun x =>
    congrArg f (funext fun i => congrArg x (Unique.eq_default i))

end Fintype
