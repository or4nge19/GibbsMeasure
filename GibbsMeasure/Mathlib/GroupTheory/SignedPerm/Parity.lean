/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Ring.Parity

/-!
# The parity rule for hyperoctahedral tensors

The sign changes `t : ι → ℤˣ` of the coordinates act on the component of index `μ : Fin n → ι` of a
tensor in `(R^ι)^{⊗n}` (`R` a domain of characteristic zero) by the product `∏ᵢ t (μ i)`. A
component `c` of an equivariant map that transforms like the free indices `ν : Fin m → ι`
(`∏ᵢ t (μ i) c = ∏ⱼ t (ν j) c` for every sign change) vanishes unless every index value `α`
occurs equally often modulo `2` among `μ` and among `ν`
(`card_filter_mod_two_eq_of_forall_prod_mul_eq`): change the sign of `α` alone. For an invariant
tensor (`m = 0`) every value occurs an even number of times
(`even_card_filter_of_forall_prod_mul_eq`). This is the parity rule [CA, Lemma
10.1:lem-parity-rule] behind the classification of hyperoctahedral-invariant local operators
[CA, Proposition 10.1:prop-dimension-six] = [Y, Proposition 8.9]; it holds for every index type.
-/

@[expose] public section

open Finset

namespace SignedPerm

variable {ι R : Type*} [DecidableEq ι] [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
/-- The sign change of the single coordinate `α` multiplies the component of index `μ` by
`(-1)^{#{i | μ i = α}}`. -/
theorem prod_mulSingle_neg_one {n : ℕ} (μ : Fin n → ι) (α : ι) :
    ∏ i, (((Pi.mulSingle α (-1) : ι → ℤˣ) (μ i) : ℤ) : R) =
      (-1) ^ (univ.filter fun i ↦ μ i = α).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not univ fun i ↦ μ i = α]
  have h₁ : ∀ i ∈ univ.filter fun i ↦ μ i = α,
      (((Pi.mulSingle α (-1) : ι → ℤˣ) (μ i) : ℤ) : R) = -1 := fun i hi ↦ by
    rw [(mem_filter.1 hi).2, Pi.mulSingle_eq_same]
    simp
  have h₂ : ∀ i ∈ univ.filter fun i ↦ ¬μ i = α,
      (((Pi.mulSingle α (-1) : ι → ℤˣ) (μ i) : ℤ) : R) = 1 := fun i hi ↦ by
    rw [Pi.mulSingle_eq_of_ne (mem_filter.1 hi).2]
    simp
  rw [prod_congr rfl h₁, prod_congr rfl h₂, prod_const, prod_const_one, mul_one]

/-- **The parity rule** [CA, Lemma 10.1:lem-parity-rule]: a nonzero component `c` that transforms
under sign changes like the free indices `ν` (`∏ᵢ t (μ i) c = ∏ⱼ t (ν j) c`) has every index value
`α` occurring equally often modulo `2` among `μ` and among `ν`. -/
theorem card_filter_mod_two_eq_of_forall_prod_mul_eq {n m : ℕ} {μ : Fin n → ι} {ν : Fin m → ι}
    {c : R} (h : ∀ t : ι → ℤˣ, (∏ i, ((t (μ i) : ℤ) : R)) * c = (∏ j, ((t (ν j) : ℤ) : R)) * c)
    (hc : c ≠ 0) (α : ι) :
    (univ.filter fun i ↦ μ i = α).card % 2 = (univ.filter fun j ↦ ν j = α).card % 2 := by
  have h2 : ((2 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.2 (by decide)
  have hne : (1 : R) ≠ -1 := fun h1 ↦ h2 (by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    nth_rw 1 [h1]
    exact neg_add_cancel 1)
  have hα := h (Pi.mulSingle α (-1))
  rw [prod_mulSingle_neg_one, prod_mulSingle_neg_one] at hα
  have hpow := mul_right_cancel₀ hc hα
  rcases Nat.even_or_odd (univ.filter fun i ↦ μ i = α).card with he | ho <;>
    rcases Nat.even_or_odd (univ.filter fun j ↦ ν j = α).card with he' | ho'
  · rw [Nat.even_iff.1 he, Nat.even_iff.1 he']
  · rw [he.neg_one_pow, ho'.neg_one_pow] at hpow
    exact absurd hpow hne
  · rw [ho.neg_one_pow, he'.neg_one_pow] at hpow
    exact absurd hpow.symm hne
  · rw [Nat.odd_iff.1 ho, Nat.odd_iff.1 ho']

/-- **Invariant hyperoctahedral tensors** [CA, Lemma 10.1:lem-parity-rule]: a nonzero component of a
tensor invariant under the sign changes has every index value occurring an even number of
times. -/
theorem even_card_filter_of_forall_prod_mul_eq {n : ℕ} {μ : Fin n → ι} {c : R}
    (h : ∀ t : ι → ℤˣ, (∏ i, ((t (μ i) : ℤ) : R)) * c = c) (hc : c ≠ 0) (α : ι) :
    Even (univ.filter fun i ↦ μ i = α).card := by
  have h' := card_filter_mod_two_eq_of_forall_prod_mul_eq (ν := Fin.elim0)
    (fun t ↦ by simpa using h t) hc α
  simpa [Nat.even_iff] using h'

end SignedPerm
