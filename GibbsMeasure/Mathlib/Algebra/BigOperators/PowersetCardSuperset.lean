/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Sums over the sets of a size between a fixed set and a superset

For a finite type `α`, sets `P ⊆ A` and a size `d ≥ #P`, summing a function of `S` over the pairs
`P ⊆ R ⊆ S` with `R ⊆ A`, `#R = d` counts each `S ⊇ P` exactly `C(#(A ∩ S) - #P, d - #P)` times.
With the weight `γ ^ #(S \ R) = γ ^ (#S - d)` this is the degree count of a vertex of a tree
expansion: the `d` contracted arguments `R` of a kernel, then the uncontracted rest `S \ R`.

* `Finset.sum_filter_powersetCard_sum_filter_superset`: the count for a fixed set `P`;
* `Finset.factorial_mul_sum_powersetCard_sum_filter_superset` (`P = ∅`):
  `d! ∑_{R ⊆ A, #R = d} ∑_{S ⊇ R} γ^{#(S \ R)} a S = ∑_S (#(A ∩ S))_d γ^{#S - d} a S`, with the
  falling factorial `(m)_d = m (m - 1) ⋯ (m - d + 1)`;
* `Finset.factorial_mul_sum_filter_mem_powersetCard_sum_filter_superset` (`P = {u}`, `d ≥ 1`):
  `(d - 1)! ∑_{R ⊆ A, #R = d, u ∈ R} ∑_{S ⊇ R} γ^{#(S \ R)} a S =
  ∑_{S ∋ u} (#(A ∩ S) - 1)_{d - 1} γ^{#S - d} a S`.

## Searches

Mathlib `d13f23b7` counts the sets of a size containing a fixed set
(`Finset.card_filter_powersetCard_subset`); declaration search for sums over `powersetCard` of
sums over supersets (`powersetCard` with `superset`, `sum_powersetCard`): only
`Finset.prod_powersetCard` and two lemmas internal to the Newton identities, which are not this
count.
-/

@[expose] public section

open Finset

namespace Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Counting the sets of a size between a fixed set and a superset**: for `P ⊆ A` and
`#P ≤ d`, summing `γ ^ #(S \ R) a S` over the sets `R ⊆ A` of size `d` containing `P` and the
sets `S ⊇ R` is summing `C(#(A ∩ S) - #P, d - #P) γ ^ (#S - d) a S` over the sets `S ⊇ P`. -/
theorem sum_filter_powersetCard_sum_filter_superset {A P : Finset α} (hP : P ⊆ A) {d : ℕ}
    (hd : #P ≤ d) (γ : ℝ) (a : Finset α → ℝ) :
    ∑ R ∈ (A.powersetCard d).filter (P ⊆ ·), ∑ S ∈ univ.filter (R ⊆ ·), γ ^ #(S \ R) * a S =
      ∑ S ∈ univ.filter (P ⊆ ·),
        ((#(A ∩ S) - #P).choose (d - #P) : ℝ) * (γ ^ (#S - d) * a S) := by
  have h1 : ∀ R ∈ (A.powersetCard d).filter (P ⊆ ·),
      ∑ S ∈ univ.filter (R ⊆ ·), γ ^ #(S \ R) * a S =
        ∑ S, if R ⊆ S then γ ^ (#S - d) * a S else 0 := by
    intro R hR
    rw [sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    split_ifs with hRS
    · rw [card_sdiff_of_subset hRS, (mem_powersetCard.1 (mem_filter.1 hR).1).2]
    · rfl
  rw [sum_congr rfl h1, sum_comm]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  split_ifs with hPS
  · have hc : #(((A.powersetCard d).filter (P ⊆ ·)).filter (· ⊆ S)) =
        (#(A ∩ S) - #P).choose (d - #P) := by
      rw [← card_filter_powersetCard_subset P (A ∩ S) d (subset_inter hP hPS) hd]
      congr 1
      ext R
      simp only [mem_filter, mem_powersetCard, subset_inter_iff]
      tauto
    rw [hc]
  · have h0 : ((A.powersetCard d).filter (P ⊆ ·)).filter (· ⊆ S) = ∅ :=
      filter_eq_empty_iff.2 fun R hR hRS ↦ hPS ((mem_filter.1 hR).2.trans hRS)
    rw [h0, card_empty, Nat.cast_zero, zero_mul]

/-- **The degree count of a kernel**: `d! ∑_{R ⊆ A, #R = d} ∑_{S ⊇ R} γ^{#(S \ R)} a S` is
`∑_S (#(A ∩ S))_d γ^{#S - d} a S`, with the falling factorial `(m)_d = m! / (m - d)!`
(`Nat.descFactorial`). -/
theorem factorial_mul_sum_powersetCard_sum_filter_superset (A : Finset α) (d : ℕ) (γ : ℝ)
    (a : Finset α → ℝ) :
    (d.factorial : ℝ) * ∑ R ∈ A.powersetCard d, ∑ S ∈ univ.filter (R ⊆ ·), γ ^ #(S \ R) * a S =
      ∑ S, ((#(A ∩ S)).descFactorial d : ℝ) * (γ ^ (#S - d) * a S) := by
  have h := sum_filter_powersetCard_sum_filter_superset (d := d) (empty_subset A) (by simp) γ a
  have e1 : (A.powersetCard d).filter (∅ ⊆ ·) = A.powersetCard d :=
    filter_true_of_mem fun R _ ↦ empty_subset R
  have e2 : (univ : Finset (Finset α)).filter (∅ ⊆ ·) = univ :=
    filter_true_of_mem fun S _ ↦ empty_subset S
  rw [e1, e2, card_empty] at h
  simp only [Nat.sub_zero] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

/-- **The rooted degree count of a kernel**: for `u ∈ A` and `d ≥ 1`,
`(d - 1)! ∑_{R ⊆ A, #R = d, u ∈ R} ∑_{S ⊇ R} γ^{#(S \ R)} a S` is
`∑_{S ∋ u} (#(A ∩ S) - 1)_{d - 1} γ^{#S - d} a S`, with the falling factorial
`(m)_k = m! / (m - k)!` (`Nat.descFactorial`). -/
theorem factorial_mul_sum_filter_mem_powersetCard_sum_filter_superset {A : Finset α} {u : α}
    (hu : u ∈ A) {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) (a : Finset α → ℝ) :
    ((d - 1).factorial : ℝ) * ∑ R ∈ (A.powersetCard d).filter (u ∈ ·),
        ∑ S ∈ univ.filter (R ⊆ ·), γ ^ #(S \ R) * a S =
      ∑ S ∈ univ.filter (u ∈ ·),
        ((#(A ∩ S) - 1).descFactorial (d - 1) : ℝ) * (γ ^ (#S - d) * a S) := by
  have h := sum_filter_powersetCard_sum_filter_superset (d := d) (singleton_subset_iff.2 hu)
    (by simpa using hd) γ a
  have e1 : (A.powersetCard d).filter ({u} ⊆ ·) = (A.powersetCard d).filter (u ∈ ·) :=
    filter_congr fun R _ ↦ singleton_subset_iff
  have e2 : (univ : Finset (Finset α)).filter ({u} ⊆ ·) = univ.filter (u ∈ ·) :=
    filter_congr fun S _ ↦ singleton_subset_iff
  rw [e1, e2, card_singleton] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

end Finset
