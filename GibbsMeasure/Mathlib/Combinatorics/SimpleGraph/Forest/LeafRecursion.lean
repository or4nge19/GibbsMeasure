/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Prod.Lex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The leaf-removal recursion of a tree configuration sum

Let the modes `κ` carry replicas `r : κ → V`, and call `(a, 0)` and `(b, 1)` the generators of
the modes `a`, `b`; `A i` is the set of the generators of the modes of replica `i`. A tree on the
replicas is given by `k` edges `{c l, p l}` in removal order: the children `c l` are distinct and
differ from the root `ρ₀`, and every parent `p l` is the root or a later child. A configuration
assigns to each edge `l` two modes `a l`, `b l`, weighted by a nonnegative kernel `K l (a l) (b l)`
that vanishes unless `{r (a l), r (b l)} = {c l, p l}`; the generators of a configuration at the
replica `i` are `Q ∩ A i`, where `Q` is the set of the `2k` generators `(a l, 0)`, `(b l, 1)`.

* `Finset.sum_powersetCard_sum_sdiff_insert`, `Finset.sum_powersetCard_sum_sdiff_insert_eq_mul`,
  `Finset.sum_filter_powersetCard_sum_sdiff_insert_eq_mul`: adding one element to the `d`-sets of
  `A` counts each `(d + 1)`-set `d + 1` times, and each `(d + 1)`-set through `u₀` `d` times among
  the sets through `u₀`;
* `SimpleGraph.sum_sum_mul_ite_add_ite_le_mul_sum`: **the sum over the labels of one leaf edge**,
  bounded by the row and column sums of the kernel over the leaf's replica;
* `SimpleGraph.sum_prod_mul_ite_prod_le_pow_mul_prod` (**the leaf-removal recursion**): if the
  kernels have row and column sums at most `α` over the child's replica, the sum over the
  configurations with distinct generators of `∏_l K l (a l) (b l)` times
  `∏_{i} f i (Q ∩ A i)` (the root and the children) is at most `α ^ k` times a bound `N` of
  `deg(ρ₀)! ∑_{R ⊆ A ρ₀, |R| = deg ρ₀} f ρ₀ R` times, for every child `i`, a bound `ρ i` of
  `(deg i - 1)! ∑_{R ⊆ A i, |R| = deg i, u ∈ R} f i R`, uniform in the generator `u`.

The vertex functions `f i` and the kernels are arbitrary nonnegative functions, so weights on the
arguments enter through them. That every spanning tree has a removal order is not stated here.

## Searches

Declaration search for sums over `powersetCard` (`sum_powersetCard`, `prod_powersetCard`): only
`Finset.prod_powersetCard` (a function of the size only) and two lemmas internal to the Newton
identities; for a tree recursion with row and column sums (`leaf`, `removal`, `prune`): Mathlib
has the leaves of a tree (`SimpleGraph.IsTree.exists_ne_and_degree_eq_one`), no configuration
sum.
-/

@[expose] public section

open Finset

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- **Adding an element to a set of size `d`**: summing `F (insert u R) u` over the sets `R ⊆ A`
of size `d` and `u ∈ A \ R` is summing `F S u` over the sets `S ⊆ A` of size `d + 1` and
`u ∈ S`. -/
theorem sum_powersetCard_sum_sdiff_insert (A : Finset α) (d : ℕ) (F : Finset α → α → ℝ) :
    ∑ R ∈ A.powersetCard d, ∑ u ∈ A \ R, F (insert u R) u =
      ∑ S ∈ A.powersetCard (d + 1), ∑ u ∈ S, F S u := by
  calc ∑ R ∈ A.powersetCard d, ∑ u ∈ A \ R, F (insert u R) u
      = ∑ u ∈ A, ∑ R ∈ (A.powersetCard d).filter (u ∉ ·), F (insert u R) u :=
        sum_comm' fun R u ↦ by simp only [mem_sdiff, mem_filter]; tauto
    _ = ∑ u ∈ A, ∑ S ∈ (A.powersetCard (d + 1)).filter (u ∈ ·), F S u := by
        refine sum_congr rfl fun u hu ↦ sum_nbij' (fun R ↦ insert u R) (fun S ↦ S.erase u)
          (fun R hR ↦ ?_) (fun S hS ↦ ?_) (fun R hR ↦ ?_) (fun S hS ↦ ?_) fun R _ ↦ rfl
        · rw [mem_filter, mem_powersetCard] at hR ⊢
          exact ⟨⟨insert_subset hu hR.1.1, by rw [card_insert_of_notMem hR.2, hR.1.2]⟩,
            mem_insert_self u R⟩
        · rw [mem_filter, mem_powersetCard] at hS ⊢
          exact ⟨⟨(erase_subset u S).trans hS.1.1, by
            rw [card_erase_of_mem hS.2, hS.1.2, Nat.add_sub_cancel]⟩, notMem_erase u S⟩
        · exact erase_insert (mem_filter.1 hR).2
        · exact insert_erase (mem_filter.1 hS).2
    _ = ∑ S ∈ A.powersetCard (d + 1), ∑ u ∈ S, F S u := by
        refine (sum_comm' fun S u ↦ ?_).symm
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h ↦ ⟨h, h.1.1 h.2⟩, fun h ↦ h.1⟩

/-- **Each set of size `d + 1` arises `d + 1` times**:
`∑_{R ⊆ A, |R| = d} ∑_{u ∈ A \ R} f (insert u R) = (d + 1) ∑_{S ⊆ A, |S| = d + 1} f S`. -/
theorem sum_powersetCard_sum_sdiff_insert_eq_mul (A : Finset α) (d : ℕ) (f : Finset α → ℝ) :
    ∑ R ∈ A.powersetCard d, ∑ u ∈ A \ R, f (insert u R) =
      (d + 1) * ∑ S ∈ A.powersetCard (d + 1), f S := by
  refine (sum_powersetCard_sum_sdiff_insert A d fun S _ ↦ f S).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  simp only [sum_const, (mem_powersetCard.1 hS).2, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- **Each set of size `d + 2` through `u₀` arises `d + 1` times from the sets through `u₀`**:
`∑_{R ⊆ A, |R| = d + 1, u₀ ∈ R} ∑_{u ∈ A \ R} f (insert u R) =
(d + 1) ∑_{S ⊆ A, |S| = d + 2, u₀ ∈ S} f S`. -/
theorem sum_filter_powersetCard_sum_sdiff_insert_eq_mul (A : Finset α) (d : ℕ)
    (f : Finset α → ℝ) (u₀ : α) :
    ∑ R ∈ (A.powersetCard (d + 1)).filter (u₀ ∈ ·), ∑ u ∈ A \ R, f (insert u R) =
      (d + 1) * ∑ S ∈ (A.powersetCard (d + 2)).filter (u₀ ∈ ·), f S := by
  have h := sum_powersetCard_sum_sdiff_insert A (d + 1) fun S u ↦
    if u₀ ∈ S ∧ u ≠ u₀ then f S else 0
  rw [sum_filter, sum_filter, mul_sum]
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun R _ ↦ ?_
    by_cases h0 : u₀ ∈ R
    · rw [ite_eq_left h0]
      exact sum_congr rfl fun u hu ↦ (ite_eq_left ⟨mem_insert_of_mem h0,
        fun h' ↦ (mem_sdiff.1 hu).2 (h' ▸ h0)⟩).symm
    · rw [ite_eq_right h0]
      refine (sum_eq_zero fun u _ ↦ ite_eq_right ?_).symm
      rintro ⟨h1, h2⟩
      rcases mem_insert.1 h1 with h3 | h3
      · exact h2 h3.symm
      · exact h0 h3
  · refine sum_congr rfl fun S hS ↦ ?_
    by_cases h0 : u₀ ∈ S
    · rw [ite_eq_left h0]
      simp only [h0, true_and]
      rw [← sum_filter, sum_const, filter_ne', card_erase_of_mem h0,
        (mem_powersetCard.1 hS).2, (by omega : d + 2 - 1 = d + 1), nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
    · rw [ite_eq_right h0, mul_zero]
      exact sum_eq_zero fun u _ ↦ ite_eq_right fun h' ↦ h0 h'.1

end Finset

namespace SimpleGraph

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq V]

/-- **The sum over the labels of a leaf edge**: for a nonnegative kernel `K₀` whose sums over the
modes of replica `v` are at most `α` in each argument, `g ≤ ρv` on the generators of replica `v`,
`φ ≥ 0` and a set `R` of generators, the sum over `a₀ b₀` of `K₀ a₀ b₀` times
`g (a₀, 0) φ (b₀, 1)` (for `r a₀ = v`, `r b₀ = w`, `(b₀, 1) ∉ R`) plus `g (b₀, 1) φ (a₀, 0)`
(for `r a₀ = w`, `r b₀ = v`, `(a₀, 0) ∉ R`) is at most `α ρv ∑_{u ∈ A w \ R} φ u`. -/
theorem sum_sum_mul_ite_add_ite_le_mul_sum (r : κ → V) {v w : V} {α ρv : ℝ} (hρv : 0 ≤ ρv)
    (K₀ : κ → κ → ℝ) (hK₀ : ∀ a b, 0 ≤ K₀ a b)
    (hrow : ∀ a, ∑ b ∈ univ.filter (fun b ↦ r b = v), K₀ a b ≤ α)
    (hcol : ∀ b, ∑ a ∈ univ.filter (fun a ↦ r a = v), K₀ a b ≤ α) (g φ : κ ×ₗ Fin 2 → ℝ)
    (hg : ∀ u : κ ×ₗ Fin 2, r (ofLex u).1 = v → g u ≤ ρv) (hφ : ∀ u, 0 ≤ φ u)
    (R : Finset (κ ×ₗ Fin 2)) :
    ∑ a₀, ∑ b₀, K₀ a₀ b₀ *
        ((if r a₀ = v ∧ r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R then
            g (toLex (a₀, 0)) * φ (toLex (b₀, 1)) else 0) +
          (if r a₀ = w ∧ r b₀ = v ∧ toLex (a₀, (0 : Fin 2)) ∉ R then
            g (toLex (b₀, 1)) * φ (toLex (a₀, 0)) else 0)) ≤
      α * ρv * ∑ u ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = w) \ R, φ u := by
  have h1 : ∑ a₀, ∑ b₀, K₀ a₀ b₀ * (if r a₀ = v ∧ r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R then
      g (toLex (a₀, 0)) * φ (toLex (b₀, 1)) else 0) ≤
      α * ρv * ∑ b₀, (if r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R then φ (toLex (b₀, 1)) else 0) := by
    calc _ ≤ ∑ a₀, ∑ b₀, (if r a₀ = v then K₀ a₀ b₀ else 0) *
          (if r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R then ρv * φ (toLex (b₀, 1)) else 0) := by
          refine sum_le_sum fun a₀ _ ↦ sum_le_sum fun b₀ _ ↦ ?_
          by_cases hP : r a₀ = v
          · by_cases hQ : r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R
            · have hPQ : r a₀ = v ∧ r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R := ⟨hP, hQ⟩
              rw [ite_eq_left hPQ, ite_eq_left hP, ite_eq_left hQ]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (hg _ (by rwa [ofLex_toLex])) (hφ _)) (hK₀ _ _)
            · have hPQ : ¬ (r a₀ = v ∧ r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R) := fun h ↦ hQ h.2
              simp only [ite_eq_right hPQ, ite_eq_right hQ, mul_zero, le_refl]
          · have hPQ : ¬ (r a₀ = v ∧ r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R) := fun h ↦ hP h.1
            simp only [ite_eq_right hPQ, ite_eq_right hP, mul_zero, zero_mul, le_refl]
      _ = ∑ b₀, (if r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R then ρv * φ (toLex (b₀, 1)) else 0) *
          ∑ a₀ ∈ univ.filter (fun a ↦ r a = v), K₀ a₀ b₀ := by
          rw [sum_comm]
          refine sum_congr rfl fun b₀ _ ↦ ?_
          rw [sum_filter, mul_sum]
          exact sum_congr rfl fun a₀ _ ↦ mul_comm _ _
      _ ≤ ∑ b₀, (if r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R then ρv * φ (toLex (b₀, 1)) else 0) *
          α :=
          sum_le_sum fun b₀ _ ↦ mul_le_mul_of_nonneg_left (hcol b₀)
            (by split_ifs; exacts [mul_nonneg hρv (hφ _), le_rfl])
      _ = α * ρv * ∑ b₀, (if r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R then
          φ (toLex (b₀, 1)) else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun b₀ _ ↦ ?_
          split_ifs <;> ring
  have h2 : ∑ a₀, ∑ b₀, K₀ a₀ b₀ * (if r a₀ = w ∧ r b₀ = v ∧ toLex (a₀, (0 : Fin 2)) ∉ R then
      g (toLex (b₀, 1)) * φ (toLex (a₀, 0)) else 0) ≤
      α * ρv * ∑ a₀, (if r a₀ = w ∧ toLex (a₀, (0 : Fin 2)) ∉ R then φ (toLex (a₀, 0)) else 0) := by
    calc _ ≤ ∑ a₀, ∑ b₀,
          (if r a₀ = w ∧ toLex (a₀, (0 : Fin 2)) ∉ R then ρv * φ (toLex (a₀, 0)) else 0) *
            (if r b₀ = v then K₀ a₀ b₀ else 0) := by
          refine sum_le_sum fun a₀ _ ↦ sum_le_sum fun b₀ _ ↦ ?_
          by_cases hQ : r a₀ = w ∧ toLex (a₀, (0 : Fin 2)) ∉ R
          · by_cases hP : r b₀ = v
            · have hPQ : r a₀ = w ∧ r b₀ = v ∧ toLex (a₀, (0 : Fin 2)) ∉ R := ⟨hQ.1, hP, hQ.2⟩
              rw [ite_eq_left hPQ, ite_eq_left hP, ite_eq_left hQ, mul_comm (ρv * _)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (hg _ (by rwa [ofLex_toLex])) (hφ _)) (hK₀ _ _)
            · have hPQ : ¬ (r a₀ = w ∧ r b₀ = v ∧ toLex (a₀, (0 : Fin 2)) ∉ R) :=
                fun h ↦ hP h.2.1
              simp only [ite_eq_right hPQ, ite_eq_right hP, mul_zero, le_refl]
          · have hPQ : ¬ (r a₀ = w ∧ r b₀ = v ∧ toLex (a₀, (0 : Fin 2)) ∉ R) :=
              fun h ↦ hQ ⟨h.1, h.2.2⟩
            simp only [ite_eq_right hPQ, ite_eq_right hQ, mul_zero, zero_mul, le_refl]
      _ = ∑ a₀, (if r a₀ = w ∧ toLex (a₀, (0 : Fin 2)) ∉ R then ρv * φ (toLex (a₀, 0)) else 0) *
          ∑ b₀ ∈ univ.filter (fun b ↦ r b = v), K₀ a₀ b₀ := by
          refine sum_congr rfl fun a₀ _ ↦ ?_
          rw [sum_filter, mul_sum]
      _ ≤ ∑ a₀, (if r a₀ = w ∧ toLex (a₀, (0 : Fin 2)) ∉ R then ρv * φ (toLex (a₀, 0)) else 0) *
          α :=
          sum_le_sum fun a₀ _ ↦ mul_le_mul_of_nonneg_left (hrow a₀)
            (by split_ifs; exacts [mul_nonneg hρv (hφ _), le_rfl])
      _ = α * ρv * ∑ a₀, (if r a₀ = w ∧ toLex (a₀, (0 : Fin 2)) ∉ R then
          φ (toLex (a₀, 0)) else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun a₀ _ ↦ ?_
          split_ifs <;> ring
  have hsplit : ∑ u ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = w) \ R, φ u =
      ∑ a₀, (if r a₀ = w ∧ toLex (a₀, (0 : Fin 2)) ∉ R then φ (toLex (a₀, 0)) else 0) +
        ∑ b₀, (if r b₀ = w ∧ toLex (b₀, (1 : Fin 2)) ∉ R then φ (toLex (b₀, 1)) else 0) := by
    have hset : (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = w) \ R =
        univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = w ∧ q ∉ R := by
      ext q
      simp only [mem_sdiff, mem_filter, mem_univ, true_and]
    rw [hset, sum_filter, ← sum_add_distrib,
      ← (toLex : κ × Fin 2 ≃ κ ×ₗ Fin 2).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [ofLex_toLex]
    rfl
  rw [hsplit]
  simp only [mul_add, sum_add_distrib]
  linarith [h1, h2]

/-- **The leaf-removal recursion of a tree configuration sum.** The tree is given in removal order
(an order of its edges in which every edge `{c l, p l}` attaches the child `c l` to the root or to
a later child); that every spanning tree has such an order is not stated here. For kernels
`K l ≥ 0` vanishing unless `{r a, r b} = {c l, p l}`, with sums at most `α` over the modes of the
child's replica in each argument, and nonnegative vertex functions `f i` of the generators at `i`:
if `deg(ρ₀)! ∑_{R ⊆ A ρ₀, |R| = deg ρ₀} f ρ₀ R ≤ N` and, for every child `i` and every generator
`u`, `(deg i - 1)! ∑_{R ⊆ A i, |R| = deg i, u ∈ R} f i R ≤ ρ i`, then the sum over the
configurations `a b : Fin k → κ` of `∏_l K l (a l) (b l)` times, for injective `a` and `b`,
`∏_{i ∈ {ρ₀} ∪ c(Fin k)} f i (Q ∩ A i)` is at most `α ^ k N ∏_l ρ (c l)`; here `A i` is the set of
the generators of replica `i`, `Q` the set of the generators `(a l, 0)`, `(b l, 1)` and `deg i` the
number of edges at `i`. -/
theorem sum_prod_mul_ite_prod_le_pow_mul_prod (r : κ → V) {α : ℝ} (hα : 0 ≤ α) (ρ₀ : V)
    (N : ℝ) (ρ : V → ℝ) (hρ0 : ∀ i, 0 ≤ ρ i) :
    ∀ {k : ℕ} (K : Fin k → κ → κ → ℝ) (c p : Fin k → V) (f : V → Finset (κ ×ₗ Fin 2) → ℝ),
      (∀ l a b, 0 ≤ K l a b) → (∀ l a b, K l a b ≠ 0 → s(r a, r b) = s(c l, p l)) →
      (∀ l a, ∑ b ∈ univ.filter (fun b ↦ r b = c l), K l a b ≤ α) →
      (∀ l b, ∑ a ∈ univ.filter (fun a ↦ r a = c l), K l a b ≤ α) →
      Function.Injective c → (∀ l, c l ≠ ρ₀) → (∀ l, p l = ρ₀ ∨ ∃ l', l < l' ∧ p l = c l') →
      (∀ i R, 0 ≤ f i R) →
      ((#(univ.filter fun l ↦ c l = ρ₀ ∨ p l = ρ₀)).factorial : ℝ) *
          ∑ R ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = ρ₀).powersetCard
            #(univ.filter fun l ↦ c l = ρ₀ ∨ p l = ρ₀), f ρ₀ R ≤ N →
      (∀ l u, ((#(univ.filter fun l' ↦ c l' = c l ∨ p l' = c l) - 1).factorial : ℝ) *
          ∑ R ∈ ((univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = c l).powersetCard
            #(univ.filter fun l' ↦ c l' = c l ∨ p l' = c l)).filter (u ∈ ·), f (c l) R ≤
          ρ (c l)) →
      ∑ a : Fin k → κ, ∑ b : Fin k → κ, (∏ l, K l (a l) (b l)) *
          (if Function.Injective a ∧ Function.Injective b then
            ∏ i ∈ insert ρ₀ (univ.image c),
              f i ((univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
                univ.image (fun l ↦ toLex (b l, (1 : Fin 2)))) ∩
                univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) else 0) ≤
        α ^ k * N * ∏ l, ρ (c l) := by
  intro k
  induction k with
  | zero =>
    intro K c p f _ _ _ _ _ _ _ _ hN _
    simpa [Function.injective_of_subsingleton] using hN
  | succ k ih =>
    intro K c p f hK hKs hrow hcol hc hcρ hp hf hN hρ
    have hcv : ∀ m : Fin k, c m.succ ≠ c 0 := fun m h ↦ Fin.succ_ne_zero m (hc h)
    have hpv : ∀ l, p l ≠ c 0 := by
      intro l h
      rcases hp l with h' | ⟨l', hll', h'⟩
      · exact hcρ 0 (h.symm.trans h')
      · have hl' : l' ≠ 0 := by
          rintro rfl
          exact Fin.not_lt_zero l hll'
        exact hl' (hc (h'.symm.trans h))
    have hvw : c 0 ≠ p 0 := (hpv 0).symm
    have hw : p 0 = ρ₀ ∨ ∃ m : Fin k, p 0 = c m.succ := by
      rcases hp 0 with h | ⟨l', hl', h⟩
      · exact Or.inl h
      · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 hl'.ne'
        exact Or.inr ⟨m, h⟩
    have hV : insert ρ₀ (univ.image c) =
        insert (c 0) (insert ρ₀ (univ.image fun m : Fin k ↦ c m.succ)) := by
      ext i
      simp only [mem_insert, mem_image, mem_univ, true_and, Fin.exists_fin_succ, @eq_comm _ _ i]
      tauto
    have hv' : c 0 ∉ insert ρ₀ (univ.image fun m : Fin k ↦ c m.succ) := by
      simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists]
      exact ⟨hcρ 0, fun m h ↦ hcv m h⟩
    have hw' : p 0 ∈ insert ρ₀ (univ.image fun m : Fin k ↦ c m.succ) := by
      rcases hw with h | ⟨m, h⟩
      · rw [h]
        exact mem_insert_self _ _
      · rw [h]
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ m))
    have hcard : ∀ i, #(univ.filter fun l : Fin (k + 1) ↦ c l = i ∨ p l = i) =
        (if c 0 = i ∨ p 0 = i then 1 else 0) +
          #(univ.filter fun m : Fin k ↦ c m.succ = i ∨ p m.succ = i) := fun i ↦ by
      rw [card_filter, card_filter, Fin.sum_univ_succ]
    have hdegv : #(univ.filter fun l : Fin (k + 1) ↦ c l = c 0 ∨ p l = c 0) = 1 := by
      have hz : (univ.filter fun m : Fin k ↦ c m.succ = c 0 ∨ p m.succ = c 0) = ∅ :=
        filter_eq_empty_iff.2 fun m _ h ↦ h.elim (hcv m) (hpv m.succ)
      rw [hcard, ite_eq_left (Or.inl rfl : c 0 = c 0 ∨ p 0 = c 0), hz, card_empty]
    obtain ⟨f', hf'⟩ : ∃ f' : V → Finset (κ ×ₗ Fin 2) → ℝ, f' = Function.update f (p 0)
        fun R ↦ ∑ u ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = p 0) \ R,
          f (p 0) (insert u R) := ⟨_, rfl⟩
    have hf'w : ∀ R, f' (p 0) R =
        ∑ u ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = p 0) \ R, f (p 0) (insert u R) :=
      fun R ↦ by rw [hf', Function.update_self]
    have hf'ne : ∀ i, i ≠ p 0 → f' i = f i := fun i hi ↦ by rw [hf', Function.update_of_ne hi]
    have hf'0 : ∀ i R, 0 ≤ f' i R := by
      intro i R
      by_cases hi : i = p 0
      · rw [hi, hf'w]
        exact sum_nonneg fun u _ ↦ hf _ _
      · rw [hf'ne i hi]
        exact hf i R
    have hN' : ((#(univ.filter fun m : Fin k ↦ c m.succ = ρ₀ ∨ p m.succ = ρ₀)).factorial : ℝ) *
        ∑ R ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = ρ₀).powersetCard
          #(univ.filter fun m : Fin k ↦ c m.succ = ρ₀ ∨ p m.succ = ρ₀), f' ρ₀ R ≤ N := by
      rw [hcard ρ₀] at hN
      set d := #(univ.filter fun m : Fin k ↦ c m.succ = ρ₀ ∨ p m.succ = ρ₀) with hd
      rcases hw with hw0 | ⟨m₀, hm₀⟩
      · rw [ite_eq_left (Or.inr hw0 : c 0 = ρ₀ ∨ p 0 = ρ₀), add_comm 1 d] at hN
        have hfw := hf'w
        rw [hw0] at hfw
        simp_rw [hfw]
        rw [sum_powersetCard_sum_sdiff_insert_eq_mul]
        calc _ = ((d + 1).factorial : ℝ) *
              ∑ S ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = ρ₀).powersetCard (d + 1),
                f ρ₀ S := by
              rw [Nat.factorial_succ]
              push_cast
              ring
          _ ≤ N := hN
      · have hne : ¬ (c 0 = ρ₀ ∨ p 0 = ρ₀) := by
          rintro (h | h)
          · exact hcρ 0 h
          · exact hcρ m₀.succ (hm₀.symm.trans h)
        rw [ite_eq_right hne, zero_add] at hN
        rw [hf'ne ρ₀ fun h ↦ hcρ m₀.succ (hm₀.symm.trans h.symm)]
        exact hN
    have hρ' : ∀ (m : Fin k) (u : κ ×ₗ Fin 2),
        ((#(univ.filter fun m' : Fin k ↦ c m'.succ = c m.succ ∨ p m'.succ = c m.succ) -
            1).factorial : ℝ) *
          ∑ R ∈ ((univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = c m.succ).powersetCard
            #(univ.filter fun m' : Fin k ↦ c m'.succ = c m.succ ∨ p m'.succ = c m.succ)).filter
              (u ∈ ·), f' (c m.succ) R ≤ ρ (c m.succ) := by
      intro m u
      have h0 := hρ m.succ u
      rw [hcard (c m.succ)] at h0
      by_cases hmw : c m.succ = p 0
      · rw [ite_eq_left (Or.inr hmw.symm : c 0 = c m.succ ∨ p 0 = c m.succ)] at h0
        obtain ⟨d, hd⟩ : ∃ d, #(univ.filter fun m' : Fin k ↦
            c m'.succ = c m.succ ∨ p m'.succ = c m.succ) = d + 1 :=
          ⟨_, (Nat.sub_add_cancel (card_pos.2 ⟨m, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩⟩)).symm⟩
        rw [hd] at h0 ⊢
        have hfw := hf'w
        rw [← hmw] at hfw
        simp_rw [hfw]
        rw [sum_filter_powersetCard_sum_sdiff_insert_eq_mul]
        have e1 : 1 + (d + 1) - 1 = d + 1 := by omega
        have e2 : 1 + (d + 1) = d + 2 := by omega
        rw [e1, e2] at h0
        calc _ = ((d + 1).factorial : ℝ) *
              ∑ S ∈ ((univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = c m.succ).powersetCard
                (d + 2)).filter (u ∈ ·), f (c m.succ) S := by
              rw [Nat.add_sub_cancel, Nat.factorial_succ]
              push_cast
              ring
          _ ≤ ρ (c m.succ) := h0
      · have hne : ¬ (c 0 = c m.succ ∨ p 0 = c m.succ) := by
          rintro (h | h)
          · exact Fin.succ_ne_zero m (hc h).symm
          · exact hmw h.symm
        rw [ite_eq_right hne, zero_add] at h0
        rw [hf'ne _ hmw]
        exact h0
    have hp' : ∀ m : Fin k, p m.succ = ρ₀ ∨ ∃ m', m < m' ∧ p m.succ = c m'.succ := by
      intro m
      rcases hp m.succ with h | ⟨l', hl', h⟩
      · exact Or.inl h
      · have hl0 : l' ≠ 0 := by
          rintro rfl
          exact Fin.not_lt_zero _ hl'
        obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.2 hl0
        exact Or.inr ⟨m', Fin.succ_lt_succ_iff.1 hl', h⟩
    have hIH := ih (fun m ↦ K m.succ) (fun m ↦ c m.succ) (fun m ↦ p m.succ) f'
      (fun m ↦ hK m.succ) (fun m ↦ hKs m.succ) (fun m ↦ hrow m.succ) (fun m ↦ hcol m.succ)
      (hc.comp (Fin.succ_injective k)) (fun m ↦ hcρ m.succ) hp' hf'0 hN' hρ'
    have hg : ∀ u : κ ×ₗ Fin 2, r (ofLex u).1 = c 0 → f (c 0) {u} ≤ ρ (c 0) := by
      intro u hu
      have h0 := hρ 0 u
      rw [hdegv, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul] at h0
      have hfilt : ((univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = c 0).powersetCard 1).filter
          (u ∈ ·) = {{u}} := by
        ext R
        simp only [mem_filter, mem_powersetCard, mem_singleton, card_eq_one]
        constructor
        · rintro ⟨⟨-, x, rfl⟩, hx⟩
          rw [mem_singleton.1 hx]
        · rintro rfl
          exact ⟨⟨singleton_subset_iff.2 (mem_filter.2 ⟨mem_univ _, hu⟩), u, rfl⟩,
            mem_singleton_self u⟩
      rwa [hfilt, sum_singleton] at h0
    have hA : ∀ (x : κ) (j : Fin 2) (i : V), toLex (x, j) ∈
        (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) ↔ r x = i := fun x j i ↦ by
      simp only [mem_filter, mem_univ, true_and, ofLex_toLex]
    have hstep : ∀ a' b' : Fin k → κ,
        ∑ a₀, ∑ b₀, (∏ l, K l ((Fin.cons a₀ a' : Fin (k + 1) → κ) l)
            ((Fin.cons b₀ b' : Fin (k + 1) → κ) l)) *
          (if Function.Injective (Fin.cons a₀ a' : Fin (k + 1) → κ) ∧
              Function.Injective (Fin.cons b₀ b' : Fin (k + 1) → κ) then
            ∏ i ∈ insert ρ₀ (univ.image c),
              f i ((univ.image (fun l ↦ toLex ((Fin.cons a₀ a' : Fin (k + 1) → κ) l,
                  (0 : Fin 2))) ∪
                univ.image (fun l ↦ toLex ((Fin.cons b₀ b' : Fin (k + 1) → κ) l, (1 : Fin 2)))) ∩
                univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) else 0) ≤
        α * ρ (c 0) * ((∏ m, K m.succ (a' m) (b' m)) *
          (if Function.Injective a' ∧ Function.Injective b' then
            ∏ i ∈ insert ρ₀ (univ.image fun m : Fin k ↦ c m.succ),
              f' i ((univ.image (fun m ↦ toLex (a' m, (0 : Fin 2))) ∪
                univ.image (fun m ↦ toLex (b' m, (1 : Fin 2)))) ∩
                univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) else 0)) := by
      intro a' b'
      have hP'0 : 0 ≤ ∏ m, K m.succ (a' m) (b' m) := prod_nonneg fun m _ ↦ hK _ _ _
      by_cases hinj : Function.Injective a' ∧ Function.Injective b'
      swap
      · have hz : ∀ a₀ b₀, ¬ (Function.Injective (Fin.cons a₀ a' : Fin (k + 1) → κ) ∧
            Function.Injective (Fin.cons b₀ b' : Fin (k + 1) → κ)) := fun a₀ b₀ h ↦
          hinj ⟨(Fin.cons_injective_iff.1 h.1).2, (Fin.cons_injective_iff.1 h.2).2⟩
        simp only [hz, hinj, ↓reduceIte, mul_zero, sum_const_zero, le_refl]
      by_cases hP0 : ∏ m, K m.succ (a' m) (b' m) = 0
      · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hP0, mul_zero, zero_mul,
          sum_const_zero, le_refl]
      have hKm : ∀ m, K m.succ (a' m) (b' m) ≠ 0 := fun m ↦ prod_ne_zero_iff.1 hP0 m (mem_univ m)
      have hmem : ∀ m, (r (a' m) = c m.succ ∨ r (a' m) = p m.succ) ∧
          (r (b' m) = c m.succ ∨ r (b' m) = p m.succ) := by
        intro m
        have h := hKs m.succ (a' m) (b' m) (hKm m)
        refine ⟨Sym2.mem_iff.1 ?_, Sym2.mem_iff.1 ?_⟩
        · rw [← h]
          exact Sym2.mem_mk_left _ _
        · rw [← h]
          exact Sym2.mem_mk_right _ _
      have hav : ∀ m, r (a' m) ≠ c 0 := fun m h ↦
        (hmem m).1.elim (fun h' ↦ hcv m (h'.symm.trans h)) fun h' ↦ hpv m.succ (h'.symm.trans h)
      have hbv : ∀ m, r (b' m) ≠ c 0 := fun m h ↦
        (hmem m).2.elim (fun h' ↦ hcv m (h'.symm.trans h)) fun h' ↦ hpv m.succ (h'.symm.trans h)
      obtain ⟨Q', hQ'⟩ : ∃ Q : Finset (κ ×ₗ Fin 2),
          Q = univ.image (fun m ↦ toLex (a' m, (0 : Fin 2))) ∪
            univ.image (fun m ↦ toLex (b' m, (1 : Fin 2))) := ⟨_, rfl⟩
      obtain ⟨R'w, hR'w⟩ : ∃ R : Finset (κ ×ₗ Fin 2),
          R = Q' ∩ univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = p 0 := ⟨_, rfl⟩
      obtain ⟨Rest, hRest⟩ : ∃ X : ℝ,
          X = ∏ i ∈ (insert ρ₀ (univ.image fun m : Fin k ↦ c m.succ)).erase (p 0),
            f i (Q' ∩ univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) := ⟨_, rfl⟩
      have hRest0 : 0 ≤ Rest := by
        rw [hRest]
        exact prod_nonneg fun i _ ↦ hf _ _
      have hQv : ∀ q ∈ Q', r (ofLex q).1 ≠ c 0 := by
        intro q hq
        rw [hQ'] at hq
        rcases mem_union.1 hq with h | h
        · obtain ⟨m, -, rfl⟩ := mem_image.1 h
          simpa only [ofLex_toLex] using hav m
        · obtain ⟨m, -, rfl⟩ := mem_image.1 h
          simpa only [ofLex_toLex] using hbv m
      have hQv0 : Q' ∩ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = c 0) = ∅ :=
        eq_empty_of_forall_notMem fun q hq ↦
          hQv q (mem_inter.1 hq).1 (mem_filter.1 (mem_inter.1 hq).2).2
      have hQcons : ∀ a₀ b₀,
          univ.image (fun l ↦ toLex ((Fin.cons a₀ a' : Fin (k + 1) → κ) l, (0 : Fin 2))) ∪
            univ.image (fun l ↦ toLex ((Fin.cons b₀ b' : Fin (k + 1) → κ) l, (1 : Fin 2))) =
          insert (toLex (a₀, (0 : Fin 2))) (insert (toLex (b₀, (1 : Fin 2))) Q') := by
        intro a₀ b₀
        ext q
        simp only [hQ', mem_union, mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ, @eq_comm _ _ q]
        tauto
      have hterm : ∀ a₀ b₀,
          (K 0 a₀ b₀ * ∏ m, K m.succ (a' m) (b' m)) *
            (if Function.Injective (Fin.cons a₀ a' : Fin (k + 1) → κ) ∧
                Function.Injective (Fin.cons b₀ b' : Fin (k + 1) → κ) then
              ∏ i ∈ insert ρ₀ (univ.image c), f i (insert (toLex (a₀, (0 : Fin 2)))
                (insert (toLex (b₀, (1 : Fin 2))) Q') ∩
                univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) else 0) ≤
          K 0 a₀ b₀ * ((if r a₀ = c 0 ∧ r b₀ = p 0 ∧ toLex (b₀, (1 : Fin 2)) ∉ R'w then
                f (c 0) {toLex (a₀, 0)} * f (p 0) (insert (toLex (b₀, 1)) R'w) else 0) +
              (if r a₀ = p 0 ∧ r b₀ = c 0 ∧ toLex (a₀, (0 : Fin 2)) ∉ R'w then
                f (c 0) {toLex (b₀, 1)} * f (p 0) (insert (toLex (a₀, 0)) R'w) else 0)) *
            ((∏ m, K m.succ (a' m) (b' m)) * Rest) := by
        intro a₀ b₀
        by_cases hK0 : K 0 a₀ b₀ = 0
        · simp only [hK0, zero_mul, le_refl]
        rcases Sym2.eq_iff.1 (hKs 0 a₀ b₀ hK0) with ⟨ha₀, hb₀⟩ | ⟨ha₀, hb₀⟩
        · have hT2 : ¬ (r a₀ = p 0 ∧ r b₀ = c 0 ∧ toLex (a₀, (0 : Fin 2)) ∉ R'w) :=
            fun h ↦ hvw (ha₀.symm.trans h.1)
          rw [ite_eq_right hT2, add_zero]
          have hbr : b₀ ∈ Set.range b' ↔ toLex (b₀, (1 : Fin 2)) ∈ R'w := by
            rw [hR'w, hQ']
            constructor
            · rintro ⟨m, rfl⟩
              exact mem_inter.2 ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ m)),
                (hA _ _ _).2 hb₀⟩
            · intro h
              rcases mem_union.1 (mem_inter.1 h).1 with h' | h'
              · obtain ⟨m, -, hm⟩ := mem_image.1 h'
                have := congrArg (fun q : κ ×ₗ Fin 2 ↦ (ofLex q).2) hm
                simp at this
              · obtain ⟨m, -, hm⟩ := mem_image.1 h'
                exact ⟨m, by simpa using congrArg (fun q : κ ×ₗ Fin 2 ↦ (ofLex q).1) hm⟩
          have har : a₀ ∉ Set.range a' := by
            rintro ⟨m, hm⟩
            exact hav m (by rw [hm]; exact ha₀)
          by_cases hb : toLex (b₀, (1 : Fin 2)) ∈ R'w
          · have hn : ¬ (Function.Injective (Fin.cons a₀ a' : Fin (k + 1) → κ) ∧
                Function.Injective (Fin.cons b₀ b' : Fin (k + 1) → κ)) :=
              fun h ↦ (Fin.cons_injective_iff.1 h.2).1 (hbr.2 hb)
            have hT1 : ¬ (r a₀ = c 0 ∧ r b₀ = p 0 ∧ toLex (b₀, (1 : Fin 2)) ∉ R'w) :=
              fun h ↦ h.2.2 hb
            simp only [ite_eq_right hn, ite_eq_right hT1, mul_zero, zero_mul, le_refl]
          · have hy : Function.Injective (Fin.cons a₀ a' : Fin (k + 1) → κ) ∧
                Function.Injective (Fin.cons b₀ b' : Fin (k + 1) → κ) :=
              ⟨Fin.cons_injective_iff.2 ⟨har, hinj.1⟩,
                Fin.cons_injective_iff.2 ⟨fun h ↦ hb (hbr.1 h), hinj.2⟩⟩
            have hT1 : r a₀ = c 0 ∧ r b₀ = p 0 ∧ toLex (b₀, (1 : Fin 2)) ∉ R'w := ⟨ha₀, hb₀, hb⟩
            rw [ite_eq_left hy, ite_eq_left hT1, hV, prod_insert hv', ← mul_prod_erase _ _ hw']
            have e0 : insert (toLex (a₀, (0 : Fin 2))) (insert (toLex (b₀, (1 : Fin 2))) Q') ∩
                (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = c 0) = {toLex (a₀, 0)} := by
              rw [insert_inter_of_mem ((hA _ _ _).2 ha₀),
                insert_inter_of_notMem fun h ↦ hvw (hb₀.symm.trans ((hA _ _ _).1 h)).symm, hQv0,
                insert_empty]
            have ew : insert (toLex (a₀, (0 : Fin 2))) (insert (toLex (b₀, (1 : Fin 2))) Q') ∩
                (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = p 0) =
                insert (toLex (b₀, 1)) R'w := by
              rw [insert_inter_of_notMem fun h ↦ hvw (ha₀.symm.trans ((hA _ _ _).1 h)),
                insert_inter_of_mem ((hA _ _ _).2 hb₀), hR'w]
            have erest : ∏ i ∈ (insert ρ₀ (univ.image fun m : Fin k ↦ c m.succ)).erase (p 0),
                f i (insert (toLex (a₀, (0 : Fin 2))) (insert (toLex (b₀, (1 : Fin 2))) Q') ∩
                  univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) = Rest := by
              rw [hRest]
              refine prod_congr rfl fun i hi ↦ ?_
              have hi1 : i ≠ p 0 := ne_of_mem_erase hi
              have hi2 : i ≠ c 0 := fun h ↦ hv' (h ▸ mem_of_mem_erase hi)
              rw [insert_inter_of_notMem fun h ↦ hi2 (((hA _ _ _).1 h).symm.trans ha₀),
                insert_inter_of_notMem fun h ↦ hi1 (((hA _ _ _).1 h).symm.trans hb₀)]
            rw [e0, ew, erest]
            exact le_of_eq (by ring)
        · have hT1 : ¬ (r a₀ = c 0 ∧ r b₀ = p 0 ∧ toLex (b₀, (1 : Fin 2)) ∉ R'w) :=
            fun h ↦ hvw (h.1.symm.trans ha₀)
          rw [ite_eq_right hT1, zero_add]
          have har : a₀ ∈ Set.range a' ↔ toLex (a₀, (0 : Fin 2)) ∈ R'w := by
            rw [hR'w, hQ']
            constructor
            · rintro ⟨m, rfl⟩
              exact mem_inter.2 ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ m)),
                (hA _ _ _).2 ha₀⟩
            · intro h
              rcases mem_union.1 (mem_inter.1 h).1 with h' | h'
              · obtain ⟨m, -, hm⟩ := mem_image.1 h'
                exact ⟨m, by simpa using congrArg (fun q : κ ×ₗ Fin 2 ↦ (ofLex q).1) hm⟩
              · obtain ⟨m, -, hm⟩ := mem_image.1 h'
                have := congrArg (fun q : κ ×ₗ Fin 2 ↦ (ofLex q).2) hm
                simp at this
          have hbr : b₀ ∉ Set.range b' := by
            rintro ⟨m, hm⟩
            exact hbv m (by rw [hm]; exact hb₀)
          by_cases ha : toLex (a₀, (0 : Fin 2)) ∈ R'w
          · have hn : ¬ (Function.Injective (Fin.cons a₀ a' : Fin (k + 1) → κ) ∧
                Function.Injective (Fin.cons b₀ b' : Fin (k + 1) → κ)) :=
              fun h ↦ (Fin.cons_injective_iff.1 h.1).1 (har.2 ha)
            have hT2 : ¬ (r a₀ = p 0 ∧ r b₀ = c 0 ∧ toLex (a₀, (0 : Fin 2)) ∉ R'w) :=
              fun h ↦ h.2.2 ha
            simp only [ite_eq_right hn, ite_eq_right hT2, mul_zero, zero_mul, le_refl]
          · have hy : Function.Injective (Fin.cons a₀ a' : Fin (k + 1) → κ) ∧
                Function.Injective (Fin.cons b₀ b' : Fin (k + 1) → κ) :=
              ⟨Fin.cons_injective_iff.2 ⟨fun h ↦ ha (har.1 h), hinj.1⟩,
                Fin.cons_injective_iff.2 ⟨hbr, hinj.2⟩⟩
            have hT2 : r a₀ = p 0 ∧ r b₀ = c 0 ∧ toLex (a₀, (0 : Fin 2)) ∉ R'w := ⟨ha₀, hb₀, ha⟩
            rw [ite_eq_left hy, ite_eq_left hT2, hV, prod_insert hv', ← mul_prod_erase _ _ hw']
            have e0 : insert (toLex (a₀, (0 : Fin 2))) (insert (toLex (b₀, (1 : Fin 2))) Q') ∩
                (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = c 0) = {toLex (b₀, 1)} := by
              rw [insert_inter_of_notMem fun h ↦ hvw (((hA _ _ _).1 h).symm.trans ha₀),
                insert_inter_of_mem ((hA _ _ _).2 hb₀), hQv0, insert_empty]
            have ew : insert (toLex (a₀, (0 : Fin 2))) (insert (toLex (b₀, (1 : Fin 2))) Q') ∩
                (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = p 0) =
                insert (toLex (a₀, 0)) R'w := by
              rw [insert_inter_of_mem ((hA _ _ _).2 ha₀),
                insert_inter_of_notMem fun h ↦ hvw (hb₀.symm.trans ((hA _ _ _).1 h)), hR'w]
            have erest : ∏ i ∈ (insert ρ₀ (univ.image fun m : Fin k ↦ c m.succ)).erase (p 0),
                f i (insert (toLex (a₀, (0 : Fin 2))) (insert (toLex (b₀, (1 : Fin 2))) Q') ∩
                  univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) = Rest := by
              rw [hRest]
              refine prod_congr rfl fun i hi ↦ ?_
              have hi1 : i ≠ p 0 := ne_of_mem_erase hi
              have hi2 : i ≠ c 0 := fun h ↦ hv' (h ▸ mem_of_mem_erase hi)
              rw [insert_inter_of_notMem fun h ↦ hi1 (((hA _ _ _).1 h).symm.trans ha₀),
                insert_inter_of_notMem fun h ↦ hi2 (((hA _ _ _).1 h).symm.trans hb₀)]
            rw [e0, ew, erest]
            exact le_of_eq (by ring)
      have hT' : ∏ i ∈ insert ρ₀ (univ.image fun m : Fin k ↦ c m.succ),
          f' i (Q' ∩ univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = i) =
          (∑ u ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = p 0) \ R'w,
            f (p 0) (insert u R'w)) * Rest := by
        rw [← mul_prod_erase _ _ hw', hf'w, ← hR'w, hRest]
        congr 1
        exact prod_congr rfl fun i hi ↦ by rw [hf'ne i (ne_of_mem_erase hi)]
      rw [← hQ', ite_eq_left hinj, hT']
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hQcons]
      refine (sum_le_sum fun a₀ _ ↦ sum_le_sum fun b₀ _ ↦ hterm a₀ b₀).trans ?_
      simp only [← sum_mul]
      calc _ ≤ (α * ρ (c 0) * ∑ u ∈ (univ.filter fun q : κ ×ₗ Fin 2 ↦ r (ofLex q).1 = p 0) \ R'w,
              f (p 0) (insert u R'w)) * ((∏ m, K m.succ (a' m) (b' m)) * Rest) :=
            mul_le_mul_of_nonneg_right (sum_sum_mul_ite_add_ite_le_mul_sum r (hρ0 _) (K 0) (hK 0)
              (hrow 0) (hcol 0) (fun u ↦ f (c 0) {u}) (fun u ↦ f (p 0) (insert u R'w)) hg
              (fun u ↦ hf _ _) R'w) (mul_nonneg hP'0 hRest0)
        _ = _ := by ring
    have hsplit : ∀ G : (Fin (k + 1) → κ) → ℝ,
        ∑ a, G a = ∑ a₀, ∑ a' : Fin k → κ, G (Fin.cons a₀ a') :=
      fun G ↦ ((Fin.consEquiv fun _ ↦ κ).sum_comp G).symm.trans (Fintype.sum_prod_type _)
    have hsplit2 : ∀ G : (Fin (k + 1) → κ) → (Fin (k + 1) → κ) → ℝ, ∑ a, ∑ b, G a b =
        ∑ a' : Fin k → κ, ∑ b' : Fin k → κ, ∑ a₀, ∑ b₀, G (Fin.cons a₀ a') (Fin.cons b₀ b') := by
      intro G
      calc ∑ a, ∑ b, G a b = ∑ a₀, ∑ a' : Fin k → κ, ∑ b₀, ∑ b' : Fin k → κ,
            G (Fin.cons a₀ a') (Fin.cons b₀ b') := by simp only [hsplit]
        _ = ∑ a' : Fin k → κ, ∑ a₀, ∑ b₀, ∑ b' : Fin k → κ,
            G (Fin.cons a₀ a') (Fin.cons b₀ b') := sum_comm
        _ = ∑ a' : Fin k → κ, ∑ b' : Fin k → κ, ∑ a₀, ∑ b₀,
            G (Fin.cons a₀ a') (Fin.cons b₀ b') :=
            sum_congr rfl fun a' _ ↦ (sum_congr rfl fun a₀ _ ↦ sum_comm).trans sum_comm
    rw [hsplit2]
    refine (sum_le_sum fun a' _ ↦ sum_le_sum fun b' _ ↦ hstep a' b').trans ?_
    simp only [← mul_sum]
    calc _ ≤ α * ρ (c 0) * (α ^ k * N * ∏ m : Fin k, ρ (c m.succ)) :=
          mul_le_mul_of_nonneg_left hIH (mul_nonneg hα (hρ0 _))
      _ = α ^ (k + 1) * N * ∏ l, ρ (c l) := by
          rw [Fin.prod_univ_succ]
          ring

end SimpleGraph
