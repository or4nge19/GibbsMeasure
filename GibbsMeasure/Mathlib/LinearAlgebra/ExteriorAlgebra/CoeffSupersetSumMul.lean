/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffDifferentiable
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin

/-!
# Restricted coefficient sums of products with disjoint generator supports

Let `b` be a basis of `M` indexed by a finite linearly ordered type `I`, and write `x_S` for the
coefficient of `x` at the ordered monomial `b_S` of `Basis.ExteriorAlgebra`. Say that `x` is
supported in `A ⊆ I` if `x_S ≠ 0` implies `S ⊆ A`. For finite sets `P`, `Q` and `γ ≥ 0` consider
the restricted coefficient sum `∑_{U ⊇ P} γ ^ #(U \ Q) ‖x_U‖`.

* `norm_basis_repr_basis_mul_basis_le`: the coefficient of `b_S b_T` at `U` has norm at most `1`
  if `S`, `T` are disjoint with `S ∪ T = U`, and vanishes otherwise;
  `norm_basis_repr_mul_le`: hence `‖(x y)_U‖ ≤ ∑_{S ⊔ T = U} ‖x_S‖ ‖y_T‖`;
* `subset_union_of_basis_repr_mul_ne_zero`, `subset_biUnion_of_basis_repr_list_prod_ofFn_ne_zero`:
  a product of elements supported in `A_i` is supported in `⋃ A_i`;
* `sum_filter_superset_mul_le` (**factorization of the restricted sums**): if `x` and `y` are
  supported in disjoint `A` and `B`, the restricted sum of `x y` over `U ⊇ P` is at most the
  product of the restricted sums of `x` over `S ⊇ P ∩ A` and of `y` over `T ⊇ P ∩ B`;
* `sum_filter_superset_list_prod_ofFn_le`: the same for an ordered product of `n` elements
  supported in pairwise disjoint sets `A_i`, with the product over `i` of the sums over
  `S ⊇ P ∩ A_i`.

## Searches

`ExteriorAlgebra.repr_mul_apply` (the coefficients of a product as a double sum over the
monomials of the factors) and `ExteriorAlgebra.weightedCoeffNorm_mul_le` (the unrestricted sum,
`P = ∅` and `Q = ∅`) are in this library; pinned Mathlib has the sign rules
`ExteriorAlgebra.basis_mul_of_disjoint` and `basis_mul_of_not_disjoint`. Declaration search for a
bound of the coefficients of `b_S b_T`, for the support of a product, and for a restricted
coefficient sum of a product: no hit.
-/

@[expose] public section

open Finset Module

namespace ExteriorAlgebra

variable {𝕜 M I : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [Fintype I] [LinearOrder I]

omit [Fintype I] in
/-- **The coefficients of a product of two basis monomials**: `b_S b_T` is `± b_{S ∪ T}` for
disjoint `S`, `T` and `0` otherwise, so its coefficient at `U` has norm at most `1` when `S` and
`T` are disjoint with `S ∪ T = U`, and is `0` otherwise. -/
theorem norm_basis_repr_basis_mul_basis_le [Finite I] (b : Basis I 𝕜 M) (S T U : Finset I) :
    ‖b.ExteriorAlgebra.repr (b.ExteriorAlgebra S * b.ExteriorAlgebra T) U‖ ≤
      if Disjoint S T ∧ S ∪ T = U then 1 else 0 := by
  by_cases h : Disjoint S T
  · have hmul := basis_mul_of_disjoint b (Set.powersetCard.ofCard (rfl : S.card = S.card))
      (Set.powersetCard.ofCard (rfl : T.card = T.card)) h
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, b.ExteriorAlgebra S * b.ExteriorAlgebra T =
        σ • b.ExteriorAlgebra (S.disjUnion T h) := ⟨_, hmul⟩
    rw [Finset.disjUnion_eq_union] at hσ
    have hn : ‖b.ExteriorAlgebra.repr (b.ExteriorAlgebra S * b.ExteriorAlgebra T) U‖ =
        ‖b.ExteriorAlgebra.repr (b.ExteriorAlgebra (S ∪ T)) U‖ := by
      rw [hσ]
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [one_smul]
      · rw [Units.neg_smul, one_smul, map_neg, Finsupp.neg_apply, norm_neg]
    rw [hn, Basis.repr_self]
    by_cases hU : S ∪ T = U <;> simp [hU, h]
  · have h0 : b.ExteriorAlgebra S * b.ExteriorAlgebra T = 0 :=
      basis_mul_of_not_disjoint b (Set.powersetCard.ofCard (rfl : S.card = S.card))
        (Set.powersetCard.ofCard (rfl : T.card = T.card)) h
    rw [h0]
    simp [h]

/-- **The coefficients of a product**: `‖(x y)_U‖ ≤ ∑_{S, T} ‖x_S‖ ‖y_T‖ [S ∩ T = ∅, S ∪ T = U]`.
-/
theorem norm_basis_repr_mul_le (b : Basis I 𝕜 M) (x y : ExteriorAlgebra 𝕜 M) (U : Finset I) :
    ‖b.ExteriorAlgebra.repr (x * y) U‖ ≤ ∑ S, ∑ T, ‖b.ExteriorAlgebra.repr x S‖ *
      ‖b.ExteriorAlgebra.repr y T‖ * (if Disjoint S T ∧ S ∪ T = U then 1 else 0) := by
  rw [repr_mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun T _ ↦ ?_))
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_basis_repr_basis_mul_basis_le b S T U)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

omit [Fintype I] in
/-- **The support of a product**: if `x` is supported in `A` and `y` in `B`, then `x y` is
supported in `A ∪ B`. -/
theorem subset_union_of_basis_repr_mul_ne_zero [Finite I] (b : Basis I 𝕜 M) {A B : Finset I}
    {x y : ExteriorAlgebra 𝕜 M} (hx : ∀ S, b.ExteriorAlgebra.repr x S ≠ 0 → S ⊆ A)
    (hy : ∀ T, b.ExteriorAlgebra.repr y T ≠ 0 → T ⊆ B) {U : Finset I}
    (hU : b.ExteriorAlgebra.repr (x * y) U ≠ 0) : U ⊆ A ∪ B := by
  have := Fintype.ofFinite I
  by_contra hAB
  refine hU (norm_le_zero_iff.1 ((norm_basis_repr_mul_le b x y U).trans (le_of_eq ?_)))
  refine sum_eq_zero fun S _ ↦ sum_eq_zero fun T _ ↦ ?_
  by_cases hxS : b.ExteriorAlgebra.repr x S = 0
  · rw [hxS, norm_zero, zero_mul, zero_mul]
  by_cases hyT : b.ExteriorAlgebra.repr y T = 0
  · rw [hyT, norm_zero, mul_zero, zero_mul]
  have hne : ¬ (Disjoint S T ∧ S ∪ T = U) := fun h ↦
    hAB (by rw [← h.2]; exact union_subset_union (hx S hxS) (hy T hyT))
  rw [ite_eq_right hne, mul_zero]

omit [Fintype I] in
/-- **The support of an ordered product**: if each `x i` is supported in `A i`, then
`x 0 ⋯ x (n - 1)` is supported in `⋃ᵢ A i`. -/
theorem subset_biUnion_of_basis_repr_list_prod_ofFn_ne_zero [Finite I] (b : Basis I 𝕜 M) :
    ∀ {n : ℕ} (x : Fin n → ExteriorAlgebra 𝕜 M) (A : Fin n → Finset I),
      (∀ i S, b.ExteriorAlgebra.repr (x i) S ≠ 0 → S ⊆ A i) →
      ∀ U, b.ExteriorAlgebra.repr (List.ofFn x).prod U ≠ 0 → U ⊆ univ.biUnion A
  | 0, x, A, _, U, hU => by
    rw [List.ofFn_zero, List.prod_nil, ← basis_empty b, Basis.repr_self,
      Finsupp.single_apply] at hU
    by_cases h : (∅ : Finset I) = U
    · rw [← h]
      exact empty_subset _
    · exact (hU (ite_eq_right h)).elim
  | n + 1, x, A, hx, U, hU => by
    rw [List.ofFn_succ, List.prod_cons] at hU
    refine (subset_union_of_basis_repr_mul_ne_zero b (hx 0)
      (subset_biUnion_of_basis_repr_list_prod_ofFn_ne_zero b (fun i ↦ x i.succ)
        (fun i ↦ A i.succ) fun i ↦ hx i.succ) hU).trans
      (union_subset (subset_biUnion_of_mem A (mem_univ 0)) ?_)
    exact biUnion_subset.2 fun i _ ↦ subset_biUnion_of_mem A (mem_univ i.succ)

/-- **The restricted coefficient sums of a product factorize**: if `x` is supported in `A`, `y`
in `B`, with `A` and `B` disjoint, then for all finite sets `P`, `Q` and `γ ≥ 0`,
`∑_{U ⊇ P} γ ^ #(U \ Q) ‖(x y)_U‖ ≤
(∑_{S ⊇ P ∩ A} γ ^ #(S \ Q) ‖x_S‖) (∑_{T ⊇ P ∩ B} γ ^ #(T \ Q) ‖y_T‖)`. -/
theorem sum_filter_superset_mul_le (b : Basis I 𝕜 M) {γ : ℝ} (hγ : 0 ≤ γ) {A B : Finset I}
    (hAB : Disjoint A B) {x y : ExteriorAlgebra 𝕜 M}
    (hx : ∀ S, b.ExteriorAlgebra.repr x S ≠ 0 → S ⊆ A)
    (hy : ∀ T, b.ExteriorAlgebra.repr y T ≠ 0 → T ⊆ B) (P Q : Finset I) :
    ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) * ‖b.ExteriorAlgebra.repr (x * y) U‖ ≤
      (∑ S ∈ univ.filter (P ∩ A ⊆ ·), γ ^ #(S \ Q) * ‖b.ExteriorAlgebra.repr x S‖) *
        ∑ T ∈ univ.filter (P ∩ B ⊆ ·), γ ^ #(T \ Q) * ‖b.ExteriorAlgebra.repr y T‖ := by
  have hterm : ∀ S T, ‖b.ExteriorAlgebra.repr x S‖ * ‖b.ExteriorAlgebra.repr y T‖ *
      ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) * (if Disjoint S T ∧ S ∪ T = U then 1 else 0) ≤
      (if P ∩ A ⊆ S then γ ^ #(S \ Q) * ‖b.ExteriorAlgebra.repr x S‖ else 0) *
        (if P ∩ B ⊆ T then γ ^ #(T \ Q) * ‖b.ExteriorAlgebra.repr y T‖ else 0) := by
    intro S T
    have hR : 0 ≤ (if P ∩ A ⊆ S then γ ^ #(S \ Q) * ‖b.ExteriorAlgebra.repr x S‖ else 0) *
        (if P ∩ B ⊆ T then γ ^ #(T \ Q) * ‖b.ExteriorAlgebra.repr y T‖ else 0) :=
      mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    by_cases hxS : b.ExteriorAlgebra.repr x S = 0
    · refine le_trans (le_of_eq ?_) hR
      rw [hxS, norm_zero, zero_mul, zero_mul]
    by_cases hyT : b.ExteriorAlgebra.repr y T = 0
    · refine le_trans (le_of_eq ?_) hR
      rw [hyT, norm_zero, mul_zero, zero_mul]
    have hSA := hx S hxS
    have hTB := hy T hyT
    by_cases hD : Disjoint S T ∧ P ⊆ S ∪ T
    · have hsum : ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) *
          (if Disjoint S T ∧ S ∪ T = U then (1 : ℝ) else 0) = γ ^ #((S ∪ T) \ Q) := by
        rw [sum_eq_single_of_mem (S ∪ T) (mem_filter.2 ⟨mem_univ _, hD.2⟩) ?_]
        · rw [ite_eq_left ⟨hD.1, rfl⟩, mul_one]
        · intro U _ hU
          rw [ite_eq_right fun h ↦ hU h.2.symm, mul_zero]
      have hPA : P ∩ A ⊆ S := fun q hq ↦ by
        rcases mem_union.1 (hD.2 (mem_inter.1 hq).1) with h | h
        · exact h
        · exact absurd (hTB h) (disjoint_left.1 hAB (mem_inter.1 hq).2)
      have hPB : P ∩ B ⊆ T := fun q hq ↦ by
        rcases mem_union.1 (hD.2 (mem_inter.1 hq).1) with h | h
        · exact absurd (hSA h) (disjoint_right.1 hAB (mem_inter.1 hq).2)
        · exact h
      have hcard : #((S ∪ T) \ Q) = #(S \ Q) + #(T \ Q) := by
        rw [union_sdiff_distrib]
        exact card_union_of_disjoint (hD.1.mono sdiff_subset sdiff_subset)
      rw [hsum, ite_eq_left hPA, ite_eq_left hPB, hcard, pow_add]
      exact le_of_eq (by ring)
    · have hsum : ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) *
          (if Disjoint S T ∧ S ∪ T = U then (1 : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun U hU ↦ ?_
        have hne : ¬ (Disjoint S T ∧ S ∪ T = U) := fun h ↦
          hD ⟨h.1, by rw [h.2]; exact (mem_filter.1 hU).2⟩
        rw [ite_eq_right hne, mul_zero]
      rw [hsum, mul_zero]
      exact hR
  calc ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) * ‖b.ExteriorAlgebra.repr (x * y) U‖
      ≤ ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) * ∑ S, ∑ T,
          ‖b.ExteriorAlgebra.repr x S‖ * ‖b.ExteriorAlgebra.repr y T‖ *
            (if Disjoint S T ∧ S ∪ T = U then 1 else 0) :=
        sum_le_sum fun U _ ↦ mul_le_mul_of_nonneg_left (norm_basis_repr_mul_le b x y U)
          (pow_nonneg hγ _)
    _ = ∑ S, ∑ T, ‖b.ExteriorAlgebra.repr x S‖ * ‖b.ExteriorAlgebra.repr y T‖ *
          ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) *
            (if Disjoint S T ∧ S ∪ T = U then 1 else 0) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun T _ ↦ sum_congr rfl fun U _ ↦ by ring
    _ ≤ ∑ S, ∑ T, (if P ∩ A ⊆ S then γ ^ #(S \ Q) * ‖b.ExteriorAlgebra.repr x S‖ else 0) *
          (if P ∩ B ⊆ T then γ ^ #(T \ Q) * ‖b.ExteriorAlgebra.repr y T‖ else 0) :=
        sum_le_sum fun S _ ↦ sum_le_sum fun T _ ↦ hterm S T
    _ = _ := by rw [sum_filter, sum_filter, sum_mul_sum]

/-- **The restricted coefficient sums of an ordered product factorize**: if each `x i` is
supported in `A i`, with the `A i` pairwise disjoint, then for all finite sets `P`, `Q` and
`γ ≥ 0`, `∑_{U ⊇ P} γ ^ #(U \ Q) ‖(x 0 ⋯ x (n - 1))_U‖ ≤
∏ᵢ ∑_{S ⊇ P ∩ A i} γ ^ #(S \ Q) ‖(x i)_S‖`. -/
theorem sum_filter_superset_list_prod_ofFn_le (b : Basis I 𝕜 M) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ {n : ℕ} (x : Fin n → ExteriorAlgebra 𝕜 M) (A : Fin n → Finset I),
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      (∀ i S, b.ExteriorAlgebra.repr (x i) S ≠ 0 → S ⊆ A i) → ∀ P Q : Finset I,
      ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) *
          ‖b.ExteriorAlgebra.repr (List.ofFn x).prod U‖ ≤
        ∏ i, ∑ S ∈ univ.filter (P ∩ A i ⊆ ·), γ ^ #(S \ Q) *
          ‖b.ExteriorAlgebra.repr (x i) S‖
  | 0, x, A, _, _, P, Q => by
    rw [List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero, ← basis_empty b, Basis.repr_self]
    calc ∑ U ∈ univ.filter (P ⊆ ·), γ ^ #(U \ Q) * ‖(Finsupp.single ∅ (1 : 𝕜)) U‖
        ≤ ∑ U, (if U = ∅ then 1 else 0 : ℝ) := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun U _ _ ↦
            mul_nonneg (pow_nonneg hγ _) (norm_nonneg _)).trans (sum_le_sum fun U _ ↦ ?_)
          by_cases h : U = ∅
          · subst h
            simp
          · simp [h]
      _ = 1 := by rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  | n + 1, x, A, hA, hx, P, Q => by
    have htail := subset_biUnion_of_basis_repr_list_prod_ofFn_ne_zero b (fun i ↦ x i.succ)
      (fun i ↦ A i.succ) fun i ↦ hx i.succ
    have hdisj : Disjoint (A 0) (univ.biUnion fun i : Fin n ↦ A i.succ) :=
      (disjoint_biUnion_right _ _ _).2 fun i _ ↦ hA (Fin.succ_ne_zero i).symm
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    refine (sum_filter_superset_mul_le b hγ hdisj (hx 0) htail P Q).trans
      (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun S _ ↦
        mul_nonneg (pow_nonneg hγ _) (norm_nonneg _)))
    refine (sum_filter_superset_list_prod_ofFn_le b hγ (fun i ↦ x i.succ) (fun i ↦ A i.succ)
      (fun i j hij ↦ hA ((Fin.succ_injective n).ne hij)) (fun i ↦ hx i.succ)
      (P ∩ univ.biUnion fun i : Fin n ↦ A i.succ) Q).trans (le_of_eq ?_)
    refine prod_congr rfl fun i _ ↦ ?_
    rw [inter_assoc, inter_eq_right.2 (subset_biUnion_of_mem (fun i : Fin n ↦ A i.succ)
      (mem_univ i))]

end ExteriorAlgebra
