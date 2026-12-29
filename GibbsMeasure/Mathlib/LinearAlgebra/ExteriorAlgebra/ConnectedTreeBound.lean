/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeRestrictBound
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZeroMono
public import GibbsMeasure.Mathlib.Algebra.BigOperators.PowersetCardSuperset
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.RemovalOrder
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.LeafRecursion
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.DegreeSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The tree bound of the connected tree functional at unit weights

For a covariance `G` on the generators of one copy with `‖G‖ ≤ γ²` (`L²` operator norm) and row
and column sums `∑_y ‖G x y‖ ≤ α`, the connected tree functional `T_n(F_1, …, F_n)`
(`connectedTree`) of `n ≥ 2` elements satisfies, for every root `ρ₀`,
`|T_n| ≤ (n - 2)! α^{n-1} N(F_{ρ₀}) ∏_{i ≠ ρ₀} ρ(F_i)`, with the coefficient norms
`N(F) = ∑_S #S (1 + γ)^{#S - 1} ‖F_S‖` and `ρ(F) = ∑_{p ≥ 1} (1 + γ)^{p - 1} M p`, where `M p`
bounds `∑_{S ∋ u, #S = p} ‖F_S‖` for every generator `u` (`norm_connectedTree_le`). The weights
on the arguments are one; the coefficients are those of the ordered monomials.

The proof runs over the spanning trees: a removal order of each tree from `ρ₀`
(`exists_equiv_removalOrder_of_mem_treesOn`), the residual Gram bound at the restricted forest
point, the factorization of the coefficient sums of the copies, the leaf recursion
(`sum_prod_mul_ite_prod_le_pow_mul_prod`), the degree counts of the vertices
(`factorial_mul_sum_powersetCard_sum_filter_superset_eq_sum_map`,
`factorial_mul_sum_filter_mem_powersetCard_sum_filter_superset_le`), the tree sum with Cayley's
count of the trees with given degrees (`norm_sum_treesOn_le`) and the binomial degree sums
(`sum_Icc_descFactorial_div_factorial_mul_pow_le`). See A. Abdesselam and V. Rivasseau, *Trees,
forests and jungles: a botanical garden for cluster expansions*, in *Constructive Physics*,
Lecture Notes in Physics 446, Springer, 1995, for the forest formula and its tree bounds.

## Main results

* `ExteriorAlgebra.norm_replicaExpectation_copies_le_pow_mul_prod`: the bound of one tree term at
  one interpolation point, `α^{#T} ∏_v c_v(deg_T v)`;
* `ExteriorAlgebra.norm_connectedTree_le_pow_mul_factorial_mul_prod`: the tree sum,
  `α^{n-1} (n - 2)! ∏_v ∑_{k=1}^{n-1} c_v(k) / (k - 1)!`;
* `ExteriorAlgebra.norm_connectedTree_le` (**the tree bound at unit weights**).
-/

@[expose] public section

open Finset SimpleGraph MeasureTheory

namespace Finset

/-- **The binomial degree sum**: for `p ≥ 1` and `γ ≥ 0`,
`∑_{k=1}^N (p - 1)_{k-1} / (k - 1)! γ^{p-k} ≤ (1 + γ)^{p-1}`, with the falling factorial
`(m)_j = m! / (m - j)!`. -/
theorem sum_Icc_descFactorial_div_factorial_mul_pow_le {γ : ℝ} (hγ : 0 ≤ γ) {p : ℕ}
    (hp : 1 ≤ p) (N : ℕ) :
    ∑ k ∈ Icc 1 N, ((p - 1).descFactorial (k - 1) : ℝ) / (k - 1).factorial * γ ^ (p - k) ≤
      (1 + γ) ^ (p - 1) := by
  have hterm : ∀ k, ((p - 1).descFactorial (k - 1) : ℝ) / (k - 1).factorial * γ ^ (p - k) =
      ((p - 1).choose (k - 1) : ℝ) * γ ^ (p - k) := by
    intro k
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  simp only [hterm]
  calc ∑ k ∈ Icc 1 N, ((p - 1).choose (k - 1) : ℝ) * γ ^ (p - k)
      = ∑ k ∈ (Icc 1 N).filter (· ≤ p), ((p - 1).choose (k - 1) : ℝ) * γ ^ (p - k) := by
        refine (sum_filter_of_ne fun k hk h ↦ ?_).symm
        by_contra hkp
        refine h ?_
        rw [Nat.choose_eq_zero_of_lt (by have := (mem_Icc.1 hk).1; omega), Nat.cast_zero,
          zero_mul]
    _ ≤ ∑ k ∈ Icc 1 p, ((p - 1).choose (k - 1) : ℝ) * γ ^ (p - k) := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
          fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ _)
        rw [mem_filter, mem_Icc] at hk
        exact mem_Icc.2 ⟨hk.1.1, hk.2⟩
    _ = (1 + γ) ^ (p - 1) := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_pow,
          show q + 1 + 1 - 1 = q + 1 by omega, show q + 1 - 1 = q by omega]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [show 1 + j - 1 = j by omega, show q + 1 - (1 + j) = q - j by omega, one_pow,
          one_mul, mul_comm]

/-- **The root degree sums**: for `b ≥ 0` and `γ ≥ 0`,
`∑_{k=1}^N (∑_S (#S)_k γ^{#S-k} b S) / (k - 1)! ≤ ∑_S #S (1 + γ)^{#S - 1} b S`. -/
theorem sum_Icc_sum_descFactorial_mul_div_factorial_le {I : Type*} [Fintype I] {γ : ℝ}
    (hγ : 0 ≤ γ) (b : Finset I → ℝ) (hb : ∀ S, 0 ≤ b S) (N : ℕ) :
    ∑ k ∈ Icc 1 N, (∑ S, ((#S).descFactorial k : ℝ) * (γ ^ (#S - k) * b S)) /
        (k - 1).factorial ≤
      ∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) * b S := by
  calc ∑ k ∈ Icc 1 N, (∑ S, ((#S).descFactorial k : ℝ) * (γ ^ (#S - k) * b S)) /
        (k - 1).factorial
      = ∑ S, b S * ∑ k ∈ Icc 1 N, ((#S).descFactorial k : ℝ) / (k - 1).factorial *
          γ ^ (#S - k) := by
        simp_rw [sum_div, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun S _ ↦ sum_congr rfl fun k _ ↦ ?_
        ring
    _ ≤ ∑ S, b S * ((#S : ℝ) * (1 + γ) ^ (#S - 1)) := by
        refine sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_ (hb S)
        rcases Nat.eq_zero_or_pos #S with h0 | hpos
        · rw [h0, Nat.cast_zero, zero_mul]
          refine le_of_eq (sum_eq_zero fun k hk ↦ ?_)
          rw [Nat.descFactorial_eq_zero_iff_lt.2 (by have := (mem_Icc.1 hk).1; omega),
            Nat.cast_zero, zero_div, zero_mul]
        · obtain ⟨m, hm⟩ : ∃ m, #S = m + 1 := ⟨#S - 1, by omega⟩
          rw [hm]
          calc ∑ k ∈ Icc 1 N, ((m + 1).descFactorial k : ℝ) / (k - 1).factorial *
                γ ^ (m + 1 - k)
              = ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Icc 1 N, ((m + 1 - 1).descFactorial (k - 1) : ℝ) /
                  (k - 1).factorial * γ ^ (m + 1 - k) := by
                rw [mul_sum]
                refine sum_congr rfl fun k hk ↦ ?_
                obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (mem_Icc.1 hk).1; omega⟩
                rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.add_sub_cancel,
                  Nat.add_sub_cancel]
                ring
            _ ≤ ((m + 1 : ℕ) : ℝ) * (1 + γ) ^ (m + 1 - 1) :=
                mul_le_mul_of_nonneg_left
                  (sum_Icc_descFactorial_div_factorial_mul_pow_le hγ (by omega) N)
                  (Nat.cast_nonneg _)
    _ = ∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) * b S := sum_congr rfl fun S _ ↦ by ring

/-- **The rooted degree sums**: for `m ≥ 0` and `γ ≥ 0`,
`∑_{k=1}^N (∑_{q=1}^K (q - 1)_{k-1} γ^{q-k} m q) / (k - 1)! ≤ ∑_{q=1}^K (1 + γ)^{q-1} m q`. -/
theorem sum_Icc_sum_Icc_descFactorial_mul_div_factorial_le {γ : ℝ} (hγ : 0 ≤ γ) (K : ℕ)
    (m : ℕ → ℝ) (hm : ∀ q, 0 ≤ m q) (N : ℕ) :
    ∑ k ∈ Icc 1 N, (∑ q ∈ Icc 1 K, ((q - 1).descFactorial (k - 1) : ℝ) * (γ ^ (q - k) * m q)) /
        (k - 1).factorial ≤
      ∑ q ∈ Icc 1 K, (1 + γ) ^ (q - 1) * m q := by
  calc ∑ k ∈ Icc 1 N, (∑ q ∈ Icc 1 K, ((q - 1).descFactorial (k - 1) : ℝ) *
        (γ ^ (q - k) * m q)) / (k - 1).factorial
      = ∑ q ∈ Icc 1 K, m q * ∑ k ∈ Icc 1 N, ((q - 1).descFactorial (k - 1) : ℝ) /
          (k - 1).factorial * γ ^ (q - k) := by
        simp_rw [sum_div, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun q _ ↦ sum_congr rfl fun k _ ↦ ?_
        ring
    _ ≤ ∑ q ∈ Icc 1 K, m q * (1 + γ) ^ (q - 1) :=
        sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
          (sum_Icc_descFactorial_div_factorial_mul_pow_le hγ (mem_Icc.1 hq).1 N) (hm q)
    _ = ∑ q ∈ Icc 1 K, (1 + γ) ^ (q - 1) * m q := sum_congr rfl fun q _ ↦ mul_comm _ _

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- **Reindexing a coefficient sum along an embedding**: if `a` vanishes off the images `g S`
and `a (g S) = b S`, then `∑_U ψ U a U = ∑_S ψ (g S) b S`. -/
theorem sum_mul_eq_sum_map_mul (g : I ↪ J) (ψ : Finset J → ℝ) {a : Finset J → ℝ}
    {b : Finset I → ℝ} (ha : ∀ U, a U ≠ 0 → ∃ S : Finset I, S.map g = U)
    (hab : ∀ S : Finset I, a (S.map g) = b S) :
    ∑ U, ψ U * a U = ∑ S, ψ (S.map g) * b S := by
  symm
  refine Fintype.sum_of_injective (fun S ↦ S.map g) (map_injective g) _ _ (fun U hU ↦ ?_)
    fun S ↦ ?_
  · by_cases h : a U = 0
    · rw [h, mul_zero]
    · obtain ⟨S, hS⟩ := ha U h
      exact (hU (Set.mem_range.2 ⟨S, hS⟩)).elim
  · rw [hab]

omit [Fintype J] in
/-- **Dropping the generators outside the support from a weight**: if `a` vanishes off the
subsets of `A`, then `∑_{U ∈ s} γ^{#(U \ (P ∩ A))} a U = ∑_{U ∈ s} γ^{#(U \ P)} a U`. -/
theorem sum_pow_card_sdiff_inter_mul_eq {A : Finset J} {a : Finset J → ℝ}
    (hsub : ∀ U, a U ≠ 0 → U ⊆ A) (P : Finset J) (γ : ℝ) (s : Finset (Finset J)) :
    ∑ U ∈ s, γ ^ #(U \ (P ∩ A)) * a U = ∑ U ∈ s, γ ^ #(U \ P) * a U := by
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases h : a U = 0
  · rw [h, mul_zero, mul_zero]
  · have hU : U \ (P ∩ A) = U \ P := by
      ext q
      have : q ∈ U → q ∈ A := fun hq ↦ hsub U h hq
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hU]

/-- **The degree count of a pushed kernel**: if `g` maps into `A`, `a` vanishes off the images
`g S` and `a (g S) = b S`, then `d! ∑_{R ⊆ A, #R = d} ∑_{U ⊇ R} γ^{#(U \ R)} a U` is
`∑_S (#S)_d γ^{#S - d} b S`, with the falling factorial `(m)_d = m! / (m - d)!`. -/
theorem factorial_mul_sum_powersetCard_sum_filter_superset_eq_sum_map (g : I ↪ J)
    {A : Finset J} (hA : ∀ q, g q ∈ A) {a : Finset J → ℝ} {b : Finset I → ℝ}
    (ha : ∀ U, a U ≠ 0 → ∃ S : Finset I, S.map g = U) (hab : ∀ S : Finset I, a (S.map g) = b S)
    (d : ℕ) (γ : ℝ) :
    (d.factorial : ℝ) * ∑ R ∈ A.powersetCard d, ∑ U ∈ univ.filter (R ⊆ ·), γ ^ #(U \ R) * a U =
      ∑ S, ((#S).descFactorial d : ℝ) * (γ ^ (#S - d) * b S) := by
  have hsub : ∀ U, a U ≠ 0 → U ⊆ A := by
    intro U hU q hq
    obtain ⟨S, rfl⟩ := ha U hU
    obtain ⟨q', -, rfl⟩ := mem_map.1 hq
    exact hA q'
  rw [factorial_mul_sum_powersetCard_sum_filter_superset]
  calc ∑ U, ((#(A ∩ U)).descFactorial d : ℝ) * (γ ^ (#U - d) * a U)
      = ∑ U, (((#U).descFactorial d : ℝ) * γ ^ (#U - d)) * a U := by
        refine sum_congr rfl fun U _ ↦ ?_
        by_cases h : a U = 0
        · simp [h]
        · rw [inter_eq_right.2 (hsub U h), mul_assoc]
    _ = ∑ S, (((#(S.map g)).descFactorial d : ℝ) * γ ^ (#(S.map g) - d)) * b S :=
        sum_mul_eq_sum_map_mul g _ ha hab
    _ = ∑ S, ((#S).descFactorial d : ℝ) * (γ ^ (#S - d) * b S) := by
        refine sum_congr rfl fun S _ ↦ ?_
        rw [card_map, mul_assoc]

/-- **The rooted degree count of a pushed kernel**: if `g` maps onto `A`, `a` vanishes off the
images `g S`, `a (g S) = b S`, `d ≥ 1`, `γ ≥ 0`, `M ≥ 0` and `∑_{S ∋ q, #S = p} b S ≤ M p` for every
generator `q`, then for every `u`,
`(d - 1)! ∑_{R ⊆ A, #R = d, u ∈ R} ∑_{U ⊇ R} γ^{#(U \ R)} a U ≤ ∑_{p=1}^{#I} (p - 1)_{d-1} γ^{p-d}
M p`. -/
theorem factorial_mul_sum_filter_mem_powersetCard_sum_filter_superset_le [DecidableEq I]
    (g : I ↪ J) {A : Finset J} (hA : ∀ q, g q ∈ A) (hAg : ∀ u ∈ A, ∃ q, g q = u)
    {a : Finset J → ℝ} {b : Finset I → ℝ} (ha : ∀ U, a U ≠ 0 → ∃ S : Finset I, S.map g = U)
    (hab : ∀ S : Finset I, a (S.map g) = b S) {d : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) {M : ℕ → ℝ}
    (hM0 : ∀ p, 0 ≤ M p) (hM : ∀ q p, ∑ S ∈ univ.filter (fun S ↦ q ∈ S ∧ #S = p), b S ≤ M p)
    (u : J) :
    ((d - 1).factorial : ℝ) * ∑ R ∈ (A.powersetCard d).filter (u ∈ ·),
        ∑ U ∈ univ.filter (R ⊆ ·), γ ^ #(U \ R) * a U ≤
      ∑ p ∈ Icc 1 (Fintype.card I), ((p - 1).descFactorial (d - 1) : ℝ) * (γ ^ (p - d) * M p) := by
  by_cases hu : u ∈ A
  · obtain ⟨u', rfl⟩ := hAg u hu
    have hsub : ∀ U, a U ≠ 0 → U ⊆ A := by
      intro U hU q hq
      obtain ⟨S, rfl⟩ := ha U hU
      obtain ⟨q', -, rfl⟩ := mem_map.1 hq
      exact hA q'
    have hmem : ∀ S : Finset I, g u' ∈ S.map g ↔ u' ∈ S := fun S ↦ mem_map' g
    rw [factorial_mul_sum_filter_mem_powersetCard_sum_filter_superset hu hd]
    calc ∑ U ∈ univ.filter (g u' ∈ ·), ((#(A ∩ U) - 1).descFactorial (d - 1) : ℝ) *
          (γ ^ (#U - d) * a U)
        = ∑ U, (if g u' ∈ U then ((#U - 1).descFactorial (d - 1) : ℝ) * γ ^ (#U - d) else 0) *
            a U := by
          rw [sum_filter]
          refine sum_congr rfl fun U _ ↦ ?_
          by_cases h : a U = 0
          · simp [h]
          · rw [inter_eq_right.2 (hsub U h)]
            split_ifs <;> ring
      _ = ∑ S, (if u' ∈ S then ((#S - 1).descFactorial (d - 1) : ℝ) * γ ^ (#S - d) else 0) *
            b S := by
          rw [sum_mul_eq_sum_map_mul g _ ha hab]
          refine sum_congr rfl fun S _ ↦ ?_
          simp only [hmem, card_map]
      _ = ∑ S ∈ univ.filter (u' ∈ ·), ((#S - 1).descFactorial (d - 1) : ℝ) *
            (γ ^ (#S - d) * b S) := by
          rw [sum_filter]
          refine sum_congr rfl fun S _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ p ∈ Icc 1 (Fintype.card I), ∑ S ∈ (univ.filter (u' ∈ ·)).filter (#· = p),
            ((#S - 1).descFactorial (d - 1) : ℝ) * (γ ^ (#S - d) * b S) :=
          (sum_fiberwise_of_maps_to (g := fun S : Finset I ↦ #S) (t := Icc 1 (Fintype.card I))
            (fun S hS ↦ mem_Icc.2 ⟨card_pos.2 ⟨u', (mem_filter.1 hS).2⟩, card_le_univ S⟩)
            _).symm
      _ ≤ ∑ p ∈ Icc 1 (Fintype.card I), ((p - 1).descFactorial (d - 1) : ℝ) *
            (γ ^ (p - d) * M p) := by
          refine sum_le_sum fun p _ ↦ ?_
          rw [filter_filter]
          calc ∑ S ∈ univ.filter (fun S ↦ u' ∈ S ∧ #S = p),
                ((#S - 1).descFactorial (d - 1) : ℝ) * (γ ^ (#S - d) * b S)
              = ((p - 1).descFactorial (d - 1) : ℝ) * (γ ^ (p - d) *
                  ∑ S ∈ univ.filter (fun S ↦ u' ∈ S ∧ #S = p), b S) := by
                rw [mul_sum, mul_sum]
                refine sum_congr rfl fun S hS ↦ ?_
                rw [(mem_filter.1 hS).2.2]
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM u' p)
                (pow_nonneg hγ _)) (Nat.cast_nonneg _)
  · have h0 : (A.powersetCard d).filter (u ∈ ·) = ∅ :=
      filter_eq_empty_iff.2 fun R hR huR ↦ hu ((mem_powersetCard.1 hR).1 huR)
    rw [h0, sum_empty, mul_zero]
    exact sum_nonneg fun p _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hγ _) (hM0 p))

end Finset

namespace ExteriorAlgebra

open WeightedEven

/-- **The sum over the modes of one replica**: summing over the modes `b` of `ι ×ₗ Y` with first
component `j` is summing over `y` at `(j, y)`. -/
theorem sum_filter_ofLex_fst_eq {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] (j : ι)
    (φ : ι ×ₗ Y → ℝ) :
    ∑ b ∈ univ.filter (fun b : ι ×ₗ Y ↦ (ofLex b).1 = j), φ b = ∑ y, φ (toLex (j, y)) := by
  rw [sum_filter, ← (toLex : ι × Y ≃ ι ×ₗ Y).sum_comp, Fintype.sum_prod_type]
  refine (sum_eq_single j (fun x _ hx ↦ ?_) fun h ↦ (h (mem_univ j)).elim).trans ?_
  · exact sum_eq_zero fun y _ ↦ ite_eq_right hx
  · exact sum_congr rfl fun y _ ↦ ite_eq_left rfl

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

omit [Fintype X] [LinearOrder X] in
/-- **The generators of a replica are the images of the copy map**: a generator `u` of
`(ι ×ₗ X) ×ₗ Fin 2` whose replica is `i` is the image of a generator of `X ×ₗ Fin 2` under the
map induced by `x ↦ (i, x)`. -/
theorem exists_lexMap_toLex_eq {ι : Type*} (i : ι) (u : (ι ×ₗ X) ×ₗ Fin 2)
    (hu : (ofLex (ofLex u).1).1 = i) :
    ∃ q : X ×ₗ Fin 2, lexMap (fun x : X ↦ (toLex (i, x) : ι ×ₗ X)) q = u := by
  refine ⟨toLex ((ofLex (ofLex u).1).2, (ofLex u).2), ?_⟩
  simp only [lexMap, ofLex_toLex]
  rw [← hu, Prod.mk.eta, toLex_ofLex, Prod.mk.eta, toLex_ofLex]

open scoped Matrix.Norms.L2Operator in
/-- **One tree term at one interpolation point.** The weights on the arguments are one and the
vertex bounds are coefficient sums. For a covariance `G` on the generators of one copy with
`‖G‖ ≤ γ²` and row and column sums at most `α`, a spanning tree `T` of the `n` replicas listed in
a removal order from `ρ₀` (`exists_equiv_removalOrder_of_mem_treesOn`) and a forest interpolation
point `y` with values in `[0, 1]` on `T`, the replicated expectation of the edge contractions of
the product of the copies of `F` is at most `α^{#T} ∏_v c_v(deg_T v)`, where
`c_{ρ₀}(k) = ∑_S (#S)_k γ^{#S - k} ‖(F ρ₀)_S‖` and, for `v ≠ ρ₀`,
`c_v(k) = ∑_{q=1}^{#(X ×ₗ Fin 2)} (q - 1)_{k-1} γ^{q-k} M v q` for bounds `M v q` of
`∑_{S ∋ u, #S = q} ‖(F v)_S‖` uniform in `u`. -/
theorem norm_replicaExpectation_copies_le_pow_mul_prod (G : Matrix X X ℂ) {n : ℕ}
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (hrow : ∀ x, ∑ z, ‖G x z‖ ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ ≤ α)
    (M : Fin n → ℕ → ℝ) (hM0 : ∀ i k, 0 ≤ M i k)
    (hM : ∀ i u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ ≤ M i k)
    {T : Finset (Sym2 (Fin n))} (hT : T ∈ treesOn univ) {ρ₀ : Fin n} {c p : Fin #T → Fin n}
    (e : Fin #T ≃ T) (he : ∀ l, (e l : Sym2 (Fin n)) = s(c l, p l))
    (hc : Function.Injective c) (hcρ : ∀ l, c l ≠ ρ₀)
    (hp : ∀ l, p l = ρ₀ ∨ ∃ l', l < l' ∧ p l = c l') (hV : insert ρ₀ (univ.image c) = univ)
    {y : Sym2 (Fin n) → ℝ} (hy : ∀ m ∈ T, y m ∈ Set.Icc (0 : ℝ) 1) :
    ‖replicaExpectation (fun a : Fin n ×ₗ X ↦ (ofLex a).1)
        (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2)
        ((List.ofFn fun l ↦ pairContraction (Matrix.of fun a b : Fin n ×ₗ X ↦
          if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n)) then
            (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2) a b else 0)).prod
          (List.ofFn fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)).prod)
        (fun q ↦ if q ∈ (univ : Finset (Fin n)).sym2 then (forestInterpolation T y 0 q : ℂ)
          else 0)‖ ≤
      α ^ #T * ∏ v, (if v = ρ₀ then
          ∑ S, ((#S).descFactorial ((ofEdges T).degree v) : ℝ) *
            (γ ^ (#S - (ofEdges T).degree v) *
              ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F v) S‖)
        else ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
          ((q - 1).descFactorial ((ofEdges T).degree v - 1) : ℝ) *
            (γ ^ (q - (ofEdges T).degree v) * M v q)) := by
  have hTB := (mem_forestsOn.1 (mem_treesOn.1 hT).1).1
  have hmemT : ∀ l, s(c l, p l) ∈ T := fun l ↦ by
    rw [← he l]
    exact (e l).2
  have hcp : ∀ l, c l ≠ p l := fun l h ↦
    (mem_pairsIn.1 (hTB (hmemT l))).2 (Sym2.mk_isDiag_iff.2 h)
  have hdeg : ∀ v, (ofEdges T).degree v = #(univ.filter fun l ↦ c l = v ∨ p l = v) :=
    fun v ↦ degree_ofEdges_eq_card_filter e he hcp v
  have hx : (List.ofFn fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)).prod ∈
      modeSubalgebra (modesOf (fun a : Fin n ×ₗ X ↦ (ofLex a).1) univ) := by
    refine list_prod_mem fun z hz ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
    exact modeSubalgebra_mono (modesOf_mono _ (subset_univ _))
      (map_extendByZero_copy_mem_modeSubalgebra i (F i))
  have hA : ∀ i (q : X ×ₗ Fin 2), (⟨lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X),
      (strictMono_lexMap_toLex i).injective⟩ : X ×ₗ Fin 2 ↪ (Fin n ×ₗ X) ×ₗ Fin 2) q ∈
      univ.filter fun q : (Fin n ×ₗ X) ×ₗ Fin 2 ↦ (ofLex (ofLex q).1).1 = i := by
    intro i q
    simp [lexMap]
  have hAg : ∀ i, ∀ u ∈ univ.filter fun q : (Fin n ×ₗ X) ×ₗ Fin 2 ↦ (ofLex (ofLex q).1).1 = i,
      ∃ q, (⟨lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X),
        (strictMono_lexMap_toLex i).injective⟩ : X ×ₗ Fin 2 ↪ (Fin n ×ₗ X) ×ₗ Fin 2) q = u :=
    fun i u hu ↦ exists_lexMap_toLex_eq i u (mem_filter.1 hu).2
  have ha : ∀ i U, ‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)))
        (F i)) U‖ ≠ 0 → ∃ S : Finset (X ×ₗ Fin 2), S.map ⟨lexMap fun x : X ↦
          (toLex (i, x) : Fin n ×ₗ X),
          (strictMono_lexMap_toLex i).injective⟩ = U :=
    fun i U hU ↦ exists_map_eq_of_basis_repr_map_extendByZero_ne_zero
      (strictMono_lexMap_toLex i).injective (F i) (norm_ne_zero_iff.1 hU)
  have hab : ∀ i (S : Finset (X ×ₗ Fin 2)),
      ‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)))
        (F i)) (S.map ⟨lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X),
          (strictMono_lexMap_toLex i).injective⟩)‖ =
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ :=
    fun i S ↦ by rw [repr_map_extendByZero_of_strictMono (strictMono_lexMap_toLex i)]
  have hsub : ∀ i U, ‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)))
        (F i)) U‖ ≠ 0 →
      U ⊆ univ.filter fun q : (Fin n ×ₗ X) ×ₗ Fin 2 ↦ (ofLex (ofLex q).1).1 = i := by
    intro i U hU q hq
    obtain ⟨S, rfl⟩ := ha i U hU
    obtain ⟨q', -, rfl⟩ := mem_map.1 hq
    exact hA i q'
  have hKs : ∀ l (a b : Fin n ×ₗ X), ‖if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n)) then
      G (ofLex a).2 (ofLex b).2 else 0‖ ≠ 0 → s((ofLex a).1, (ofLex b).1) = s(c l, p l) := by
    intro l a b h
    by_contra h'
    rw [he l, ite_eq_right h', norm_zero] at h
    exact h rfl
  have hrowK : ∀ l (a : Fin n ×ₗ X),
      ∑ b ∈ univ.filter (fun b : Fin n ×ₗ X ↦ (ofLex b).1 = c l),
        ‖if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n)) then G (ofLex a).2 (ofLex b).2
          else 0‖ ≤ α := by
    intro l a
    rw [sum_filter_ofLex_fst_eq]
    refine le_trans (sum_le_sum fun z _ ↦ ?_) (hrow (ofLex a).2)
    split_ifs <;> simp
  have hcolK : ∀ l (b : Fin n ×ₗ X),
      ∑ a ∈ univ.filter (fun a : Fin n ×ₗ X ↦ (ofLex a).1 = c l),
        ‖if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n)) then G (ofLex a).2 (ofLex b).2
          else 0‖ ≤ α := by
    intro l b
    rw [sum_filter_ofLex_fst_eq]
    refine le_trans (sum_le_sum fun z _ ↦ ?_) (hcol (ofLex b).2)
    split_ifs <;> simp
  have hdpos : ∀ l, 1 ≤ #(univ.filter fun l' ↦ c l' = c l ∨ p l' = c l) := fun l ↦
    card_pos.2 ⟨l, mem_filter.2 ⟨mem_univ l, Or.inl rfl⟩⟩
  have hrec := sum_prod_mul_ite_prod_le_pow_mul_prod (fun a : Fin n ×ₗ X ↦ (ofLex a).1) hα ρ₀ _
    (fun i ↦ ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
      ((q - 1).descFactorial (#(univ.filter fun l ↦ c l = i ∨ p l = i) - 1) : ℝ) *
        (γ ^ (q - #(univ.filter fun l ↦ c l = i ∨ p l = i)) * M i q))
    (fun i ↦ sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hγ _) (hM0 i q)))
    (fun l (a b : Fin n ×ₗ X) ↦ ‖if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n)) then
      G (ofLex a).2 (ofLex b).2 else 0‖) c p
    (fun i R ↦ ∑ S ∈ univ.filter (R ⊆ ·), γ ^ #(S \ R) *
      ‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)) S‖)
    (fun _ _ _ ↦ norm_nonneg _) hKs hrowK hcolK hc hcρ hp
    (fun i R ↦ sum_nonneg fun S _ ↦ mul_nonneg (pow_nonneg hγ _) (norm_nonneg _)) le_rfl
    fun l u ↦ factorial_mul_sum_filter_mem_powersetCard_sum_filter_superset_le _ (hA (c l))
      (hAg (c l)) (ha (c l)) (hab (c l)) (hdpos l) hγ (hM0 (c l)) (hM (c l)) u
  refine (norm_replicaExpectation_list_prod_pairContraction_restrict_forestInterpolation_le
    (fun a : Fin n ×ₗ X ↦ (ofLex a).1)
    (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2) G
    (fun a : Fin n ×ₗ X ↦ (ofLex a).2) (fun a b ↦ rfl) hγ hG hx
    (mem_forestsOn.1 (mem_treesOn.1 hT).1).2 hy (fun l ↦ (e l : Sym2 (Fin n)))
    fun l ↦ mem_sym2_iff.2 fun a _ ↦ mem_univ a).trans ?_
  refine le_trans ?_ (hrec.trans (le_of_eq ?_))
  · refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun l _ ↦ norm_nonneg _)
    split_ifs with hinj
    · rw [hV]
      refine le_trans (sum_filter_superset_list_prod_copies_le F hγ _ _) (prod_le_prod₀
        (fun i _ ↦ sum_nonneg fun S _ ↦ mul_nonneg (pow_nonneg hγ _) (norm_nonneg _))
        fun i _ ↦ le_of_eq ?_)
      exact (sum_pow_card_sdiff_inter_mul_eq (hsub i) _ γ _).symm
    · exact le_rfl
  · rw [mul_assoc]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ ρ₀), ite_eq_left rfl]
    congr 1
    · rw [hdeg ρ₀]
      exact factorial_mul_sum_powersetCard_sum_filter_superset_eq_sum_map _ (hA ρ₀) (ha ρ₀)
        (hab ρ₀) _ γ
    · have himg : univ.image c = univ.erase ρ₀ := by
        rw [← hV, erase_insert]
        simp only [mem_image, mem_univ, true_and, not_exists]
        exact hcρ
      rw [← himg, prod_image hc.injOn]
      refine prod_congr rfl fun l _ ↦ ?_
      rw [ite_eq_right (hcρ l), hdeg]

open scoped Matrix.Norms.L2Operator in
/-- **The tree sum of the connected tree functional at unit weights.** Under the hypotheses of
`norm_replicaExpectation_copies_le_pow_mul_prod` and `n ≥ 2`, for every root `ρ₀`,
`|T_n(F_1, …, F_n)| ≤ α^{n-1} (n - 2)! ∏_v ∑_{k=1}^{n-1} c_v(k) / (k - 1)!`. -/
theorem norm_connectedTree_le_pow_mul_factorial_mul_prod (G : Matrix X X ℂ) {n : ℕ}
    (hn : 2 ≤ n) (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (hrow : ∀ x, ∑ z, ‖G x z‖ ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ ≤ α)
    (ρ₀ : Fin n) (M : Fin n → ℕ → ℝ) (hM0 : ∀ i k, 0 ≤ M i k)
    (hM : ∀ i u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ ≤ M i k) :
    ‖connectedTree G e F‖ ≤ α ^ (n - 1) * ((n - 2).factorial *
      ∏ v, ∑ k ∈ Icc 1 (n - 1), (if v = ρ₀ then
          ∑ S, ((#S).descFactorial k : ℝ) * (γ ^ (#S - k) *
            ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F v) S‖)
        else ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
          ((q - 1).descFactorial (k - 1) : ℝ) * (γ ^ (q - k) * M v q)) /
            (k - 1).factorial) := by
  choose c p eT hcp using fun (T : Finset (Sym2 (Fin n))) (hT : T ∈ treesOn univ) ↦
    exists_equiv_removalOrder_of_mem_treesOn hT (mem_univ ρ₀)
  let e' : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ := fun σ ↦
    if h : σ ∈ treesOn univ then eT σ h else e σ
  have hc0 : ∀ (v : Fin n) (k : ℕ), 0 ≤ (if v = ρ₀ then
      ∑ S, ((#S).descFactorial k : ℝ) * (γ ^ (#S - k) *
        ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F v) S‖)
      else ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
        ((q - 1).descFactorial (k - 1) : ℝ) * (γ ^ (q - k) * M v q)) := by
    intro v k
    split_ifs
    · exact sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) (norm_nonneg _))
    · exact sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) (hM0 v q))
  have hV : 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hn
  rw [connectedTree, replicaTreeSum_congr_enum _ _ _ e e', replicaTreeSum_eq_sum_setIntegral]
  refine le_trans (norm_sum_treesOn_le _ _ hc0 (pow_nonneg hα (n - 1)) hV fun T hT ↦ ?_)
    (le_of_eq (by rw [Fintype.card_fin]))
  obtain ⟨hl, hc, hcρ, hp, hVT⟩ := hcp T hT
  have he' : e' T = eT T hT := dite_eq_left hT
  have hcard : #T = n - 1 := by
    have h1 := congrArg card hVT
    rw [card_insert_of_notMem (by simpa using hcρ), card_image_of_injective _ hc, card_univ,
      Fintype.card_fin, card_univ, Fintype.card_fin] at h1
    omega
  have hvol : volume (Set.Icc (0 : T → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  have key := fun (h : T → ℝ) (hh : h ∈ Set.Icc (0 : T → ℝ) 1) ↦
    norm_replicaExpectation_copies_le_pow_mul_prod G F hγ hα hG hrow hcol M hM0 hM hT (eT T hT)
      hl hc hcρ hp hVT (y := Function.updateFinset 0 T h) fun m hm ↦ by
        simp only [Function.updateFinset, hm, ↓reduceDIte]
        exact ⟨hh.1 ⟨m, hm⟩, hh.2 ⟨m, hm⟩⟩
  rw [he']
  refine (norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.one_lt_top)
    key).trans (le_of_eq ?_)
  rw [measureReal_def, hvol, ENNReal.toReal_one, mul_one, hcard]

open scoped Matrix.Norms.L2Operator in
/-- **The tree bound of the connected tree functional at unit weights.** The weights on the
arguments are one, the norms are coefficient sums over the ordered monomials, and the supremum
over a first argument is any bound `M i p` uniform in that argument. For a covariance `G` on the
generators of one copy with `‖G‖ ≤ γ²` (`L²` operator norm), `γ ≥ 0`, row and column sums
`∑_y ‖G x y‖ ≤ α`, `n ≥ 2` elements `F_i`, a root `ρ₀` and bounds `M i p ≥ 0` of
`∑_{S ∋ u, #S = p} ‖(F i)_S‖` for every generator `u`,
`|T_n(F_1, …, F_n)| ≤ (n - 2)! α^{n-1} N(F_{ρ₀}) ∏_{i ≠ ρ₀} ρ(F_i)` with
`N(F) = ∑_S #S (1 + γ)^{#S - 1} ‖F_S‖` and
`ρ(F_i) = ∑_{p=1}^{#(X ×ₗ Fin 2)} (1 + γ)^{p-1} M i p`. -/
theorem norm_connectedTree_le (G : Matrix X X ℂ) {n : ℕ} (hn : 2 ≤ n)
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (hrow : ∀ x, ∑ z, ‖G x z‖ ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ ≤ α)
    (ρ₀ : Fin n) (M : Fin n → ℕ → ℝ) (hM0 : ∀ i k, 0 ≤ M i k)
    (hM : ∀ i u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ ≤ M i k) :
    ‖connectedTree G e F‖ ≤ (n - 2).factorial * α ^ (n - 1) *
      ((∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) *
          ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) S‖) *
        ∏ i ∈ univ.erase ρ₀, ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
          (1 + γ) ^ (q - 1) * M i q) := by
  refine (norm_connectedTree_le_pow_mul_factorial_mul_prod G hn e F hγ hα hG hrow hcol ρ₀ M hM0
    hM).trans ?_
  have hb : ∏ v, (if v = ρ₀ then
        ∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) *
          ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) S‖
      else ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ (q - 1) * M v q) =
      (∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) *
          ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) S‖) *
        ∏ i ∈ univ.erase ρ₀, ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
          (1 + γ) ^ (q - 1) * M i q := by
    rw [← mul_prod_erase univ _ (mem_univ ρ₀), ite_eq_left rfl]
    congr 1
    exact prod_congr rfl fun v hv ↦ ite_eq_right (ne_of_mem_erase hv)
  rw [← hb, show ∀ a b c : ℝ, a * b * c = b * (a * c) from fun a b c ↦ by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun v _ ↦ ?_)
    fun v _ ↦ ?_) (Nat.cast_nonneg _)) (pow_nonneg hα _)
  · refine sum_nonneg fun k _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)
    split_ifs
    · exact sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) (norm_nonneg _))
    · exact sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) (hM0 v q))
  · rcases eq_or_ne v ρ₀ with rfl | hv
    · simp only [↓reduceIte]
      exact sum_Icc_sum_descFactorial_mul_div_factorial_le hγ _ (fun S ↦ norm_nonneg _) _
    · simp only [hv, ↓reduceIte]
      exact sum_Icc_sum_Icc_descFactorial_mul_div_factorial_le hγ _ (M v) (hM0 v) _

end Copies

end ExteriorAlgebra
