/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Forest.Components
public import Mathlib.Data.Nat.Choose.Cast
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CayleyFormula

/-!
# The tree sum of a product over the degrees

For a finite vertex type `V` with `n = #V ≥ 2`, the spanning trees `treesOn univ` grouped by their
degree sequences, with Cayley's count `(n - 2)! / ∏_v (d_v - 1)!` of the trees with degrees `d`
(`card_treesOn_univ_degree_eq`), give the weighted tree bound of a connected tree expansion.

## Main results

* `sum_treesOn_prod_degree`: `∑_T ∏_v a_v(deg_T v) = ∑_d (n - 2)! / ∏_v (d_v - 1)! ∏_v a_v(d_v)`
  over the degree sequences `1 ≤ d_v ≤ n - 1`, `∑ d_v = 2n - 2`;
* `sum_treesOn_prod_degree_le`: for `a ≥ 0`, enlarging the degree sum,
  `∑_T ∏_v a_v(deg_T v) ≤ (n - 2)! ∏_v ∑_{k=1}^{n-1} a_v(k) / (k - 1)!`;
* `norm_sum_treesOn_le` (**the weighted tree bound**): tree terms bounded by `C ∏_v c_v(deg)`
  sum to at most `C (n - 2)! ∏_v ∑_k c_v(k) / (k - 1)!`;
* `sum_Icc_pow_div_factorial_mul_factorial`: `∑_{k=1}^p g^{p-k} / ((k-1)! (p-k)!) =
  (1+g)^{p-1} / (p-1)!`, and `sum_Icc_degreeWeight_le`: the vertex weight `g^{p-k}/(p-k)!`
  (`k ≤ p`) has degree sum at most `(1+g)^{p-1} / (p-1)!`, the origin of the `(p - 1)!` of the tree
  norms;
* `norm_sum_treesOn_le_prod_pow_div_factorial` (**the tree bound with homogeneous vertex
  weights**): tree terms bounded by `C ∏_v b_v g^{p_v - deg}/(p_v - deg)!` sum to at most
  `C (n - 2)! ∏_v b_v (1 + g)^{p_v - 1} / (p_v - 1)!`.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), proof of
  Proposition `prop:interacting-tree-log`, lines 3006–3040 (`eq:interacting-tree-bound`).

## Searches

The carrier has Cayley's formula with degrees (`SimpleGraph.card_isTree_degree_eq`,
`card_treesOn_univ_degree_eq`) and `IsTree.sum_degrees_eq`; Mathlib `d13f23b7` has
`sum_degrees_eq_twice_card_edges`, `Finset.prod_univ_sum`, `Finset.sum_fiberwise_of_maps_to`. No
degree-weighted tree sum or tree bound (searched `treesOn`, `degree` with `factorial` in
`GibbsMeasure/Mathlib/Combinatorics/` and Mathlib `Combinatorics/SimpleGraph/`).
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The degrees of a spanning tree of `univ`, `2 ≤ #V`: positive, below `#V`, of sum `2 #V - 2`. -/
theorem degree_mem_of_mem_treesOn_univ (hV : 2 ≤ Fintype.card V) {T : Finset (Sym2 V)}
    (hT : T ∈ treesOn (univ : Finset V)) :
    (fun v ↦ (ofEdges T).degree v) ∈ Finset.filter (fun d ↦ ∑ v, d v = 2 * Fintype.card V - 2)
      (Fintype.piFinset fun _ : V ↦ Icc 1 (Fintype.card V - 1)) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hTr := (mem_treesOn_univ_iff.1 hT).2
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun v ↦ mem_Icc.2 ⟨hTr.connected.preconnected.degree_pos_of_nontrivial v, ?_⟩, ?_⟩
  · have := (ofEdges T).degree_lt_card_verts v
    omega
  · convert hTr.sum_degrees_eq

open Classical in
/-- **The tree sum of a product over the degrees** ([RRM1] `eq:interacting-tree-bound`, the count
of trees with given degrees): for `2 ≤ n = #V`,
`∑_T ∏_v a_v(deg_T v) = ∑_d (n - 2)! / ∏_v (d_v - 1)! ∏_v a_v(d_v)`, over the degree sequences
`1 ≤ d_v ≤ n - 1` with `∑_v d_v = 2n - 2`. -/
theorem sum_treesOn_prod_degree {R : Type*} [Field R] [CharZero R] (a : V → ℕ → R)
    (hV : 2 ≤ Fintype.card V) :
    ∑ T ∈ treesOn (univ : Finset V), ∏ v, a v ((ofEdges T).degree v) =
      ∑ d ∈ (Fintype.piFinset fun _ : V ↦ Icc 1 (Fintype.card V - 1)).filter
          (fun d ↦ ∑ v, d v = 2 * Fintype.card V - 2),
        ((Fintype.card V - 2).factorial / ∏ v, ((d v - 1).factorial : R)) * ∏ v, a v (d v) := by
  rw [← sum_fiberwise_of_maps_to (g := fun T v ↦ (ofEdges T).degree v)
    (fun T hT ↦ degree_mem_of_mem_treesOn_univ hV hT)]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [mem_filter, Fintype.mem_piFinset] at hd
  have hcard := card_treesOn_univ_degree_eq d hV (fun v ↦ (mem_Icc.1 (hd.1 v)).1) hd.2
  have hprod : ∀ T ∈ (treesOn (univ : Finset V)).filter
      (fun T ↦ (fun v ↦ (ofEdges T).degree v) = d),
      ∏ v, a v ((ofEdges T).degree v) = ∏ v, a v (d v) := fun T hT ↦ by
    have h := (mem_filter.1 hT).2
    exact Finset.prod_congr rfl fun v _ ↦ by rw [← congrFun h v]
  rw [sum_congr rfl hprod, sum_const, nsmul_eq_mul]
  have hpos : (∏ v, ((d v - 1).factorial : R)) ≠ 0 :=
    prod_ne_zero_iff.2 fun v _ ↦ by exact_mod_cast (d v - 1).factorial_ne_zero
  congr 1
  rw [eq_div_iff hpos]
  have hfilter : (treesOn (univ : Finset V)).filter (fun T ↦ (fun v ↦ (ofEdges T).degree v) = d) =
      (treesOn (univ : Finset V)).filter (fun T ↦ ∀ v, (ofEdges T).degree v = d v) :=
    filter_congr fun T _ ↦ funext_iff
  rw [hfilter]
  exact_mod_cast hcard

open Classical in
/-- **The tree sum of a nonnegative degree product, enlarged over the degrees**: for `2 ≤ n`,
`∑_T ∏_v a_v(deg_T v) ≤ (n - 2)! ∏_v ∑_{k=1}^{n-1} a_v(k) / (k - 1)!`. -/
theorem sum_treesOn_prod_degree_le (a : V → ℕ → ℝ) (ha : ∀ v k, 0 ≤ a v k)
    (hV : 2 ≤ Fintype.card V) :
    ∑ T ∈ treesOn (univ : Finset V), ∏ v, a v ((ofEdges T).degree v) ≤
      (Fintype.card V - 2).factorial *
        ∏ v, ∑ k ∈ Icc 1 (Fintype.card V - 1), a v k / (k - 1).factorial := by
  rw [sum_treesOn_prod_degree a hV]
  calc _ ≤ ∑ d ∈ Fintype.piFinset (fun _ : V ↦ Icc 1 (Fintype.card V - 1)),
        ((Fintype.card V - 2).factorial / ∏ v, ((d v - 1).factorial : ℝ)) * ∏ v, a v (d v) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ ↦
        mul_nonneg (div_nonneg (by positivity) (by positivity)) (prod_nonneg fun v _ ↦ ha v _)
    _ = _ := by
      rw [prod_univ_sum, mul_sum]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [prod_div_distrib]
      ring

/-- **The degree sum of a vertex** ([RRM1] proof of `eq:interacting-tree-bound`):
`∑_{k=1}^p g^{p-k} / ((k-1)! (p-k)!) = (1+g)^{p-1} / (p-1)!` for `p ≥ 1`. -/
theorem sum_Icc_pow_div_factorial_mul_factorial (g : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Icc 1 p, g ^ (p - k) / ((k - 1).factorial * (p - k).factorial) =
      (1 + g) ^ (p - 1) / (p - 1).factorial := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, add_pow, sum_div]
  rw [show Icc 1 (q + 1) = (range (q + 1)).map (addRightEmbedding 1) by
    ext k; simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
    constructor
    · intro hk; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega, sum_map]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hj)
  simp only [addRightEmbedding_apply, Nat.add_sub_cancel, one_pow, one_mul,
    show q + 1 - (j + 1) = q - j by omega]
  rw [Nat.cast_choose ℝ hj']
  field_simp

/-- **The weighted tree bound** ([RRM1] `eq:interacting-tree-bound`, the combinatorial part): if
each tree term is bounded by `C ∏_v c_v(deg_T v)` with `c ≥ 0`, the tree sum is at most
`C (n - 2)! ∏_v ∑_{k=1}^{n-1} c_v(k) / (k - 1)!`. -/
theorem norm_sum_treesOn_le {E : Type*} [SeminormedAddCommGroup E] (w : Finset (Sym2 V) → E)
    (c : V → ℕ → ℝ) (hc : ∀ v k, 0 ≤ c v k) {C : ℝ} (hC : 0 ≤ C) (hV : 2 ≤ Fintype.card V)
    (hw : ∀ T ∈ treesOn (univ : Finset V), ‖w T‖ ≤ C * ∏ v, c v ((ofEdges T).degree v)) :
    ‖∑ T ∈ treesOn (univ : Finset V), w T‖ ≤
      C * ((Fintype.card V - 2).factorial *
        ∏ v, ∑ k ∈ Icc 1 (Fintype.card V - 1), c v k / (k - 1).factorial) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hw).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_treesOn_prod_degree_le c hc hV) hC

/-- **The vertex weights of the tree bound**: a vertex of homogeneous degree `p ≥ 1` contributes
`g^{p-k}/(p-k)!` at degree `k ≤ p` and `0` above, and its degree sum is at most
`(1+g)^{p-1}/(p-1)!`. -/
theorem sum_Icc_degreeWeight_le {g : ℝ} (hg : 0 ≤ g) {p : ℕ} (hp : 1 ≤ p) (N : ℕ) :
    ∑ k ∈ Icc 1 N, (if k ≤ p then g ^ (p - k) / (p - k).factorial else 0) /
        (k - 1).factorial ≤ (1 + g) ^ (p - 1) / (p - 1).factorial := by
  rw [← sum_Icc_pow_div_factorial_mul_factorial g hp]
  calc _ = ∑ k ∈ Icc 1 N with k ≤ p, g ^ (p - k) / ((k - 1).factorial * (p - k).factorial) := by
        rw [sum_filter]
        refine sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · field_simp
        · simp
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ by positivity
        rw [mem_filter, mem_Icc] at hk
        exact mem_Icc.2 ⟨hk.1.1, hk.2⟩

/-- **The tree bound with homogeneous vertex weights** ([RRM1] `eq:interacting-tree-bound`): if
each tree term is bounded by `C ∏_v b_v g^{p_v - deg_T v} / (p_v - deg_T v)!`, vanishing when
`deg_T v > p_v`, with `p_v ≥ 1`, `b_v, g ≥ 0`, then the tree sum is at most
`C (n - 2)! ∏_v b_v (1 + g)^{p_v - 1} / (p_v - 1)!`. -/
theorem norm_sum_treesOn_le_prod_pow_div_factorial {E : Type*} [SeminormedAddCommGroup E]
    (w : Finset (Sym2 V) → E) {g C : ℝ} (hg : 0 ≤ g) (hC : 0 ≤ C) (b : V → ℝ)
    (hb : ∀ v, 0 ≤ b v) (p : V → ℕ) (hp : ∀ v, 1 ≤ p v) (hV : 2 ≤ Fintype.card V)
    (hw : ∀ T ∈ treesOn (univ : Finset V), ‖w T‖ ≤ C * ∏ v, b v *
      (if (ofEdges T).degree v ≤ p v then
        g ^ (p v - (ofEdges T).degree v) / (p v - (ofEdges T).degree v).factorial else 0)) :
    ‖∑ T ∈ treesOn (univ : Finset V), w T‖ ≤
      C * ((Fintype.card V - 2).factorial *
        ∏ v, b v * ((1 + g) ^ (p v - 1) / (p v - 1).factorial)) := by
  refine (norm_sum_treesOn_le w (fun v k ↦ b v * (if k ≤ p v then g ^ (p v - k) /
    (p v - k).factorial else 0)) (fun v k ↦ mul_nonneg (hb v) (by split_ifs <;> positivity))
    hC hV hw).trans ?_
  have hite : ∀ v k, 0 ≤ (if k ≤ p v then g ^ (p v - k) / ((p v - k).factorial : ℝ) else 0) :=
    fun v k ↦ by split_ifs <;> positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun v _ ↦ Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hb v) (hite v k))
      (by positivity)) fun v _ ↦ ?_) (by positivity)) hC
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_Icc_degreeWeight_le hg (hp v) _) (hb v)

end SimpleGraph
