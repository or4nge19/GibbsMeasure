/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeBound
public import Mathlib.Analysis.Complex.Exponential

/-!
# The weighted tree bound of the connected tree functional

Let `G` be a covariance on the generators of one copy with `‖G‖ ≤ γ²` (`L²` operator norm), let
`E ≥ 0` be an edge weight with weighted row and column sums `∑_y ‖G x y‖ E x y ≤ α`, let `w_v ≥ 0`
be vertex weights on the sets of generators, and let `δ` be a constant such that, at every
spanning tree, every choice of the contracted generators `(x_l, 0)`, `(y_l, 1)` of its edges and
every choice of sets `S_v` of generators containing them, `1 ≤ δ ∏_l E(x_l, y_l) ∏_v w_v(S_v)`.
Then the connected tree functional of `n ≥ 2` elements satisfies
`|T_n| ≤ δ (n - 2)! α^{n-1} N(F_{ρ₀}; w_{ρ₀}) ∏_{i ≠ ρ₀} ρ(F_i; w_i)` with the weighted
coefficient norms `N(F; w) = ∑_S #S (1 + γ)^{#S - 1} ‖F_S‖ w(S)` and
`ρ(F_i; w_i) = ∑_p (1 + γ)^{p - 1} M i p`, where `M i p` bounds `∑_{S ∋ u, #S = p} ‖F_S‖ w_i(S)`
for every generator `u`. For one element the bound is `δ ∑_S γ^{#S} ‖F_S‖ w(S)`. With
`E = exp(ϑ d)` and `δ = exp(-ϑ D)` this is the exponentially weighted tree bound.

The weights are inserted at each configuration of the contracted generators, after the Gram bound
of the residual monomials and before the leaf recursion, which takes arbitrary nonnegative edge
kernels and vertex functions.

## Main results

* `Finset.prod_sum_le_mul_prod_sum_mul`: a product of sums is at most `c` times the product of the
  sums weighted by `ω`, if `1 ≤ c ∏_i ω_i(U_i)` on the whole box;
* `ExteriorAlgebra.norm_replicaExpectation_copies_le_mul_pow_mul_prod`: one weighted tree term;
* `ExteriorAlgebra.norm_connectedTree_le_mul_pow_mul_factorial_mul_prod`: the weighted tree sum;
* `ExteriorAlgebra.norm_connectedTree_le_mul_factorial_mul_pow_mul`: **the weighted tree bound**
  for `n ≥ 2`;
* `ExteriorAlgebra.norm_connectedTree_fin_one_le`: one element;
* `ExteriorAlgebra.norm_connectedTree_le_mul_factorial_mul_pow_mul_one_add_pow`: every `n ≥ 1`,
  with the factors `(1 + γ)^p`;
* `ExteriorAlgebra.norm_connectedTree_le_exp_neg_mul`: the same with exponential weights.

See A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
expansions*, in *Constructive Physics*, Lecture Notes in Physics 446, Springer, 1995, for the
forest formula and its weighted tree bounds.
-/

@[expose] public section

open Finset SimpleGraph MeasureTheory

namespace Finset

/-- **Inserting a weight into a product of sums**: for `φ ≥ 0`, if `1 ≤ c ∏_i ω_i(U_i)` for every
`U` in the box `∏_i t_i`, then `∏_i ∑_{a ∈ t_i} φ_i(a) ≤ c ∏_i ∑_{a ∈ t_i} φ_i(a) ω_i(a)`. -/
theorem prod_sum_le_mul_prod_sum_mul {ι A : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset A) (φ ω : ι → A → ℝ) (hφ : ∀ i a, 0 ≤ φ i a) (c : ℝ)
    (h : ∀ U ∈ Fintype.piFinset t, 1 ≤ c * ∏ i, ω i (U i)) :
    ∏ i, ∑ a ∈ t i, φ i a ≤ c * ∏ i, ∑ a ∈ t i, φ i a * ω i a := by
  rw [prod_univ_sum, prod_univ_sum, mul_sum]
  refine sum_le_sum fun U hU ↦ ?_
  rw [prod_mul_distrib, ← mul_assoc, mul_comm c, mul_assoc]
  exact le_mul_of_one_le_right (prod_nonneg fun i _ ↦ hφ i (U i)) (h U hU)

end Finset

namespace ExteriorAlgebra

open WeightedEven

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

open scoped Matrix.Norms.L2Operator in
/-- **One weighted tree term at one interpolation point.** The weights enter through the
hypothesis `hW`, a lower bound at every choice of the contracted generators of the edges and of
the sets of generators at the vertices; the vertex bounds are coefficient sums. For a covariance
`G` on the generators of one copy with `‖G‖ ≤ γ²`, an edge weight `E ≥ 0` with
`∑_z ‖G x z‖ E x z ≤ α` and `∑_x ‖G x z‖ E x z ≤ α`, vertex weights `w_v ≥ 0`, a spanning tree
`T` of the `n` replicas listed in a removal order from `ρ₀` by `e`, and `δ ≥ 0` such that
`1 ≤ δ ∏_l E(x_l, y_l) ∏_v w_v(S_v)` whenever `{i_l, j_l} = e l`, `(x_l, 0) ∈ S_{i_l}` and
`(y_l, 1) ∈ S_{j_l}` for every `l`, the replicated expectation of the edge contractions of the
product of the copies of `F` at a forest interpolation point with values in `[0, 1]` on `T` is at
most `δ α^{#T} ∏_v c_v(deg_T v)`, where `c_{ρ₀}(k) = ∑_S (#S)_k γ^{#S - k} ‖(F ρ₀)_S‖ w_{ρ₀}(S)`
and, for `v ≠ ρ₀`, `c_v(k) = ∑_{q=1}^{#(X ×ₗ Fin 2)} (q - 1)_{k-1} γ^{q-k} M v q` for bounds
`M v q` of `∑_{S ∋ u, #S = q} ‖(F v)_S‖ w_v(S)` uniform in `u`. -/
theorem norm_replicaExpectation_copies_le_mul_pow_mul_prod (G : Matrix X X ℂ) {n : ℕ}
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ) (hE0 : ∀ x z, 0 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (w : Fin n → Finset (X ×ₗ Fin 2) → ℝ) (hw0 : ∀ i S, 0 ≤ w i S)
    (M : Fin n → ℕ → ℝ) (hM0 : ∀ i k, 0 ≤ M i k)
    (hM : ∀ i u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ * w i S ≤ M i k)
    {T : Finset (Sym2 (Fin n))} (hT : T ∈ treesOn univ) {ρ₀ : Fin n} {c p : Fin #T → Fin n}
    (e : Fin #T ≃ T) (he : ∀ l, (e l : Sym2 (Fin n)) = s(c l, p l))
    (hc : Function.Injective c) (hcρ : ∀ l, c l ≠ ρ₀)
    (hp : ∀ l, p l = ρ₀ ∨ ∃ l', l < l' ∧ p l = c l') (hV : insert ρ₀ (univ.image c) = univ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ (i j : Fin #T → Fin n) (x y : Fin #T → X) (S : Fin n → Finset (X ×ₗ Fin 2)),
      (∀ l, s(i l, j l) = (e l : Sym2 (Fin n))) → (∀ l, toLex (x l, (0 : Fin 2)) ∈ S (i l)) →
      (∀ l, toLex (y l, (1 : Fin 2)) ∈ S (j l)) →
      1 ≤ δ * ((∏ l, E (x l) (y l)) * ∏ v, w v (S v)))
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
      δ * (α ^ #T * ∏ v, (if v = ρ₀ then
          ∑ S, ((#S).descFactorial ((ofEdges T).degree v) : ℝ) *
            (γ ^ (#S - (ofEdges T).degree v) *
              (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F v) S‖ * w v S))
        else ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
          ((q - 1).descFactorial ((ofEdges T).degree v - 1) : ℝ) *
            (γ ^ (q - (ofEdges T).degree v) * M v q))) := by
  classical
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
  have hdpos : ∀ l, 1 ≤ #(univ.filter fun l' ↦ c l' = c l ∨ p l' = c l) := fun l ↦
    card_pos.2 ⟨l, mem_filter.2 ⟨mem_univ l, Or.inl rfl⟩⟩
  have hω : ∀ i (S : Finset (X ×ₗ Fin 2)), univ.filter (fun q ↦
      lexMap (fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)) q ∈ S.map ⟨lexMap fun x : X ↦
        (toLex (i, x) : Fin n ×ₗ X), (strictMono_lexMap_toLex i).injective⟩) = S := by
    intro i S
    ext q
    rw [mem_filter]
    exact ⟨fun h ↦ (mem_map' _).1 h.2, fun h ↦ ⟨mem_univ q, (mem_map' _).2 h⟩⟩
  have haW : ∀ i U, ‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)))
        (F i)) U‖ * w i (univ.filter fun q ↦
          lexMap (fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)) q ∈ U) ≠ 0 →
      ∃ S : Finset (X ×ₗ Fin 2), S.map ⟨lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X),
          (strictMono_lexMap_toLex i).injective⟩ = U :=
    fun i U hU ↦ ha i U (left_ne_zero_of_mul hU)
  have habW : ∀ i (S : Finset (X ×ₗ Fin 2)),
      ‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)))
        (F i)) (S.map ⟨lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X),
          (strictMono_lexMap_toLex i).injective⟩)‖ * w i (univ.filter fun q ↦
          lexMap (fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)) q ∈ S.map ⟨lexMap fun x : X ↦
            (toLex (i, x) : Fin n ×ₗ X), (strictMono_lexMap_toLex i).injective⟩) =
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ * w i S :=
    fun i S ↦ by rw [hab i S, hω i S]
  have hKsW : ∀ l (a b : Fin n ×ₗ X), ‖if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n))
      then G (ofLex a).2 (ofLex b).2 else 0‖ * E (ofLex a).2 (ofLex b).2 ≠ 0 →
      s((ofLex a).1, (ofLex b).1) = s(c l, p l) :=
    fun l a b h ↦ hKs l a b (left_ne_zero_of_mul h)
  have hite : ∀ (P : Prop) [Decidable P] (g : ℂ), ‖(if P then g else (0 : ℂ))‖ ≤ ‖g‖ := by
    intro P _ g
    by_cases hP : P
    · exact (congrArg norm (ite_eq_left hP)).le
    · exact ((congrArg norm (ite_eq_right hP)).trans norm_zero).le.trans (norm_nonneg g)
  have hrowK : ∀ l (a : Fin n ×ₗ X),
      ∑ b ∈ univ.filter (fun b : Fin n ×ₗ X ↦ (ofLex b).1 = c l),
        ‖if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n)) then G (ofLex a).2 (ofLex b).2
          else 0‖ * E (ofLex a).2 (ofLex b).2 ≤ α := by
    intro l a
    rw [sum_filter_ofLex_fst_eq]
    refine le_trans (sum_le_sum fun z _ ↦ ?_) (hrow (ofLex a).2)
    simp only [ofLex_toLex]
    exact mul_le_mul_of_nonneg_right (hite _ _) (hE0 _ _)
  have hcolK : ∀ l (b : Fin n ×ₗ X),
      ∑ a ∈ univ.filter (fun a : Fin n ×ₗ X ↦ (ofLex a).1 = c l),
        ‖if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n)) then G (ofLex a).2 (ofLex b).2
          else 0‖ * E (ofLex a).2 (ofLex b).2 ≤ α := by
    intro l b
    rw [sum_filter_ofLex_fst_eq]
    refine le_trans (sum_le_sum fun z _ ↦ ?_) (hcol (ofLex b).2)
    simp only [ofLex_toLex]
    exact mul_le_mul_of_nonneg_right (hite _ _) (hE0 _ _)
  have hcfg : ∀ (k E' : Fin #T → ℝ), (∀ l, 0 ≤ k l) → ∀ P Pw : ℝ,
      ((∀ l, k l ≠ 0) → P ≤ (δ * ∏ l, E' l) * Pw) →
      (∏ l, k l) * P ≤ δ * ((∏ l, k l * E' l) * Pw) := by
    intro k E' hk P Pw h
    by_cases hk0 : ∀ l, k l ≠ 0
    · rw [prod_mul_distrib]
      calc (∏ l, k l) * P ≤ (∏ l, k l) * ((δ * ∏ l, E' l) * Pw) :=
            mul_le_mul_of_nonneg_left (h hk0) (prod_nonneg fun l _ ↦ hk l)
        _ = δ * ((∏ l, k l) * (∏ l, E' l) * Pw) := by ring
    · obtain ⟨l, hl⟩ := not_forall.1 hk0
      have hl : k l = 0 := not_not.1 hl
      have h1 : ∏ l, k l = 0 := prod_eq_zero (mem_univ l) hl
      have h2 : ∏ l, k l * E' l = 0 := prod_eq_zero (mem_univ l) (by rw [hl, zero_mul])
      simp only [h1, h2, zero_mul, mul_zero, le_refl]
  have hrec := sum_prod_mul_ite_prod_le_pow_mul_prod (fun a : Fin n ×ₗ X ↦ (ofLex a).1) hα ρ₀ _
    (fun i ↦ ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
      ((q - 1).descFactorial (#(univ.filter fun l ↦ c l = i ∨ p l = i) - 1) : ℝ) *
        (γ ^ (q - #(univ.filter fun l ↦ c l = i ∨ p l = i)) * M i q))
    (fun i ↦ sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hγ _) (hM0 i q)))
    (fun l (a b : Fin n ×ₗ X) ↦ ‖if s((ofLex a).1, (ofLex b).1) = (e l : Sym2 (Fin n)) then
      G (ofLex a).2 (ofLex b).2 else 0‖ * E (ofLex a).2 (ofLex b).2) c p
    (fun i R ↦ ∑ S ∈ univ.filter (R ⊆ ·), γ ^ #(S \ R) *
      (‖(Pi.basisFun ℂ ((Fin n ×ₗ X) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X))) (F i)) S‖ *
        w i (univ.filter fun q ↦ lexMap (fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)) q ∈ S)))
    (fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (hE0 _ _)) hKsW hrowK hcolK hc hcρ hp
    (fun i R ↦ sum_nonneg fun S _ ↦ mul_nonneg (pow_nonneg hγ _)
      (mul_nonneg (norm_nonneg _) (hw0 _ _))) le_rfl
    fun l u ↦ factorial_mul_sum_filter_mem_powersetCard_sum_filter_superset_le _ (hA (c l))
      (hAg (c l)) (haW (c l)) (habW (c l)) (hdpos l) hγ (hM0 (c l)) (hM (c l)) u
  have hlex0 : ∀ l : Fin #T → Fin n ×ₗ X, ∀ m, lexMap
      (fun x : X ↦ (toLex ((ofLex (l m)).1, x) : Fin n ×ₗ X))
      (toLex ((ofLex (l m)).2, (0 : Fin 2))) = toLex (l m, (0 : Fin 2)) := fun l m ↦ by
    simp only [lexMap, ofLex_toLex, Prod.mk.eta, toLex_ofLex]
  have hlex1 : ∀ l : Fin #T → Fin n ×ₗ X, ∀ m, lexMap
      (fun x : X ↦ (toLex ((ofLex (l m)).1, x) : Fin n ×ₗ X))
      (toLex ((ofLex (l m)).2, (1 : Fin 2))) = toLex (l m, (1 : Fin 2)) := fun l m ↦ by
    simp only [lexMap, ofLex_toLex, Prod.mk.eta, toLex_ofLex]
  refine (norm_replicaExpectation_list_prod_pairContraction_restrict_forestInterpolation_le
    (fun a : Fin n ×ₗ X ↦ (ofLex a).1)
    (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2) G
    (fun a : Fin n ×ₗ X ↦ (ofLex a).2) (fun a b ↦ rfl) hγ hG hx
    (mem_forestsOn.1 (mem_treesOn.1 hT).1).2 hy (fun l ↦ (e l : Sym2 (Fin n)))
    fun l ↦ mem_sym2_iff.2 fun a _ ↦ mem_univ a).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hrec hδ).trans (le_of_eq ?_))
  · rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    refine hcfg _ _ ?_ _ _ fun hK ↦ ?_
    · exact fun l ↦ norm_nonneg _
    split_ifs with hinj
    · rw [hV]
      refine le_trans (sum_filter_superset_list_prod_copies_le F hγ _ _) ?_
      refine le_trans (le_of_eq (prod_congr rfl fun i _ ↦
        (sum_pow_card_sdiff_inter_mul_eq (hsub i) _ γ _).symm)) ?_
      refine (prod_sum_le_mul_prod_sum_mul _ _ (fun i S ↦ w i (univ.filter fun q ↦
        lexMap (fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)) q ∈ S)) ?_
        (δ * ∏ l, E (ofLex (a l)).2 (ofLex (b l)).2) ?_).trans (le_of_eq ?_)
      · exact fun i S ↦ mul_nonneg (pow_nonneg hγ _) (norm_nonneg _)
      · intro U hU
        have hUi := fun i ↦ (mem_filter.1 (Fintype.mem_piFinset.1 hU i)).2
        refine (hW (fun l ↦ (ofLex (a l)).1) (fun l ↦ (ofLex (b l)).1)
          (fun l ↦ (ofLex (a l)).2) (fun l ↦ (ofLex (b l)).2) (fun v ↦ univ.filter fun q ↦
            lexMap (fun x : X ↦ (toLex (v, x) : Fin n ×ₗ X)) q ∈ U v)
          (fun l ↦ (hKs l (a l) (b l) (hK l)).trans (he l).symm) (fun l ↦ ?_)
          (fun l ↦ ?_)).trans_eq (mul_assoc _ _ _).symm
        · simp only [mem_filter, mem_univ, true_and]
          rw [hlex0 a l]
          exact hUi _ (mem_inter.2 ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ l)),
            mem_filter.2 ⟨mem_univ _, by simp only [ofLex_toLex]⟩⟩)
        · simp only [mem_filter, mem_univ, true_and]
          rw [hlex1 b l]
          exact hUi _ (mem_inter.2 ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ l)),
            mem_filter.2 ⟨mem_univ _, by simp only [ofLex_toLex]⟩⟩)
      · congr 1
        exact prod_congr rfl fun i _ ↦ sum_congr rfl fun S _ ↦ mul_assoc _ _ _
    · exact (mul_zero _).symm.le
  · congr 1
    rw [mul_assoc]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ ρ₀), ite_eq_left rfl]
    congr 1
    · rw [hdeg ρ₀]
      exact factorial_mul_sum_powersetCard_sum_filter_superset_eq_sum_map _ (hA ρ₀) (haW ρ₀)
        (habW ρ₀) _ γ
    · have himg : univ.image c = univ.erase ρ₀ := by
        rw [← hV, erase_insert]
        simp only [mem_image, mem_univ, true_and, not_exists]
        exact hcρ
      rw [← himg, prod_image hc.injOn]
      refine prod_congr rfl fun l _ ↦ ?_
      rw [ite_eq_right (hcρ l), hdeg]

open scoped Matrix.Norms.L2Operator in
/-- **The weighted tree sum of the connected tree functional.** Under the hypotheses of
`norm_replicaExpectation_copies_le_mul_pow_mul_prod`, with the lower bound `hW` at every spanning
tree and every enumeration of its edges, `n ≥ 2` and `δ ≥ 0`, for every root `ρ₀`,
`|T_n(F_1, …, F_n)| ≤ δ α^{n-1} (n - 2)! ∏_v ∑_{k=1}^{n-1} c_v(k) / (k - 1)!`. -/
theorem norm_connectedTree_le_mul_pow_mul_factorial_mul_prod (G : Matrix X X ℂ) {n : ℕ}
    (hn : 2 ≤ n) (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ) (hE0 : ∀ x z, 0 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (w : Fin n → Finset (X ×ₗ Fin 2) → ℝ) (hw0 : ∀ i S, 0 ≤ w i S) (ρ₀ : Fin n)
    (M : Fin n → ℕ → ℝ) (hM0 : ∀ i k, 0 ≤ M i k)
    (hM : ∀ i u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ * w i S ≤ M i k)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ T ∈ treesOn (univ : Finset (Fin n)), ∀ (eT : Fin #T ≃ T) (i j : Fin #T → Fin n)
      (x y : Fin #T → X) (S : Fin n → Finset (X ×ₗ Fin 2)),
      (∀ l, s(i l, j l) = (eT l : Sym2 (Fin n))) → (∀ l, toLex (x l, (0 : Fin 2)) ∈ S (i l)) →
      (∀ l, toLex (y l, (1 : Fin 2)) ∈ S (j l)) →
      1 ≤ δ * ((∏ l, E (x l) (y l)) * ∏ v, w v (S v))) :
    ‖connectedTree G e F‖ ≤ δ * α ^ (n - 1) * ((n - 2).factorial *
      ∏ v, ∑ k ∈ Icc 1 (n - 1), (if v = ρ₀ then
          ∑ S, ((#S).descFactorial k : ℝ) * (γ ^ (#S - k) *
            (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F v) S‖ * w v S))
        else ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
          ((q - 1).descFactorial (k - 1) : ℝ) * (γ ^ (q - k) * M v q)) /
            (k - 1).factorial) := by
  choose c p eT hcp using fun (T : Finset (Sym2 (Fin n))) (hT : T ∈ treesOn univ) ↦
    exists_equiv_removalOrder_of_mem_treesOn hT (mem_univ ρ₀)
  let e' : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ := fun σ ↦
    if h : σ ∈ treesOn univ then eT σ h else e σ
  have hc0 : ∀ (v : Fin n) (k : ℕ), 0 ≤ (if v = ρ₀ then
      ∑ S, ((#S).descFactorial k : ℝ) * (γ ^ (#S - k) *
        (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F v) S‖ * w v S))
      else ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
        ((q - 1).descFactorial (k - 1) : ℝ) * (γ ^ (q - k) * M v q)) := by
    intro v k
    split_ifs
    · exact sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) (mul_nonneg (norm_nonneg _) (hw0 _ _)))
    · exact sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) (hM0 v q))
  have hV : 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hn
  rw [connectedTree, replicaTreeSum_congr_enum _ _ _ e e', replicaTreeSum_eq_sum_setIntegral]
  refine le_trans (norm_sum_treesOn_le _ _ hc0 (mul_nonneg hδ (pow_nonneg hα (n - 1))) hV
    fun T hT ↦ ?_) (le_of_eq (by rw [Fintype.card_fin]))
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
    norm_replicaExpectation_copies_le_mul_pow_mul_prod G F hγ hα hG E hE0 hrow hcol w hw0 M hM0
      hM hT (eT T hT) hl hc hcρ hp hVT hδ (hW T hT (eT T hT))
      (y := Function.updateFinset 0 T h) fun m hm ↦ by
        simp only [Function.updateFinset, hm, ↓reduceDIte]
        exact ⟨hh.1 ⟨m, hm⟩, hh.2 ⟨m, hm⟩⟩
  rw [he']
  refine (norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.one_lt_top)
    key).trans (le_of_eq ?_)
  rw [measureReal_def, hvol, ENNReal.toReal_one, mul_one, hcard]
  exact (mul_assoc _ _ _).symm

open scoped Matrix.Norms.L2Operator in
/-- **The weighted tree bound of the connected tree functional.** The weights enter through the
lower bound `hW` at every spanning tree, every enumeration of its edges and every choice of the
contracted generators and of the sets of generators at the vertices; the norms are weighted
coefficient sums over the ordered monomials, and the supremum over a first argument is any bound
`M i p` uniform in that argument. For a covariance `G` on the generators of one copy with
`‖G‖ ≤ γ²` (`L²` operator norm), `γ ≥ 0`, an edge weight `E ≥ 0` with weighted row and column sums
`∑_y ‖G x y‖ E x y ≤ α`, vertex weights `w_i ≥ 0`, `δ ≥ 0` with `hW`, `n ≥ 2` elements `F_i`, a
root `ρ₀` and bounds `M i p ≥ 0` of `∑_{S ∋ u, #S = p} ‖(F i)_S‖ w_i(S)` for every generator `u`,
`|T_n(F_1, …, F_n)| ≤ δ (n - 2)! α^{n-1} N(F_{ρ₀}; w_{ρ₀}) ∏_{i ≠ ρ₀} ρ(F_i; w_i)` with
`N(F; w) = ∑_S #S (1 + γ)^{#S - 1} ‖F_S‖ w(S)` and
`ρ(F_i; w_i) = ∑_{p=1}^{#(X ×ₗ Fin 2)} (1 + γ)^{p-1} M i p`. -/
theorem norm_connectedTree_le_mul_factorial_mul_pow_mul (G : Matrix X X ℂ) {n : ℕ}
    (hn : 2 ≤ n) (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ) (hE0 : ∀ x z, 0 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (w : Fin n → Finset (X ×ₗ Fin 2) → ℝ) (hw0 : ∀ i S, 0 ≤ w i S) (ρ₀ : Fin n)
    (M : Fin n → ℕ → ℝ) (hM0 : ∀ i k, 0 ≤ M i k)
    (hM : ∀ i u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ * w i S ≤ M i k)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ T ∈ treesOn (univ : Finset (Fin n)), ∀ (eT : Fin #T ≃ T) (i j : Fin #T → Fin n)
      (x y : Fin #T → X) (S : Fin n → Finset (X ×ₗ Fin 2)),
      (∀ l, s(i l, j l) = (eT l : Sym2 (Fin n))) → (∀ l, toLex (x l, (0 : Fin 2)) ∈ S (i l)) →
      (∀ l, toLex (y l, (1 : Fin 2)) ∈ S (j l)) →
      1 ≤ δ * ((∏ l, E (x l) (y l)) * ∏ v, w v (S v))) :
    ‖connectedTree G e F‖ ≤ δ * ((n - 2).factorial * α ^ (n - 1) *
      ((∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) *
          (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) S‖ * w ρ₀ S)) *
        ∏ i ∈ univ.erase ρ₀, ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
          (1 + γ) ^ (q - 1) * M i q)) := by
  refine (norm_connectedTree_le_mul_pow_mul_factorial_mul_prod G hn e F hγ hα hG E hE0 hrow hcol
    w hw0 ρ₀ M hM0 hM hδ hW).trans ?_
  have hb : ∏ v, (if v = ρ₀ then
        ∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) *
          (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) S‖ * w ρ₀ S)
      else ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ (q - 1) * M v q) =
      (∑ S, (#S : ℝ) * (1 + γ) ^ (#S - 1) *
          (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) S‖ * w ρ₀ S)) *
        ∏ i ∈ univ.erase ρ₀, ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
          (1 + γ) ^ (q - 1) * M i q := by
    rw [← mul_prod_erase univ _ (mem_univ ρ₀), ite_eq_left rfl]
    congr 1
    exact prod_congr rfl fun v hv ↦ ite_eq_right (ne_of_mem_erase hv)
  rw [← hb, mul_assoc ((n - 2).factorial : ℝ) (α ^ (n - 1)),
    mul_left_comm ((n - 2).factorial : ℝ) (α ^ (n - 1)), ← mul_assoc δ (α ^ (n - 1))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun v _ ↦ ?_)
    fun v _ ↦ ?_) (Nat.cast_nonneg _)) (mul_nonneg hδ (pow_nonneg hα _))
  · refine sum_nonneg fun k _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)
    split_ifs
    · exact sum_nonneg fun S _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) (mul_nonneg (norm_nonneg _) (hw0 _ _)))
    · exact sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hγ _) (hM0 v q))
  · rcases eq_or_ne v ρ₀ with rfl | hv
    · simp only [↓reduceIte]
      exact sum_Icc_sum_descFactorial_mul_div_factorial_le hγ _
        (fun S ↦ mul_nonneg (norm_nonneg _) (hw0 _ S)) _
    · simp only [hv, ↓reduceIte]
      exact sum_Icc_sum_Icc_descFactorial_mul_div_factorial_le hγ _ (M v) (hM0 v) _

open scoped Matrix.Norms.L2Operator in
/-- **The weighted bound of the connected tree functional of one element**: for a covariance `G`
with `‖G‖ ≤ γ²`, `γ ≥ 0`, a weight `w ≥ 0` on the sets of generators and `δ ≥ 0` with
`1 ≤ δ w(S)` for every `S`, `|T_1(F)| ≤ δ ∑_S γ^{#S} ‖F_S‖ w(S)`. At `w = 1` and `δ = 1` this is
the Gram bound `|T_1(F)| ≤ ∑_S γ^{#S} ‖F_S‖` of the Gaussian expectation. -/
theorem norm_connectedTree_fin_one_le (G : Matrix X X ℂ)
    (e : ∀ σ : Finset (Sym2 (Fin 1)), Fin #σ ≃ σ)
    (F : Fin 1 → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ : ℝ} (hγ : 0 ≤ γ) (hG : ‖G‖ ≤ γ ^ 2)
    (w : Finset (X ×ₗ Fin 2) → ℝ) (hw0 : ∀ S, 0 ≤ w S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ S, 1 ≤ δ * w S) :
    ‖connectedTree G e F‖ ≤ δ * ∑ S, γ ^ #S *
      (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F 0) S‖ * w S) := by
  choose c p eT hcp using fun (T : Finset (Sym2 (Fin 1))) (hT : T ∈ treesOn univ) ↦
    exists_equiv_removalOrder_of_mem_treesOn hT (mem_univ (0 : Fin 1))
  let e' : ∀ σ : Finset (Sym2 (Fin 1)), Fin #σ ≃ σ := fun σ ↦
    if h : σ ∈ treesOn univ then eT σ h else e σ
  have hempty : ∀ T (hT : T ∈ treesOn (univ : Finset (Fin 1))), IsEmpty (Fin #T) :=
    fun T hT ↦ ⟨fun l ↦ (hcp T hT).2.2.1 l (Subsingleton.elim _ _)⟩
  have hcard : ∀ T (hT : T ∈ treesOn (univ : Finset (Fin 1))), #T = 0 := fun T hT ↦
    (Fintype.card_fin _).symm.trans (Fintype.card_eq_zero_iff.2 (hempty T hT))
  have hsum : ∀ f : Finset (Sym2 (Fin 1)) → ℂ, (∀ T ∈ treesOn (univ : Finset (Fin 1)), ‖f T‖ ≤
      δ * ∑ S, γ ^ #S * (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F 0) S‖ * w S)) →
      ‖∑ T ∈ treesOn (univ : Finset (Fin 1)), f T‖ ≤
        δ * ∑ S, γ ^ #S * (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F 0) S‖ * w S) := by
    intro f hf
    refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (mul_nonneg hδ (sum_nonneg fun S _ ↦ mul_nonneg
      (pow_nonneg hγ _) (mul_nonneg (norm_nonneg _) (hw0 S)))) ?_
    exact_mod_cast card_le_one.2 fun T hT T' hT' ↦
      (card_eq_zero.1 (hcard T hT)).trans (card_eq_zero.1 (hcard T' hT')).symm
  rw [connectedTree, replicaTreeSum_congr_enum _ _ _ e e', replicaTreeSum_eq_sum_setIntegral]
  refine hsum _ fun T hT ↦ ?_
  obtain ⟨hl, hc, hcρ, hp, hVT⟩ := hcp T hT
  have he' : e' T = eT T hT := dite_eq_left hT
  have := hempty T hT
  have hdeg0 : (ofEdges T).degree 0 = 0 := by
    rw [degree_ofEdges_eq_card_filter (eT T hT) hl (fun l ↦ isEmptyElim l) 0]
    exact card_eq_zero.2 (eq_empty_of_isEmpty _)
  have hvol : volume (Set.Icc (0 : T → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  have hW' : ∀ (i j : Fin #T → Fin 1) (x y : Fin #T → X) (S : Fin 1 → Finset (X ×ₗ Fin 2)),
      (∀ l, s(i l, j l) = (eT T hT l : Sym2 (Fin 1))) →
      (∀ l, toLex (x l, (0 : Fin 2)) ∈ S (i l)) → (∀ l, toLex (y l, (1 : Fin 2)) ∈ S (j l)) →
      1 ≤ δ * ((∏ _l : Fin #T, (0 : ℝ)) * ∏ v, w (S v)) := fun i j x y S _ _ _ ↦ by
    rw [Fintype.prod_empty (fun _ : Fin #T ↦ (0 : ℝ)), Fin.prod_univ_one, one_mul]
    exact hW (S 0)
  have key := fun (h : T → ℝ) (hh : h ∈ Set.Icc (0 : T → ℝ) 1) ↦
    norm_replicaExpectation_copies_le_mul_pow_mul_prod G F hγ le_rfl hG (fun _ _ ↦ 0)
      (fun _ _ ↦ le_rfl) (fun x ↦ by simp) (fun z ↦ by simp) (fun _ ↦ w) (fun _ ↦ hw0)
      (fun i _ ↦ ∑ S, ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ * w S)
      (fun i _ ↦ sum_nonneg fun S _ ↦ mul_nonneg (norm_nonneg _) (hw0 S))
      (fun i u k ↦ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun S _ _ ↦ mul_nonneg (norm_nonneg _) (hw0 S))
      hT (eT T hT) hl hc hcρ hp hVT hδ hW' (y := Function.updateFinset 0 T h) fun m hm ↦ by
        simp only [Function.updateFinset, hm, ↓reduceDIte]
        exact ⟨hh.1 ⟨m, hm⟩, hh.2 ⟨m, hm⟩⟩
  rw [he']
  refine (norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.one_lt_top)
    key).trans (le_of_eq ?_)
  rw [measureReal_def, hvol, ENNReal.toReal_one, mul_one, Fin.prod_univ_one, ite_eq_left rfl,
    hdeg0, hcard T hT, pow_zero, one_mul]
  simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]

open scoped Matrix.Norms.L2Operator in
/-- **The weighted tree bound for every number of elements.** The weights enter through the lower
bound `hW`; the norms are weighted coefficient sums over the ordered monomials with the factors
`(1 + γ)^p`, and the supremum over a first argument is any bound `M i p` uniform in that argument.
Under the hypotheses of `norm_connectedTree_le_mul_factorial_mul_pow_mul` with `n ≥ 1` in place of
`n ≥ 2`, and a vanishing constant coefficient of `F_{ρ₀}`,
`|T_n(F_1, …, F_n)| ≤ δ (n - 2)! α^{n-1} N(F_{ρ₀}; w_{ρ₀}) ∏_{i ≠ ρ₀} ρ(F_i; w_i)` with
`N(F; w) = ∑_S #S (1 + γ)^{#S} ‖F_S‖ w(S)` and
`ρ(F_i; w_i) = ∑_{p=1}^{#(X ×ₗ Fin 2)} (1 + γ)^p M i p`. For `n = 1` the bound reads
`|T_1(F)| ≤ δ N(F; w)`, which at `w = 1` and `δ = 1` is `N(F; 1)`. -/
theorem norm_connectedTree_le_mul_factorial_mul_pow_mul_one_add_pow (G : Matrix X X ℂ) {n : ℕ}
    (hn : 1 ≤ n) (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (E : X → X → ℝ) (hE0 : ∀ x z, 0 ≤ E x z)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * E x z ≤ α) (hcol : ∀ z, ∑ x, ‖G x z‖ * E x z ≤ α)
    (w : Fin n → Finset (X ×ₗ Fin 2) → ℝ) (hw0 : ∀ i S, 0 ≤ w i S) (ρ₀ : Fin n)
    (M : Fin n → ℕ → ℝ) (hM0 : ∀ i k, 0 ≤ M i k)
    (hM : ∀ i u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ * w i S ≤ M i k)
    (hF : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) ∅ = 0)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ T ∈ treesOn (univ : Finset (Fin n)), ∀ (eT : Fin #T ≃ T) (i j : Fin #T → Fin n)
      (x y : Fin #T → X) (S : Fin n → Finset (X ×ₗ Fin 2)),
      (∀ l, s(i l, j l) = (eT l : Sym2 (Fin n))) → (∀ l, toLex (x l, (0 : Fin 2)) ∈ S (i l)) →
      (∀ l, toLex (y l, (1 : Fin 2)) ∈ S (j l)) →
      1 ≤ δ * ((∏ l, E (x l) (y l)) * ∏ v, w v (S v))) :
    ‖connectedTree G e F‖ ≤ δ * ((n - 2).factorial * α ^ (n - 1) *
      ((∑ S, (#S : ℝ) * (1 + γ) ^ #S *
          (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) S‖ * w ρ₀ S)) *
        ∏ i ∈ univ.erase ρ₀, ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * M i q)) := by
  have h1γ : (1 : ℝ) ≤ 1 + γ := by linarith
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    obtain rfl : ρ₀ = 0 := Subsingleton.elim _ _
    have hmem : (∅ : Finset (Sym2 (Fin 1))) ∈ treesOn univ := by
      refine mem_treesOn.2 ⟨mem_forestsOn.2 ⟨empty_subset _, ?_⟩, fun a _ b _ ↦ ?_⟩
      · rw [ofEdges, coe_empty, fromEdgeSet_empty]
        exact isAcyclic_bot
      · obtain rfl := Subsingleton.elim a b
        exact Reachable.refl _
    have hW1 : ∀ S, 1 ≤ δ * w 0 S := fun S ↦ by
      have : IsEmpty (Fin #(∅ : Finset (Sym2 (Fin 1)))) := by
        rw [card_empty]
        infer_instance
      have h := hW ∅ hmem (Finset.equivFin ∅).symm (fun _ ↦ 0) (fun _ ↦ 0) isEmptyElim
        isEmptyElim (fun _ ↦ S) isEmptyElim isEmptyElim isEmptyElim
      simp only [Fintype.prod_empty, Fin.prod_univ_one, one_mul] at h
      exact h
    refine (norm_connectedTree_fin_one_le G e F hγ hG (w 0) (hw0 0) hδ hW1).trans ?_
    have hp1 : ∏ i ∈ univ.erase (0 : Fin 1), ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)),
        (1 + γ) ^ q * M i q = 1 :=
      prod_eq_one fun i hi ↦ absurd (Subsingleton.elim i 0) (ne_of_mem_erase hi)
    rw [hp1, mul_one]
    simp only [Nat.reduceSub, Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun S _ ↦ ?_) hδ
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [hF]
    · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (hw0 0 S))
      calc γ ^ #S ≤ (1 + γ) ^ #S := pow_le_pow_left₀ hγ (by linarith) _
        _ ≤ #S * (1 + γ) ^ #S :=
          le_mul_of_one_le_left (pow_nonneg (by linarith) _)
            (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hS.card_pos.ne'))
  · refine (norm_connectedTree_le_mul_factorial_mul_pow_mul G hn2 e F hγ hα hG E hE0 hrow hcol
      w hw0 ρ₀ M hM0 hM hδ hW).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
      (sum_le_sum fun S _ ↦ ?_) (prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ sum_le_sum fun q _ ↦ ?_)
      (prod_nonneg fun i _ ↦ ?_) (sum_nonneg fun S _ ↦ ?_))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα _))) hδ
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1γ (Nat.sub_le _ _)) (Nat.cast_nonneg _))
        (mul_nonneg (norm_nonneg _) (hw0 _ _))
    · exact sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans h1γ) _) (hM0 i q)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1γ (Nat.sub_le _ _)) (hM0 i q)
    · exact sum_nonneg fun q _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans h1γ) _) (hM0 i q)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans h1γ) _))
        (mul_nonneg (norm_nonneg _) (hw0 _ _))

open scoped Matrix.Norms.L2Operator in
/-- **The exponentially weighted tree bound.** The weights `w_i ≥ 0` and the distance `D` enter
through the lower bound `hW`; the norms are weighted coefficient sums over the ordered monomials
with the factors `(1 + γ)^p`. For a covariance `G` on the generators of one copy with `‖G‖ ≤ γ²`
(`L²` operator norm), `γ ≥ 0`, a function `d` on pairs of indices and a rate `ϑ₀` with
`∑_z ‖G x z‖ e^{ϑ₀ d(x, z)} ≤ α` and `∑_x ‖G x z‖ e^{ϑ₀ d(x, z)} ≤ α`, `n ≥ 1` elements, a root
`ρ₀` whose element has a vanishing constant coefficient, and `D` with
`e^{ϑ₀ D} ≤ ∏_v w_v(S_v) ∏_l e^{ϑ₀ d(x_l, y_l)}` at every spanning tree, every enumeration of its
edges and every choice of the contracted generators `(x_l, 0)`, `(y_l, 1)` and of sets `S_v`
containing them,
`|T_n(F_1, …, F_n)| ≤ e^{-ϑ₀ D} (n - 2)! α^{n-1} N(F_{ρ₀}; w_{ρ₀}) ∏_{i ≠ ρ₀} ρ(F_i; w_i)` with
`N(F; w) = ∑_S #S (1 + γ)^{#S} ‖F_S‖ w(S)` and `ρ(F_i; w_i) = ∑_p (1 + γ)^p M i p`. -/
theorem norm_connectedTree_le_exp_neg_mul (G : Matrix X X ℂ) {n : ℕ} (hn : 1 ≤ n)
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α)
    (hG : ‖G‖ ≤ γ ^ 2) (d : X → X → ℝ) (ϑ₀ : ℝ)
    (hrow : ∀ x, ∑ z, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (hcol : ∀ z, ∑ x, ‖G x z‖ * Real.exp (ϑ₀ * d x z) ≤ α)
    (w : Fin n → Finset (X ×ₗ Fin 2) → ℝ) (hw0 : ∀ i S, 0 ≤ w i S) (ρ₀ : Fin n)
    (M : Fin n → ℕ → ℝ) (hM0 : ∀ i k, 0 ≤ M i k)
    (hM : ∀ i u k, ∑ S ∈ univ.filter (fun S ↦ u ∈ S ∧ #S = k),
      ‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F i) S‖ * w i S ≤ M i k)
    (hF : (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) ∅ = 0) (D : ℝ)
    (hW : ∀ T ∈ treesOn (univ : Finset (Fin n)), ∀ (eT : Fin #T ≃ T) (i j : Fin #T → Fin n)
      (x y : Fin #T → X) (S : Fin n → Finset (X ×ₗ Fin 2)),
      (∀ l, s(i l, j l) = (eT l : Sym2 (Fin n))) → (∀ l, toLex (x l, (0 : Fin 2)) ∈ S (i l)) →
      (∀ l, toLex (y l, (1 : Fin 2)) ∈ S (j l)) →
      Real.exp (ϑ₀ * D) ≤ (∏ v, w v (S v)) * ∏ l, Real.exp (ϑ₀ * d (x l) (y l))) :
    ‖connectedTree G e F‖ ≤ Real.exp (-(ϑ₀ * D)) * ((n - 2).factorial * α ^ (n - 1) *
      ((∑ S, (#S : ℝ) * (1 + γ) ^ #S *
          (‖(Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (F ρ₀) S‖ * w ρ₀ S)) *
        ∏ i ∈ univ.erase ρ₀, ∑ q ∈ Icc 1 (Fintype.card (X ×ₗ Fin 2)), (1 + γ) ^ q * M i q)) :=
  norm_connectedTree_le_mul_factorial_mul_pow_mul_one_add_pow G hn e F hγ hα hG
    (fun x z ↦ Real.exp (ϑ₀ * d x z)) (fun _ _ ↦ (Real.exp_pos _).le) hrow hcol w hw0 ρ₀ M hM0
    hM hF (Real.exp_pos _).le fun T hT eT i j x y S h1 h2 h3 ↦ by
      calc (1 : ℝ) = Real.exp (-(ϑ₀ * D)) * Real.exp (ϑ₀ * D) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ Real.exp (-(ϑ₀ * D)) * ((∏ v, w v (S v)) * ∏ l, Real.exp (ϑ₀ * d (x l) (y l))) :=
            mul_le_mul_of_nonneg_left (hW T hT eT i j x y S h1 h2 h3) (Real.exp_pos _).le
        _ = Real.exp (-(ϑ₀ * D)) * ((∏ l, Real.exp (ϑ₀ * d (x l) (y l))) * ∏ v, w v (S v)) := by
            rw [mul_comm (∏ v, w v (S v))]

end Copies

end ExteriorAlgebra
