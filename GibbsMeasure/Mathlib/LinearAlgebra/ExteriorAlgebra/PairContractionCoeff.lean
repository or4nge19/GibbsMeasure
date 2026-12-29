/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PairContraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin

/-!
# Coefficients of left derivatives and of second-order contractions

For a basis `b` of `M` indexed by a finite linearly ordered type, write `y_T` for the coefficient
of `y` at the ordered monomial `b_T` of `Basis.ExteriorAlgebra`. The left derivative
`∂_q = contractLeft (b.coord q)` removes the generator `q`:

* `basis_repr_contractLeft_coord`: `(∂_q y)_T = 0` for `q ∈ T`, and
  `(∂_q y)_T = (-1) ^ #{i ∈ T | i < q} y_{T ∪ {q}}` for `q ∉ T`;
* `sum_filter_superset_contractLeft_coord`: for a set `R` of generators already required and a
  weight `γ` per further generator, `∑_{T ⊇ R} γ^{#(T \ R)} ‖(∂_q y)_T‖` is `0` for `q ∈ R` and
  `∑_{U ⊇ R ∪ {q}} γ^{#(U \ (R ∪ {q}))} ‖y_U‖` for `q ∉ R`.

For the second-order contraction `Δ_C = ∑_{a, b} C a b ∂_{ψ̄_b} ∂_{ψ_a}` (`pairContraction`) on the
generators `ψ_a = (a, 0)`, `ψ̄_b = (b, 1)`:

* `sum_filter_superset_pairContraction_le`: one contraction requires the two generators
  `ψ_a`, `ψ̄_b`, with weight `‖C a b‖`;
* `sum_filter_superset_list_prod_pairContraction_le` (**the degree count of a product of
  contractions**): `Δ_{C_0} ⋯ Δ_{C_{k-1}}` requires `2k` distinct generators
  `ψ_{a 0}, …, ψ_{a (k-1)}, ψ̄_{b 0}, …, ψ̄_{b (k-1)}` (`a`, `b` injective) off `R`, with weight
  `∏_l ‖C_l (a l) (b l)‖`, and leaves `γ` for each of the remaining generators of the monomial.

## Searches

`contractLeft_basis` (the derivative of a basis monomial, with its sign) is in `Berezin.lean`;
declaration search at the carrier head for `repr` with `contractLeft` and for `pairContraction`
with `repr`, `coeff` or `weightedCoeffNorm`: no hit.
-/

@[expose] public section

open Finset Module

namespace ExteriorAlgebra

section Coord

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite I] [LinearOrder I]

/-- **The coefficients of a left derivative**: `(∂_q y)_T` is `0` if `q ∈ T` and
`(-1) ^ #{i ∈ T | i < q} y_{T ∪ {q}}` if `q ∉ T`, where `∂_q = contractLeft (b.coord q)` and
`y_T` is the coefficient at the ordered monomial `b_T`. -/
theorem basis_repr_contractLeft_coord (b : Basis I R M) (q : I) (y : ExteriorAlgebra R M)
    (T : Finset I) :
    b.ExteriorAlgebra.repr (CliffordAlgebra.contractLeft (b.coord q) y) T =
      if q ∈ T then 0 else
        (-1 : R) ^ #{i ∈ T | i < q} * b.ExteriorAlgebra.repr y (insert q T) := by
  have := Fintype.ofFinite I
  have hkey : ∀ S : Finset I, b.ExteriorAlgebra.repr
      (CliffordAlgebra.contractLeft (b.coord q) (b.ExteriorAlgebra S)) T =
      if q ∈ S ∧ S.erase q = T then (-1 : R) ^ #{i ∈ S | i < q} else 0 := fun S ↦ by
    rw [contractLeft_basis]
    by_cases hS : q ∈ S
    · rw [ite_eq_left hS, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul]
      by_cases hT : S.erase q = T
      · have h : q ∈ S ∧ S.erase q = T := ⟨hS, hT⟩
        rw [ite_eq_left hT, ite_eq_left h, mul_one]
      · have h : ¬ (q ∈ S ∧ S.erase q = T) := fun h ↦ hT h.2
        rw [ite_eq_right hT, ite_eq_right h, mul_zero]
    · have h : ¬ (q ∈ S ∧ S.erase q = T) := fun h ↦ hS h.1
      rw [ite_eq_right hS, ite_eq_right h, map_zero, Finsupp.zero_apply]
  have hy := b.ExteriorAlgebra.sum_repr y
  have hlin : b.ExteriorAlgebra.repr (CliffordAlgebra.contractLeft (b.coord q) y) T =
      ∑ S, b.ExteriorAlgebra.repr y S * b.ExteriorAlgebra.repr
        (CliffordAlgebra.contractLeft (b.coord q) (b.ExteriorAlgebra S)) T := by
    conv_lhs => rw [← hy]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  simp only [hkey]
  by_cases hq : q ∈ T
  · rw [ite_eq_left hq]
    refine sum_eq_zero fun S _ ↦ ?_
    have h : ¬ (q ∈ S ∧ S.erase q = T) := fun h ↦ notMem_erase q S (by rw [h.2]; exact hq)
    rw [ite_eq_right h, mul_zero]
  · rw [ite_eq_right hq, sum_eq_single (insert q T)]
    · have h : q ∈ insert q T ∧ (insert q T).erase q = T := ⟨mem_insert_self q T, erase_insert hq⟩
      rw [ite_eq_left h, filter_insert, ite_eq_right (lt_irrefl q), mul_comm]
    · intro S _ hS
      have h : ¬ (q ∈ S ∧ S.erase q = T) := fun h ↦ hS (by rw [← h.2, insert_erase h.1])
      rw [ite_eq_right h, mul_zero]
    · intro h
      exact absurd (mem_univ _) h

end Coord

section Norm

variable {R M I : Type*} [NormedCommRing R] [NormMulClass R] [NormOneClass R] [AddCommGroup M]
  [Module R M] [Fintype I] [LinearOrder I]

omit [Fintype I] in
/-- **The norms of the coefficients of a left derivative**: `‖(∂_q y)_T‖` is `0` if `q ∈ T` and
`‖y_{T ∪ {q}}‖` if `q ∉ T`. -/
theorem norm_basis_repr_contractLeft_coord [Finite I] (b : Basis I R M) (q : I)
    (y : ExteriorAlgebra R M) (T : Finset I) :
    ‖b.ExteriorAlgebra.repr (CliffordAlgebra.contractLeft (b.coord q) y) T‖ =
      if q ∈ T then 0 else ‖b.ExteriorAlgebra.repr y (insert q T)‖ := by
  rw [basis_repr_contractLeft_coord]
  split_ifs
  · exact norm_zero
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- **A left derivative requires its generator**: for a set `R₀` of generators,
`∑_{T ⊇ R₀} γ^{#(T \ R₀)} ‖(∂_q y)_T‖` is `0` if `q ∈ R₀`, and otherwise
`∑_{U ⊇ R₀ ∪ {q}} γ^{#(U \ (R₀ ∪ {q}))} ‖y_U‖`, through `T ↦ T ∪ {q}`. -/
theorem sum_filter_superset_contractLeft_coord (b : Basis I R M) (γ : ℝ) (q : I)
    (R₀ : Finset I) (y : ExteriorAlgebra R M) :
    ∑ T ∈ univ.filter (R₀ ⊆ ·), γ ^ #(T \ R₀) *
        ‖b.ExteriorAlgebra.repr (CliffordAlgebra.contractLeft (b.coord q) y) T‖ =
      if q ∈ R₀ then 0 else ∑ U ∈ univ.filter (insert q R₀ ⊆ ·),
        γ ^ #(U \ insert q R₀) * ‖b.ExteriorAlgebra.repr y U‖ := by
  simp_rw [norm_basis_repr_contractLeft_coord]
  split_ifs with hq
  · refine sum_eq_zero fun T hT ↦ ?_
    rw [ite_eq_left ((mem_filter.1 hT).2 hq), mul_zero]
  · have h1 : ∑ T ∈ univ.filter (R₀ ⊆ ·), γ ^ #(T \ R₀) *
        (if q ∈ T then 0 else ‖b.ExteriorAlgebra.repr y (insert q T)‖) =
        ∑ T ∈ univ.filter (fun T ↦ R₀ ⊆ T ∧ q ∉ T), γ ^ #(T \ R₀) *
          ‖b.ExteriorAlgebra.repr y (insert q T)‖ := by
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun T _ ↦ ?_
      by_cases h1 : R₀ ⊆ T <;> by_cases h2 : q ∈ T <;> simp [h1, h2]
    rw [h1]
    refine sum_nbij' (fun T ↦ insert q T) (fun U ↦ U.erase q) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      exact insert_subset_insert q hT.1
    · intro U hU
      simp only [mem_filter, mem_univ, true_and] at hU ⊢
      refine ⟨fun x hx ↦ mem_erase.2 ⟨fun h ↦ hq (h ▸ hx), hU (mem_insert_of_mem hx)⟩,
        notMem_erase q U⟩
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      exact erase_insert hT.2
    · intro U hU
      simp only [mem_filter, mem_univ, true_and] at hU
      exact insert_erase (hU (mem_insert_self q R₀))
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      have hset : insert q T \ insert q R₀ = T \ R₀ := by
        ext x
        simp only [mem_sdiff, mem_insert, not_or]
        constructor
        · rintro ⟨h1 | h1, h2, h3⟩
          · exact absurd h1 h2
          · exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨Or.inr h1, fun h ↦ hT.2 (by rw [← h]; exact h1), h3⟩
      rw [hset]

end Norm

section Contraction

variable {R κ : Type*} [NormedCommRing R] [NormMulClass R] [NormOneClass R] [Fintype κ]
  [LinearOrder κ]

omit [NormMulClass R] [NormOneClass R] in
/-- The coordinate functionals of the standard basis are the projections. -/
theorem pi_basisFun_coord_eq_proj {η : Type*} [Finite η] (q : η) :
    (Pi.basisFun R η).coord q = (LinearMap.proj q : Module.Dual R (η → R)) := by
  ext v
  simp [Basis.coord_apply]

/-- **One second-order contraction requires two generators**: with `ψ_a = (a, 0)`,
`ψ̄_b = (b, 1)` and `γ ≥ 0`, `∑_{T ⊇ R₀} γ^{#(T \ R₀)} ‖(Δ_C z)_T‖` is at most the sum over
`a`, `b` with `ψ_a, ψ̄_b ∉ R₀` of `‖C a b‖ ∑_{U ⊇ Q} γ^{#(U \ Q)} ‖z_U‖`,
`Q = R₀ ∪ {ψ_a, ψ̄_b}`, the coefficients taken in the ordered-monomial basis of the standard
basis. -/
theorem sum_filter_superset_pairContraction_le (C : Matrix κ κ R) {γ : ℝ} (hγ : 0 ≤ γ)
    (R₀ : Finset (κ ×ₗ Fin 2)) (z : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    ∑ T ∈ univ.filter (R₀ ⊆ ·), γ ^ #(T \ R₀) *
        ‖(Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (pairContraction C z) T‖ ≤
      ∑ a, ∑ b, ‖C a b‖ *
        (if toLex (a, (0 : Fin 2)) ∉ R₀ ∧ toLex (b, (1 : Fin 2)) ∉ R₀ then
          ∑ U ∈ univ.filter (insert (toLex (a, 0)) (insert (toLex (b, 1)) R₀) ⊆ ·),
            γ ^ #(U \ insert (toLex (a, 0)) (insert (toLex (b, 1)) R₀)) *
              ‖(Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra.repr z U‖ else 0) := by
  set B := Pi.basisFun R (κ ×ₗ Fin 2) with hB
  set D : κ → κ → ExteriorAlgebra R (κ ×ₗ Fin 2 → R) := fun a b ↦
    CliffordAlgebra.contractLeft (B.coord (toLex (b, 1)))
      (CliffordAlgebra.contractLeft (B.coord (toLex (a, 0))) z) with hD
  have hrepr : ∀ T, B.ExteriorAlgebra.repr (pairContraction C z) T =
      ∑ a, ∑ b, C a b * B.ExteriorAlgebra.repr (D a b) T := fun T ↦ by
    rw [pairContraction_apply]
    simp only [hD, hB, pi_basisFun_coord_eq_proj, map_sum, map_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hswap : ∀ (F : Finset (Finset (κ ×ₗ Fin 2))) (φ : Finset (κ ×ₗ Fin 2) → κ → κ → ℝ),
      ∑ T ∈ F, ∑ a, ∑ b, φ T a b = ∑ a, ∑ b, ∑ T ∈ F, φ T a b := fun F φ ↦ by
    rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_comm
  calc ∑ T ∈ univ.filter (R₀ ⊆ ·), γ ^ #(T \ R₀) * ‖B.ExteriorAlgebra.repr (pairContraction C z) T‖
      ≤ ∑ T ∈ univ.filter (R₀ ⊆ ·), ∑ a, ∑ b,
          γ ^ #(T \ R₀) * (‖C a b‖ * ‖B.ExteriorAlgebra.repr (D a b) T‖) := by
        refine sum_le_sum fun T _ ↦ ?_
        rw [hrepr]
        calc γ ^ #(T \ R₀) * ‖∑ a, ∑ b, C a b * B.ExteriorAlgebra.repr (D a b) T‖
            ≤ γ ^ #(T \ R₀) * ∑ a, ∑ b, ‖C a b‖ * ‖B.ExteriorAlgebra.repr (D a b) T‖ := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ _)
              refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
              refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
              exact norm_mul_le _ _
          _ = ∑ a, ∑ b, γ ^ #(T \ R₀) * (‖C a b‖ * ‖B.ExteriorAlgebra.repr (D a b) T‖) := by
              simp only [mul_sum]
    _ = ∑ a, ∑ b, ∑ T ∈ univ.filter (R₀ ⊆ ·),
          γ ^ #(T \ R₀) * (‖C a b‖ * ‖B.ExteriorAlgebra.repr (D a b) T‖) := hswap _ _
    _ = ∑ a, ∑ b, ‖C a b‖ * ∑ T ∈ univ.filter (R₀ ⊆ ·),
          γ ^ #(T \ R₀) * ‖B.ExteriorAlgebra.repr (D a b) T‖ := by
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun T _ ↦ by ring
    _ = _ := by
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
        congr 1
        simp only [hD]
        rw [sum_filter_superset_contractLeft_coord]
        have hne : (toLex (a, (0 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (b, 1) := by
          intro h
          have := congrArg (fun p ↦ (ofLex p).2) h
          simp at this
        by_cases hb : (toLex (b, (1 : Fin 2)) : κ ×ₗ Fin 2) ∈ R₀
        · have h2 : ¬ ((toLex (a, (0 : Fin 2)) : κ ×ₗ Fin 2) ∉ R₀ ∧
              (toLex (b, (1 : Fin 2)) : κ ×ₗ Fin 2) ∉ R₀) := fun h ↦ h.2 hb
          rw [ite_eq_left hb, ite_eq_right h2]
        · rw [ite_eq_right hb, sum_filter_superset_contractLeft_coord]
          by_cases ha : (toLex (a, (0 : Fin 2)) : κ ×ₗ Fin 2) ∈ R₀
          · have h1 : (toLex (a, (0 : Fin 2)) : κ ×ₗ Fin 2) ∈ insert (toLex (b, 1)) R₀ :=
              mem_insert_of_mem ha
            have h2 : ¬ ((toLex (a, (0 : Fin 2)) : κ ×ₗ Fin 2) ∉ R₀ ∧
                (toLex (b, (1 : Fin 2)) : κ ×ₗ Fin 2) ∉ R₀) := fun h ↦ h.1 ha
            rw [ite_eq_left h1, ite_eq_right h2]
          · have h1 : (toLex (a, (0 : Fin 2)) : κ ×ₗ Fin 2) ∉ insert (toLex (b, 1)) R₀ := by
              rw [mem_insert, not_or]
              exact ⟨hne, ha⟩
            have h2 : (toLex (a, (0 : Fin 2)) : κ ×ₗ Fin 2) ∉ R₀ ∧
                (toLex (b, (1 : Fin 2)) : κ ×ₗ Fin 2) ∉ R₀ := ⟨ha, hb⟩
            rw [ite_eq_right h1, ite_eq_left h2]

/-- **The degree count of a product of second-order contractions**: for matrices
`C 0, …, C (k-1)`, a set `R₀` of generators and `γ ≥ 0`,
`∑_{T ⊇ R₀} γ^{#(T \ R₀)} ‖((Δ_{C 0} ⋯ Δ_{C (k-1)}) z)_T‖` is at most the sum over `a b : Fin k → κ`
of `∏_l ‖C l (a l) (b l)‖` times, when `a` and `b` are injective and the generators
`ψ_{a l} = (a l, 0)`, `ψ̄_{b l} = (b l, 1)` avoid `R₀`,
`∑_{U ⊇ Q} γ^{#(U \ Q)} ‖z_U‖` with `Q = R₀ ∪ {ψ_{a l}} ∪ {ψ̄_{b l}}`, and `0` otherwise: each
contraction takes one new `ψ` and one new `ψ̄`. -/
theorem sum_filter_superset_list_prod_pairContraction_le {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ {k : ℕ} (C : Fin k → Matrix κ κ R) (R₀ : Finset (κ ×ₗ Fin 2))
      (z : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)),
      ∑ T ∈ univ.filter (R₀ ⊆ ·), γ ^ #(T \ R₀) *
          ‖(Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
            ((List.ofFn fun l ↦ pairContraction (C l)).prod z) T‖ ≤
        ∑ a : Fin k → κ, ∑ b : Fin k → κ, (∏ l, ‖C l (a l) (b l)‖) *
          (if Function.Injective a ∧ Function.Injective b ∧
              ∀ l, toLex (a l, (0 : Fin 2)) ∉ R₀ ∧ toLex (b l, (1 : Fin 2)) ∉ R₀ then
            ∑ U ∈ univ.filter (R₀ ∪ univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
                univ.image (fun l ↦ toLex (b l, (1 : Fin 2))) ⊆ ·),
              γ ^ #(U \ (R₀ ∪ univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
                univ.image (fun l ↦ toLex (b l, (1 : Fin 2))))) *
                ‖(Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra.repr z U‖ else 0)
  | 0, C, R₀, z => by
    have hc : ∀ a b : Fin 0 → κ, Function.Injective a ∧ Function.Injective b ∧
        ∀ l, toLex (a l, (0 : Fin 2)) ∉ R₀ ∧ toLex (b l, (1 : Fin 2)) ∉ R₀ := fun a b ↦
      ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
        fun l ↦ l.elim0⟩
    rw [Fintype.sum_unique, Fintype.sum_unique, ite_eq_left (hc _ _)]
    simp
  | k + 1, C, R₀, z => by
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    refine (sum_filter_superset_pairContraction_le (C 0) hγ R₀ _).trans ?_
    have hcons : ∀ F : (Fin (k + 1) → κ) → ℝ,
        ∑ a, F a = ∑ a₀, ∑ a' : Fin k → κ, F (Fin.cons a₀ a') := fun F ↦ by
      rw [← (Fin.consEquiv fun _ ↦ κ).sum_comp, Fintype.sum_prod_type]
      rfl
    have hnn : ∀ (a b : Fin (k + 1) → κ) (P : Prop) [Decidable P], 0 ≤ (∏ l, ‖C l (a l) (b l)‖) *
        (if P then ∑ U ∈ univ.filter (R₀ ∪ univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
                univ.image (fun l ↦ toLex (b l, (1 : Fin 2))) ⊆ ·),
              γ ^ #(U \ (R₀ ∪ univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
                univ.image (fun l ↦ toLex (b l, (1 : Fin 2))))) *
                ‖(Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra.repr z U‖ else 0) := by
      intro a b P _
      refine mul_nonneg (prod_nonneg fun _ _ ↦ norm_nonneg _) ?_
      split_ifs
      · exact sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hγ _) (norm_nonneg _)
      · exact le_rfl
    simp only [hcons]
    refine sum_le_sum fun a₀ _ ↦ ?_
    refine le_trans ?_ (le_of_eq sum_comm)
    refine sum_le_sum fun b₀ _ ↦ ?_
    by_cases h0 : toLex (a₀, (0 : Fin 2)) ∉ R₀ ∧ toLex (b₀, (1 : Fin 2)) ∉ R₀
    · rw [ite_eq_left h0]
      refine (mul_le_mul_of_nonneg_left (sum_filter_superset_list_prod_pairContraction_le hγ
        (fun l ↦ C l.succ) (insert (toLex (a₀, 0)) (insert (toLex (b₀, 1)) R₀)) z)
        (norm_nonneg _)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun a' _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun b' _ ↦ ?_
      by_cases hc : Function.Injective a' ∧ Function.Injective b' ∧
          ∀ l, toLex (a' l, (0 : Fin 2)) ∉ insert (toLex (a₀, 0)) (insert (toLex (b₀, 1)) R₀) ∧
            toLex (b' l, (1 : Fin 2)) ∉ insert (toLex (a₀, 0)) (insert (toLex (b₀, 1)) R₀)
      · obtain ⟨ha', hb', hl⟩ := id hc
        have hcc : Function.Injective (Fin.cons a₀ a' : Fin (k + 1) → κ) ∧
            Function.Injective (Fin.cons b₀ b' : Fin (k + 1) → κ) ∧
            ∀ l, toLex ((Fin.cons a₀ a' : Fin (k + 1) → κ) l, (0 : Fin 2)) ∉ R₀ ∧
              toLex ((Fin.cons b₀ b' : Fin (k + 1) → κ) l, (1 : Fin 2)) ∉ R₀ := by
          refine ⟨Fin.cons_injective_iff.2 ⟨?_, ha'⟩, Fin.cons_injective_iff.2 ⟨?_, hb'⟩, ?_⟩
          · rintro ⟨l, hl'⟩
            exact (hl l).1 (by rw [hl']; exact mem_insert_self _ _)
          · rintro ⟨l, hl'⟩
            exact (hl l).2 (by rw [hl']; exact mem_insert_of_mem (mem_insert_self _ _))
          · intro l
            refine Fin.cases ?_ (fun l ↦ ?_) l
            · simpa only [Fin.cons_zero] using h0
            · simp only [Fin.cons_succ]
              exact ⟨fun h ↦ (hl l).1 (mem_insert_of_mem (mem_insert_of_mem h)),
                fun h ↦ (hl l).2 (mem_insert_of_mem (mem_insert_of_mem h))⟩
        have hset : R₀ ∪ univ.image (fun l ↦ toLex ((Fin.cons a₀ a' : Fin (k + 1) → κ) l,
            (0 : Fin 2))) ∪ univ.image (fun l ↦ toLex ((Fin.cons b₀ b' : Fin (k + 1) → κ) l,
            (1 : Fin 2))) = insert (toLex (a₀, 0)) (insert (toLex (b₀, 1)) R₀) ∪
            univ.image (fun l ↦ toLex (a' l, (0 : Fin 2))) ∪
            univ.image (fun l ↦ toLex (b' l, (1 : Fin 2))) := by
          ext q
          simp only [mem_union, mem_insert, mem_image, mem_univ, true_and, Fin.exists_fin_succ,
            Fin.cons_zero, Fin.cons_succ, @eq_comm _ q]
          tauto
        rw [ite_eq_left hc, ite_eq_left hcc, hset, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact le_of_eq (by ring)
      · rw [ite_eq_right hc, mul_zero, mul_zero]
        exact hnn _ _ _
    · rw [ite_eq_right h0, mul_zero]
      exact sum_nonneg fun a' _ ↦ sum_nonneg fun b' _ ↦ hnn _ _ _

end Contraction

end ExteriorAlgebra
