/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReplicaGaussianGram
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PairContractionCoeff

/-!
# The Gram bound of the replicated Gaussian for every monomial and every element

At a forest interpolation point `s^K` (a forest `K`, weights in `[0, 1]` on `K`) the replicated
covariance `C(s^K) a b = s^K_{r a, r b} G a b` with `G a b = ⟪f a, g b⟫` is a Gram kernel, and
Wick's theorem in determinant form bounds the Gaussian expectation of a separated monomial
`ψ_{x 1} ⋯ ψ_{x k} ψ̄_{z 1} ⋯ ψ̄_{z k}` by `∏ₐ ‖f (x a)‖ ‖g (z a)‖`
(`norm_replicaExpectation_ofFn_append_forestInterpolation_le`). This file removes the two
restrictions of that statement and passes to every element:

* `exists_ofFn_single_eq_ofFn_append_comp_perm`: every finite family of generators
  `ψ` or `ψ̄` is a permutation of a separated family;
* `norm_replicaExpectation_ofFn_forestInterpolation_le`: **the Gram bound in every order**: the
  expectation of `∏ⱼ e (t j, c j)` has norm at most `∏ⱼ ‖f (t j)‖` or `‖g (t j)‖` (as `c j` is
  `0` or `1`) when the family has as many `ψ` as `ψ̄`, and vanishes otherwise;
* `norm_replicaExpectation_ofFn_forestInterpolation_le_pow`: if `‖f‖ ≤ A`, `‖g‖ ≤ B` and
  `A B ≤ γ²`, a monomial of degree `m` has expectation of norm at most `γ ^ m`;
* `norm_replicaExpectation_basis_forestInterpolation_le`: the same for the ordered monomials
  `b_S` of the basis `Basis.ExteriorAlgebra`, `≤ γ ^ #S`;
* `norm_replicaExpectation_forestInterpolation_le_weightedCoeffNorm`: **for every element** `x`,
  `‖⟨x⟩_{C(s^K)}‖ ≤ ∑_S ‖x_S‖ γ^{#S}`, the weighted coefficient norm with the constant weight `γ`;
* `norm_replicaExpectation_forestInterpolation_le_weightedCoeffNorm_of_l2_opNorm_le`: the
  same with the Gram vectors `f a = δ_{π a}`, `g b = G₀ δ_{π b}` of a covariance
  `G a b = G₀ (π a) (π b)` with `‖G₀‖ ≤ γ²` in the `L²` operator norm;
* `norm_replicaExpectation_list_prod_pairContraction_forestInterpolation_le` (**the residual
  bound of a product of contractions**): `‖⟨Δ_{C 0} ⋯ Δ_{C (k-1)} x⟩_{C(s^K)}‖` is at most the
  sum over injective `a b : Fin k → κ` of `∏_l ‖C l (a l) (b l)‖ ∑_{U ⊇ Q} γ^{#(U \ Q)} ‖x_U‖`,
  `Q` the `2k` contracted generators: each uncontracted generator costs `γ`.

None of these needs the interpolated covariance to be invertible.

## Searches

Declaration search at the carrier head for `forestInterpolation` with `norm` (hits
`norm_replicaExpectation_ofFn_append_forestInterpolation_le` and its `_pow` form, separated
monomials with as many `ψ` as `ψ̄` only, and `norm_det_forestInterpolation_mul_inner_le`) and for
`weightedCoeffNorm` with `replicaExpectation` or `Gaussian` (no hit).
-/

@[expose] public section

open Finset SimpleGraph Module

namespace ExteriorAlgebra

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

omit [Fintype κ] in
/-- **Every family of generators is a permutation of a separated family**: for a family
`e (t j, c j)` of generators (`c j = 0` for `ψ`, `1` for `ψ̄`) there are `x : Fin k → κ`,
`z : Fin l → κ` with `k = #{j | c j = 0}`, `l = #{j | c j = 1}` and a permutation `σ` of
`Fin (k + l)` such that the family is `(ψ_{x 1}, …, ψ_{x k}, ψ̄_{z 1}, …, ψ̄_{z l}) ∘ σ`, and
products of weights over the family split accordingly. -/
theorem exists_ofFn_single_eq_ofFn_append_comp_perm {m : ℕ} (t : Fin m → κ) (c : Fin m → Fin 2) :
    ∃ (k l : ℕ) (x : Fin k → κ) (z : Fin l → κ) (σ : Equiv.Perm (Fin (k + l))),
      #{j | c j = 0} = k ∧ #{j | c j = 1} = l ∧
      (List.ofFn fun j ↦ (Pi.single (toLex (t j, c j)) 1 : κ ×ₗ Fin 2 → ℂ)) =
        List.ofFn ((Fin.append (fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → ℂ))
          fun b ↦ (Pi.single (toLex (z b, 1)) 1 : κ ×ₗ Fin 2 → ℂ)) ∘ σ) ∧
      ∀ w₀ w₁ : κ → ℝ, ∏ j, (if c j = 0 then w₀ (t j) else w₁ (t j)) =
        (∏ a, w₀ (x a)) * ∏ b, w₁ (z b) := by
  have h01 : ∀ j, ¬ c j = 0 ↔ c j = 1 := fun j ↦
    ⟨Fin.eq_one_of_ne_zero _, fun h ↦ by rw [h]; exact one_ne_zero⟩
  set eP := Fintype.equivFin {j // c j = 0} with heP
  set eQ := Fintype.equivFin {j // ¬ c j = 0} with heQ
  set τ : Fin m ≃ Fin (Fintype.card {j // c j = 0} + Fintype.card {j // ¬ c j = 0}) :=
    (Equiv.sumCompl fun j ↦ c j = 0).symm.trans ((eP.sumCongr eQ).trans finSumFinEquiv) with hτ
  have hm : m = Fintype.card {j // c j = 0} + Fintype.card {j // ¬ c j = 0} := by
    simpa using Fintype.card_congr τ
  set x : Fin (Fintype.card {j // c j = 0}) → κ := fun a ↦ t (eP.symm a) with hx
  set z : Fin (Fintype.card {j // ¬ c j = 0}) → κ := fun b ↦ t (eQ.symm b) with hz
  have hA : ∀ j, (Pi.single (toLex (t j, c j)) 1 : κ ×ₗ Fin 2 → ℂ) =
      Fin.append (fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → ℂ))
        (fun b ↦ (Pi.single (toLex (z b, 1)) 1 : κ ×ₗ Fin 2 → ℂ)) (τ j) := by
    intro j
    by_cases hj : c j = 0
    · have hτj : τ j = Fin.castAdd _ (eP ⟨j, hj⟩) := by
        rw [hτ, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_pos (p := fun j ↦ c j = 0) hj, Equiv.trans_apply,
          Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
      rw [hτj, Fin.append_left]
      simp only [hx, Equiv.symm_apply_apply, hj]
    · have hτj : τ j = Fin.natAdd _ (eQ ⟨j, hj⟩) := by
        rw [hτ, Equiv.trans_apply,
          Equiv.sumCompl_symm_apply_of_neg (p := fun j ↦ c j = 0) hj, Equiv.trans_apply,
          Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
      rw [hτj, Fin.append_right]
      simp only [hz, Equiv.symm_apply_apply, (h01 j).1 hj]
  refine ⟨_, _, x, z, (finCongr hm).symm.trans τ, (Fintype.card_subtype _).symm, ?_, ?_, ?_⟩
  · rw [Fintype.card_subtype]
    exact congrArg card (filter_congr fun j _ ↦ (h01 j).symm)
  · rw [List.ofFn_congr hm]
    congr 1
    funext i
    simp only [Function.comp_apply, Equiv.trans_apply, finCongr_symm]
    exact hA _
  · intro w₀ w₁
    refine Eq.trans (Fintype.prod_subtype_mul_prod_subtype (fun j ↦ c j = 0) _).symm ?_
    congr 1
    · refine (Fintype.prod_equiv eP.symm _ _ fun a ↦ ?_).symm
      simp only [hx]
      rw [ite_eq_left (eP.symm a).2]
    · refine (Fintype.prod_equiv eQ.symm _ _ fun b ↦ ?_).symm
      simp only [hz]
      rw [ite_eq_right (eQ.symm b).2]

variable {V : Type*} [Fintype V] [DecidableEq V]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The Gram bound for a permuted separated monomial**: if `G a b = ⟪f a, g b⟫`, the replicated
expectation at a forest interpolation point of `(ψ_{x 1}, …, ψ_{x k}, ψ̄_{z 1}, …, ψ̄_{z l}) ∘ σ`
has norm at most `∏ₐ ‖f (x a)‖ * ∏_b ‖g (z b)‖` if `k = l`, and vanishes if `k ≠ l`. -/
theorem norm_replicaExpectation_ofFn_append_comp_perm_forestInterpolation_le (r : κ → V)
    (G : Matrix κ κ ℂ) (f g : κ → E) (hG : ∀ a b, G a b = inner ℂ (f a) (g b))
    {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ}
    (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1) {k l : ℕ} (x : Fin k → κ) (z : Fin l → κ)
    (σ : Equiv.Perm (Fin (k + l))) :
    ‖replicaExpectation r G ((List.ofFn ((Fin.append
        (fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → ℂ))
        fun b ↦ (Pi.single (toLex (z b, 1)) 1 : κ ×ₗ Fin 2 → ℂ)) ∘ σ)).map (ι ℂ)).prod
        (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤
      if k = l then (∏ a, ‖f (x a)‖) * ∏ b, ‖g (z b)‖ else 0 := by
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [replicaExpectation_list_prod, List.map_ofFn, ← Function.comp_assoc,
    gaussianMoment_ofFn_comp_perm, ofFn_append_map_pairMap, norm_mul, hs, one_mul]
  split_ifs with hkl
  · subst hkl
    have h := norm_replicaExpectation_ofFn_append_forestInterpolation_le r G f g hG hK hy x z
    rw [replicaExpectation_list_prod] at h
    rw [← prod_mul_distrib]
    exact h
  · rw [gaussianMoment_one_map_pairMap_ofFn_append_eq_zero _ x z hkl, norm_zero]

/-- **The Gram bound in every order and for unequal numbers**: if `G a b = ⟪f a, g b⟫`, `K` is a
forest and the weights `y` lie in `[0, 1]` on `K`, the replicated expectation at the forest
interpolation point of the product of the generators `e (t j, c j)` in any order has norm at most
`∏ⱼ (‖f (t j)‖ if c j = 0, ‖g (t j)‖ if c j = 1)` when there are as many `ψ` (`c j = 0`) as `ψ̄`
(`c j = 1`), and it vanishes otherwise; no invertibility of the interpolated covariance. -/
theorem norm_replicaExpectation_ofFn_forestInterpolation_le (r : κ → V)
    (G : Matrix κ κ ℂ) (f g : κ → E) (hG : ∀ a b, G a b = inner ℂ (f a) (g b))
    {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ}
    (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (t : Fin m → κ) (c : Fin m → Fin 2) :
    ‖replicaExpectation r G ((List.ofFn fun j ↦
        (Pi.single (toLex (t j, c j)) 1 : κ ×ₗ Fin 2 → ℂ)).map (ι ℂ)).prod
        (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤
      if #{j | c j = 0} = #{j | c j = 1} then
        ∏ j, (if c j = 0 then ‖f (t j)‖ else ‖g (t j)‖) else 0 := by
  obtain ⟨k, l, x, z, σ, hk, hl, hlist, hprod⟩ := exists_ofFn_single_eq_ofFn_append_comp_perm t c
  have hp := hprod (fun a ↦ ‖f a‖) (fun b ↦ ‖g b‖)
  rw [hlist, hk, hl, hp]
  exact norm_replicaExpectation_ofFn_append_comp_perm_forestInterpolation_le r G f g hG hK hy x z σ

/-- **The residual monomial bound `γ ^ m`** in every order: under the hypotheses of
`norm_replicaExpectation_ofFn_forestInterpolation_le`, if `‖f a‖ ≤ A`, `‖g b‖ ≤ B`, `A B ≤ γ²` and
`γ ≥ 0`, the expectation of a product of `m` generators has norm at most `γ ^ m`. -/
theorem norm_replicaExpectation_ofFn_forestInterpolation_le_pow (r : κ → V)
    (G : Matrix κ κ ℂ) (f g : κ → E) (hG : ∀ a b, G a b = inner ℂ (f a) (g b)) {A B γ : ℝ}
    (hf : ∀ a, ‖f a‖ ≤ A) (hg : ∀ b, ‖g b‖ ≤ B) (hγ : 0 ≤ γ) (hAB : A * B ≤ γ ^ 2)
    {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ}
    (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (t : Fin m → κ) (c : Fin m → Fin 2) :
    ‖replicaExpectation r G ((List.ofFn fun j ↦
        (Pi.single (toLex (t j, c j)) 1 : κ ×ₗ Fin 2 → ℂ)).map (ι ℂ)).prod
        (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤ γ ^ m := by
  obtain ⟨k, l, x, z, σ, hk, hl, hlist, -⟩ := exists_ofFn_single_eq_ofFn_append_comp_perm t c
  have h01 : ∀ j, c j = 1 ↔ ¬ c j = 0 := fun j ↦
    ⟨fun h ↦ by rw [h]; exact one_ne_zero, Fin.eq_one_of_ne_zero _⟩
  have hm : m = k + l := by
    rw [← hk, ← hl, filter_congr fun j _ ↦ h01 j, card_filter_add_card_filter_not, card_univ,
      Fintype.card_fin]
  rw [hlist]
  refine (norm_replicaExpectation_ofFn_append_comp_perm_forestInterpolation_le r G f g hG hK hy
    x z σ).trans ?_
  split_ifs with hkl
  · subst hkl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hm]
      simp
    · have hA0 : 0 ≤ A := (norm_nonneg _).trans (hf (x ⟨0, hk0⟩))
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hg (z ⟨0, hk0⟩))
      calc (∏ a, ‖f (x a)‖) * ∏ b, ‖g (z b)‖ ≤ A ^ k * B ^ k := by
            refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg hA0 _)
            · simpa using prod_le_prod₀ (s := univ) (fun a _ ↦ norm_nonneg _) fun a _ ↦ hf (x a)
            · simpa using prod_le_prod₀ (s := univ) (fun b _ ↦ norm_nonneg _) fun b _ ↦ hg (z b)
        _ = (A * B) ^ k := (mul_pow A B k).symm
        _ ≤ (γ ^ 2) ^ k := pow_le_pow_left₀ (mul_nonneg hA0 hB0) hAB k
        _ = γ ^ m := by rw [hm, ← pow_mul, two_mul]
  · exact pow_nonneg hγ m

/-- **Every ordered monomial is a product of generators**: the basis monomial `b_S` of
`Basis.ExteriorAlgebra` for the standard basis is the product, in increasing order, of the
generators `e (t j, c j)` listing `S`. -/
theorem exists_basisFun_exteriorAlgebra_eq_prod_ofFn (S : Finset (κ ×ₗ Fin 2)) :
    ∃ (m : ℕ) (t : Fin m → κ) (c : Fin m → Fin 2), m = #S ∧
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S =
        ((List.ofFn fun j ↦ (Pi.single (toLex (t j, c j)) 1 : κ ×ₗ Fin 2 → ℂ)).map (ι ℂ)).prod := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨0, Fin.elim0, Fin.elim0, by simp, by simp [basis_empty]⟩
  | insert a s ha ih =>
    obtain ⟨m, t, c, hm, h⟩ := ih
    have has : a ∉ s := fun h' ↦ lt_irrefl _ (ha a h')
    refine ⟨m + 1, (Fin.cons (ofLex a).1 t : Fin (m + 1) → κ),
      (Fin.cons (ofLex a).2 c : Fin (m + 1) → Fin 2), by rw [card_insert_of_notMem has, hm], ?_⟩
    rw [← ι_mul_basis_of_forall_lt (Pi.basisFun ℂ (κ ×ₗ Fin 2)) ha, h, List.ofFn_succ,
      List.map_cons, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.basisFun_apply, Prod.mk.eta, toLex_ofLex]

/-- **The Gram bound for the ordered monomials**: under the hypotheses of
`norm_replicaExpectation_ofFn_forestInterpolation_le_pow`, the expectation of the basis monomial
`b_S` has norm at most `γ ^ #S`. -/
theorem norm_replicaExpectation_basis_forestInterpolation_le (r : κ → V)
    (G : Matrix κ κ ℂ) (f g : κ → E) (hG : ∀ a b, G a b = inner ℂ (f a) (g b)) {A B γ : ℝ}
    (hf : ∀ a, ‖f a‖ ≤ A) (hg : ∀ b, ‖g b‖ ≤ B) (hγ : 0 ≤ γ) (hAB : A * B ≤ γ ^ 2)
    {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ}
    (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1) (S : Finset (κ ×ₗ Fin 2)) :
    ‖replicaExpectation r G ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S)
        (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤ γ ^ #S := by
  obtain ⟨m, t, c, hm, h⟩ := exists_basisFun_exteriorAlgebra_eq_prod_ofFn S
  rw [h, ← hm]
  exact norm_replicaExpectation_ofFn_forestInterpolation_le_pow r G f g hG hf hg hγ hAB hK hy t c

/-- **The Gram bound for every element**: under the hypotheses of
`norm_replicaExpectation_ofFn_forestInterpolation_le_pow`, the replicated expectation of `x` at
the forest interpolation point has norm at most the weighted coefficient norm
`∑_S ‖x_S‖ γ^{#S}` of `x` in the ordered-monomial basis. -/
theorem norm_replicaExpectation_forestInterpolation_le_weightedCoeffNorm (r : κ → V)
    (G : Matrix κ κ ℂ) (f g : κ → E) (hG : ∀ a b, G a b = inner ℂ (f a) (g b)) {A B γ : ℝ}
    (hf : ∀ a, ‖f a‖ ≤ A) (hg : ∀ b, ‖g b‖ ≤ B) (hγ : 0 ≤ γ) (hAB : A * B ≤ γ ^ 2)
    {K : Finset (Sym2 V)} (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ}
    (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    ‖replicaExpectation r G x (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ γ) x := by
  have hx := ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.sum_repr x).symm
  have hlin : replicaExpectation r G x (fun p ↦ (forestInterpolation K y 0 p : ℂ)) =
      ∑ S, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr x S *
        replicaExpectation r G ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S)
          (fun p ↦ (forestInterpolation K y 0 p : ℂ)) := by
    conv_lhs => rw [hx]
    simp only [replicaExpectation, map_sum, map_smul, smul_eq_mul]
  rw [hlin]
  simp only [weightedCoeffNorm, prod_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_replicaExpectation_basis_forestInterpolation_le r G f g hG hf hg hγ hAB hK hy S)
    (norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **The Gram bound for every element at the operator norm**: for a covariance
`G a b = G₀ (π a) (π b)` with `‖G₀‖ ≤ γ²` in the `L²` operator norm and `γ ≥ 0`, at a forest
interpolation point, `‖⟨x⟩_{C(s^K)}‖ ≤ ∑_S ‖x_S‖ γ^{#S}`. The Gram vectors are `δ_{π a}` and
`G₀ δ_{π b}`. -/
theorem norm_replicaExpectation_forestInterpolation_le_weightedCoeffNorm_of_l2_opNorm_le
    {X : Type*} [Fintype X] [DecidableEq X] (r : κ → V) (G₀ : Matrix X X ℂ) (π : κ → X)
    {γ : ℝ} (hγ : 0 ≤ γ) (hG₀ : ‖G₀‖ ≤ γ ^ 2) {K : Finset (Sym2 V)}
    (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ} (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    ‖replicaExpectation r (Matrix.of fun a b ↦ G₀ (π a) (π b)) x
        (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤
      weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ γ) x := by
  refine norm_replicaExpectation_forestInterpolation_le_weightedCoeffNorm r _
    (fun a ↦ EuclideanSpace.basisFun X ℂ (π a))
    (fun b ↦ WithLp.toLp 2 (Matrix.mulVec G₀ (Pi.single (π b) 1))) (fun a b ↦ ?_) (A := 1)
    (B := ‖G₀‖)
    (fun a ↦ ((EuclideanSpace.basisFun X ℂ).orthonormal.1 (π a)).le) (fun b ↦ ?_) hγ
    (by rwa [one_mul]) hK hy x
  · rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr, Matrix.of_apply,
      PiLp.toLp_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  · have h := Matrix.sum_norm_mulVec_sq_le G₀ (Pi.single (π b) (1 : ℂ))
    have hone : ∑ l, ‖(Pi.single (π b) (1 : ℂ) : X → ℂ) l‖ ^ 2 = 1 := by
      simp [Pi.single_apply, apply_ite]
    have h2 : ‖WithLp.toLp 2 (Matrix.mulVec G₀ (Pi.single (π b) 1))‖ ^ 2 =
        ∑ i, ‖(Matrix.mulVec G₀ (Pi.single (π b) (1 : ℂ))) i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq _
    rw [hone, mul_one, ← h2] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

open scoped Matrix.Norms.L2Operator in
/-- **The residual bound of a product of second-order contractions**: for a covariance
`G a b = G₀ (π a) (π b)` with `‖G₀‖ ≤ γ²` in the `L²` operator norm, `γ ≥ 0`, and a forest
interpolation point, `‖⟨Δ_{C 0} ⋯ Δ_{C (k-1)} x⟩_{C(s^K)}‖` is at most the sum over
`a b : Fin k → κ` of `∏_l ‖C l (a l) (b l)‖` times, for injective `a` and `b`,
`∑_{U ⊇ Q} γ^{#(U \ Q)} ‖x_U‖`, where `Q` is the set of the `2k` generators `(a l, 0)`,
`(b l, 1)` and `x_U` the coefficient of `x` at the ordered monomial `b_U`. -/
theorem norm_replicaExpectation_list_prod_pairContraction_forestInterpolation_le
    {X : Type*} [Fintype X] [DecidableEq X] (r : κ → V) (G₀ : Matrix X X ℂ) (π : κ → X)
    {γ : ℝ} (hγ : 0 ≤ γ) (hG₀ : ‖G₀‖ ≤ γ ^ 2) {K : Finset (Sym2 V)}
    (hK : (ofEdges K).IsAcyclic) {y : Sym2 V → ℝ} (hy : ∀ m ∈ K, y m ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (C : Fin k → Matrix κ κ ℂ) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    ‖replicaExpectation r (Matrix.of fun a b ↦ G₀ (π a) (π b))
        ((List.ofFn fun l ↦ pairContraction (C l)).prod x)
        (fun p ↦ (forestInterpolation K y 0 p : ℂ))‖ ≤
      ∑ a : Fin k → κ, ∑ b : Fin k → κ, (∏ l, ‖C l (a l) (b l)‖) *
        (if Function.Injective a ∧ Function.Injective b then
          ∑ U ∈ univ.filter (univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
              univ.image (fun l ↦ toLex (b l, (1 : Fin 2))) ⊆ ·),
            γ ^ #(U \ (univ.image (fun l ↦ toLex (a l, (0 : Fin 2))) ∪
              univ.image (fun l ↦ toLex (b l, (1 : Fin 2))))) *
              ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr x U‖ else 0) := by
  refine (norm_replicaExpectation_forestInterpolation_le_weightedCoeffNorm_of_l2_opNorm_le r G₀ π
    hγ hG₀ hK hy _).trans ?_
  have h := sum_filter_superset_list_prod_pairContraction_le hγ C ∅ x
  have hL : weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ γ)
      ((List.ofFn fun l ↦ pairContraction (C l)).prod x) =
      ∑ T ∈ univ.filter ((∅ : Finset (κ ×ₗ Fin 2)) ⊆ ·), γ ^ #(T \ ∅) *
        ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
          ((List.ofFn fun l ↦ pairContraction (C l)).prod x) T‖ := by
    simp only [weightedCoeffNorm, prod_const, empty_subset, filter_true, sdiff_empty]
    exact sum_congr rfl fun T _ ↦ mul_comm _ _
  rw [hL]
  refine h.trans (le_of_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_))
  congr 1
  exact if_congr (by simp) (by simp) rfl

end ExteriorAlgebra
