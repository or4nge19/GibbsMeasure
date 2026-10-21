/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezin
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
import Mathlib.Tactic.FinCases

/-!
# Weighted bound for the partial Gaussian integral

Integrate out generator pairs `ψₜ = e (t, 0)`, `ψ̄ₜ = e (t, 1)` of `κ ×ₗ Fin 2 → R` against the
weighted identity Gaussian `dμ_ν = ∏ₜ νₜ⁻¹ exp (-∑ₜ νₜ ψ̄ₜ ψₜ)`, keeping external generators with
an ordered basis `b₂` of `N`. If `‖νₜ⁻¹‖ ≤ w_W ^ 2` for every mode, then the weighted coefficient
norm of the result, with weights `w` on the external generators, is at most the weighted norm of
the integrand with the weight `w_W` on every integration generator
(`weightedCoeffNorm_smul_berezinPartial_exp_gaussianForm_diagonal_mul_le`).

## Main results

* `basis_prod_reindex_toLex`: the ordered monomials of `P × N` (generators of `P` first) are the
  products `map inl b_{S₁} * map inr b₂_{S₂}`.
* `prod_basis_pairs`, `exp_gaussianForm_diagonal`: `exp (-∑ₜ νₜ ψ̄ₜ ψₜ) = ∑_U (∏_{t ∈ U} νₜ) e_U`,
  `e_U = ∏_{t ∈ U} ψₜ ψ̄ₜ` the ordered monomial of the pairs of `U`.
* `berezin_basis_mul_basis`: `∫ e_A e_S` is a sign when `A = Sᶜ` and vanishes otherwise.
* `norm_prod_inv_mul_berezin_exp_gaussianForm_diagonal_mul_basis_le`: the normalized Gaussian
  integral of a monomial `e_S` has norm at most `w_W ^ #S`.
* `weightedCoeffNorm_smul_berezinPartial_map_inl_mul_le`: for any density `G` whose normalized
  integrals of monomials obey `‖c ∫ G b_A‖ ≤ ∏_{i ∈ A} u i`, the partial integral `c ∫_P G F` is
  bounded by the weighted norm of `F` with the weights `u` on the integration generators.
* `weightedCoeffNorm_smul_berezinPartial_exp_gaussianForm_diagonal_mul_le`: the weighted
  integration bound.

Searched (pin `d13f23b7`): no norm on exterior algebras in Mathlib (see `WeightedNorm`).

## References

* FBM1 (*Chamber fermion locality and local integration*) Proposition 5.1,
  (weighted-integration-bound), with `w_W = maxₜ νₜ^{-1/2}`.
-/

@[expose] public section

open Module Finset Matrix

namespace ExteriorAlgebra

/-! ### Monomials of a product -/

section Basis

variable {R P N I J : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup N]
  [Module R N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  (b : Basis I R P) (b₂ : Basis J R N)

/-- **Monomials of a product**: in the basis of `P × N` listing the generators of `P` first, the
ordered monomial of `S` is the product of the monomial of its `P`-part and that of its
`N`-part. -/
theorem basis_prod_reindex_toLex (S : Finset (I ⊕ₗ J)) :
    ((b.prod b₂).reindex toLex).ExteriorAlgebra S =
      map (LinearMap.inl R P N) (b.ExteriorAlgebra {i | toLex (Sum.inl i) ∈ S}) *
        map (LinearMap.inr R P N) (b₂.ExteriorAlgebra {j | toLex (Sum.inr j) ∈ S}) := by
  induction S using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert q S hq ih =>
    rw [show ((b.prod b₂).reindex toLex).ExteriorAlgebra (insert q S) =
        ι R (((b.prod b₂).reindex toLex) q) * ((b.prod b₂).reindex toLex).ExteriorAlgebra S by
      convert (ι_mul_basis_of_forall_lt ((b.prod b₂).reindex toLex) hq).symm, ih]
    obtain ⟨q, rfl⟩ := toLex.surjective q
    set A := Finset.univ.filter fun i' ↦ toLex (Sum.inl i' : I ⊕ J) ∈ S
    set C := Finset.univ.filter fun j' ↦ toLex (Sum.inr j' : I ⊕ J) ∈ S
    rcases q with i | j
    · have h1 : (Finset.univ.filter fun i' ↦
          toLex (Sum.inl i' : I ⊕ J) ∈ insert (toLex (Sum.inl i)) S) = insert i A := by
        ext; simp [A]
      have h2 : (Finset.univ.filter fun j' ↦
          toLex (Sum.inr j' : I ⊕ J) ∈ insert (toLex (Sum.inl i)) S) = C := by
        ext; simp [C]
      have hlt : ∀ i' ∈ A, i < i' := fun i' hi' ↦
        Sum.Lex.inl_lt_inl_iff.1 (hq _ (Finset.mem_filter.1 hi').2)
      rw [h1, h2, ← ι_mul_basis_of_forall_lt b hlt, map_mul, map_apply_ι, mul_assoc]
      simp [Basis.reindex_apply]
    · have hA : A = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i' _ hi' ↦ Sum.Lex.not_inr_lt_inl (hq _ hi')
      have h1 : (Finset.univ.filter fun i' ↦
          toLex (Sum.inl i' : I ⊕ J) ∈ insert (toLex (Sum.inr j)) S) = ∅ := by
        rw [← hA]; ext; simp [A]
      have h2 : (Finset.univ.filter fun j' ↦
          toLex (Sum.inr j' : I ⊕ J) ∈ insert (toLex (Sum.inr j)) S) = insert j C := by
        ext; simp [C]
      have hlt : ∀ j' ∈ C, j < j' := fun j' hj' ↦
        Sum.Lex.inr_lt_inr_iff.1 (hq _ (Finset.mem_filter.1 hj').2)
      rw [h1, h2, hA, ← ι_mul_basis_of_forall_lt b₂ hlt, basis_empty, map_one, one_mul, one_mul,
        map_mul, map_apply_ι]
      simp [Basis.reindex_apply]

/-- The weight of a monomial of `P × N` splits into the weights of its two parts. -/
theorem prod_sumElim_ofLex (S : Finset (I ⊕ₗ J)) (u : I → ℝ) (w : J → ℝ) :
    ∏ q ∈ S, Sum.elim u w (ofLex q) =
      (∏ i ∈ (Finset.univ.filter fun i ↦ toLex (Sum.inl i) ∈ S), u i) *
        ∏ j ∈ (Finset.univ.filter fun j ↦ toLex (Sum.inr j) ∈ S), w j := by
  calc ∏ q ∈ S, Sum.elim u w (ofLex q)
      = ∏ q, if q ∈ S then Sum.elim u w (ofLex q) else 1 := (Fintype.prod_ite_mem S _).symm
    _ = ∏ x : I ⊕ J, if toLex x ∈ S then Sum.elim u w x else 1 :=
        (Equiv.prod_comp toLex (fun q ↦ if q ∈ S then Sum.elim u w (ofLex q) else 1)).symm
    _ = _ := by rw [Fintype.prod_sum_type, Finset.prod_filter, Finset.prod_filter]; rfl

end Basis

/-! ### Products of two monomials under the Berezin integral -/

section Sign

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I] [LinearOrder I]
  (b : Basis I R M)

/-- `∫ b_A b_S` is a sign when `A = Sᶜ` and vanishes otherwise. -/
theorem berezin_basis_mul_basis (A S : Finset I) :
    ∃ σ : ℤˣ, berezin b (b.ExteriorAlgebra A * b.ExteriorAlgebra S) =
      if A = Sᶜ then ((σ : ℤ) : R) else 0 := by
  by_cases h : Disjoint A S
  · obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, b.ExteriorAlgebra A * b.ExteriorAlgebra S =
        σ • b.ExteriorAlgebra (A.disjUnion S h) :=
      ⟨_, basis_mul_of_disjoint b (Set.powersetCard.ofCard (rfl : A.card = A.card))
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) h⟩
    refine ⟨σ, ?_⟩
    rw [hσ, Finset.disjUnion_eq_union, Units.smul_def, map_zsmul]
    by_cases hA : A = Sᶜ
    · rw [ite_eq_left hA, hA, Finset.union_comm, Finset.union_compl, berezin_basis_univ,
        zsmul_one]
    · have hne : A ∪ S ≠ Finset.univ := fun hu ↦ hA (eq_compl_iff_isCompl.2
        ⟨h, codisjoint_iff.2 (by simpa using hu)⟩)
      rw [ite_eq_right hA, berezin_basis_of_ne b hne, smul_zero]
  · refine ⟨1, ?_⟩
    have h0 : b.ExteriorAlgebra A * b.ExteriorAlgebra S = 0 :=
      basis_mul_of_not_disjoint b (Set.powersetCard.ofCard (rfl : A.card = A.card))
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) h
    have hA : A ≠ Sᶜ := fun hA ↦ h (hA ▸ disjoint_compl_left)
    rw [h0, map_zero, ite_eq_right hA]

end Sign

/-! ### The weighted identity Gaussian in the monomial basis -/

section Pairs

variable {R κ : Type*} [CommRing R] [LinearOrder κ]

omit [LinearOrder κ] in
theorem mem_map_toLex_product_univ {U : Finset κ} {q : κ ×ₗ Fin 2} :
    q ∈ (U ×ˢ (Finset.univ : Finset (Fin 2))).map (toLex : κ × Fin 2 ≃ _).toEmbedding ↔
      (ofLex q).1 ∈ U := by
  simp [Finset.mem_map_equiv]

omit [LinearOrder κ] in
theorem card_map_toLex_product_univ (U : Finset κ) :
    ((U ×ˢ (Finset.univ : Finset (Fin 2))).map (toLex : κ × Fin 2 ≃ _).toEmbedding).card =
      2 * U.card := by
  simp [mul_comm]

/-- **The product of the pairs of `U`** is their ordered monomial: for a basis `b` indexed by
`κ ×ₗ Fin 2`, `∏_{t ∈ U} b (t, 0) b (t, 1) = b_{U × Fin 2}`. -/
theorem coe_prod_ι_mul_ι_eq_basis {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis (κ ×ₗ Fin 2) R M) (U : Finset κ) :
    ((∏ t ∈ U, ⟨ι R (b (toLex (t, 0))) * ι R (b (toLex (t, 1))), ι_mul_ι_mem_center _ _⟩ :
        Subalgebra.center R (ExteriorAlgebra R M)) : ExteriorAlgebra R M) =
      b.ExteriorAlgebra ((U ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding) := by
  induction U using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert t U ht ih =>
    have htU : t ∉ U := fun h ↦ lt_irrefl _ (ht t h)
    set X := (U ×ˢ (Finset.univ : Finset (Fin 2))).map (toLex : κ × Fin 2 ≃ _).toEmbedding
    have h1 : ∀ q ∈ X, toLex (t, (1 : Fin 2)) < q := fun q hq ↦ by
      obtain ⟨⟨u, c⟩, rfl⟩ := toLex.surjective q
      rw [mem_map_toLex_product_univ] at hq
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (ht u hq))
    have e1 := ι_mul_basis_of_forall_lt b h1
    have h01 : toLex (t, (0 : Fin 2)) < toLex (t, (1 : Fin 2)) :=
      Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Fin.zero_lt_one⟩)
    have h0 : ∀ q ∈ insert (toLex (t, (1 : Fin 2))) X, toLex (t, (0 : Fin 2)) < q := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact h01
      · exact h01.trans (h1 q hq)
    have e0 := ι_mul_basis_of_forall_lt b h0
    rw [Finset.prod_insert htU, Subalgebra.coe_mul, ih, mul_assoc]
    convert e1 ▸ e0 using 2
    ext q
    obtain ⟨⟨u, c⟩, rfl⟩ := toLex.surjective q
    fin_cases c <;> simp [X]

end Pairs

section Gaussian

variable {R κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]

/-- The weighted quadratic form `-∑ₜ νₜ ψ̄ₜ ψₜ` is `∑ₜ νₜ ψₜ ψ̄ₜ`. -/
theorem gaussianForm_diagonal (ν : κ → R) :
    gaussianForm (diagonal ν) =
      ∑ t, ν t • (ι R (Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R)) := by
  simp only [gaussianForm, diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_neg_distrib, ← smul_neg]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [eq_neg_of_add_eq_zero_left (ι_add_mul_swap (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R)
    (Pi.single (toLex (t, 0)) 1)), neg_neg]

variable [Algebra ℚ R]

/-- **The weighted identity Gaussian in the monomial basis**:
`exp (-∑ₜ νₜ ψ̄ₜ ψₜ) = ∑_U (∏_{t ∈ U} νₜ) e_U`. -/
theorem exp_gaussianForm_diagonal (ν : κ → R) :
    IsNilpotent.exp (gaussianForm (diagonal ν)) =
      ∑ U : Finset κ, (∏ t ∈ U, ν t) • (Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra
        ((U ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding) := by
  let X : κ → Subalgebra.center R (ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) := fun t ↦
    ⟨ι R (Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R) *
      ι R (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R), ι_mul_ι_mem_center _ _⟩
  let p : κ → Subalgebra.center R (ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) := fun t ↦
    algebraMap R _ (ν t) * X t
  have hp (t : κ) : p t ^ 2 = 0 := by
    apply Subtype.ext
    simp only [p, X, pow_two, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      ZeroMemClass.coe_zero]
    rw [← Algebra.smul_def, smul_mul_smul_comm, ι_mul_ι_mul_self, smul_zero]
  have hn : IsNilpotent (∑ t, p t) := isNilpotent_sum fun t _ ↦ ⟨2, hp t⟩
  have he := hn.map_exp (Subalgebra.val (Subalgebra.center R (ExteriorAlgebra R (κ ×ₗ Fin 2 → R))))
  have he' := congrArg (Subalgebra.val (Subalgebra.center R (ExteriorAlgebra R (κ ×ₗ Fin 2 → R))))
    (IsNilpotent.exp_sum_eq_sum_powerset Finset.univ p fun t _ ↦ hp t)
  have hval : Subalgebra.val _ (∑ t, p t) = gaussianForm (diagonal ν) := by
    simp [p, X, gaussianForm_diagonal, Algebra.smul_def]
  have h := he.symm.trans he'
  rw [hval] at h
  rw [h, map_sum, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hU := coe_prod_ι_mul_ι_eq_basis (Pi.basisFun R (κ ×ₗ Fin 2)) U
  simp only [Pi.basisFun_apply] at hU
  rw [← hU]
  simp only [p, Finset.prod_mul_distrib, Subalgebra.coe_val, Subalgebra.coe_mul, Algebra.smul_def]
  rw [← map_prod, Subalgebra.coe_algebraMap]

end Gaussian

/-! ### Partial integrals in the weighted norm -/

section General

variable {R P N I J : Type*} [SeminormedCommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup N] [Module R N] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  (b : Basis I R P) (b₂ : Basis J R N)

/-- **Weighted bound for a partial integral against a density**: if the density `G` integrates
every monomial `b_A` of the integration generators to at most `∏_{i ∈ A} u i` (after the
normalization `c`), then `c ∫_P G F` is bounded in the weighted norm by `F`, with the weights `u`
on the integration generators and `w` on the external ones. -/
theorem weightedCoeffNorm_smul_berezinPartial_map_inl_mul_le {w : J → ℝ} (hw : 0 ≤ w)
    {u : I → ℝ} (c : R) (G : ExteriorAlgebra R P)
    (hG : ∀ A : Finset I, ‖c * berezin b (G * b.ExteriorAlgebra A)‖ ≤ ∏ i ∈ A, u i)
    (F : ExteriorAlgebra R (P × N)) :
    weightedCoeffNorm b₂ w (c • berezinPartial b (map (LinearMap.inl R P N) G * F)) ≤
      weightedCoeffNorm ((b.prod b₂).reindex toLex) (fun q ↦ Sum.elim u w (ofLex q)) F := by
  set B := (b.prod b₂).reindex toLex
  have hterm (S : Finset (I ⊕ₗ J)) :
      c • berezinPartial b (map (LinearMap.inl R P N) G *
        (B.ExteriorAlgebra.repr F S • B.ExteriorAlgebra S)) =
        (B.ExteriorAlgebra.repr F S *
          (c * berezin b (G * b.ExteriorAlgebra {i | toLex (Sum.inl i) ∈ S}))) •
          b₂.ExteriorAlgebra {j | toLex (Sum.inr j) ∈ S} := by
    rw [mul_smul_comm, map_smul, basis_prod_reindex_toLex, ← mul_assoc, ← map_mul,
      berezinPartial_map_inl_mul_map_inr, smul_smul, smul_smul]
    congr 1
    ring
  conv_lhs => rw [← B.ExteriorAlgebra.sum_repr F, Finset.mul_sum, map_sum, Finset.smul_sum]
  simp_rw [hterm]
  refine (weightedCoeffNorm_sum_le hw _ _).trans ?_
  rw [weightedCoeffNorm]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [weightedCoeffNorm_smul_basis, prod_sumElim_ofLex]
  refine (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ ↦ hw j)).trans_eq
    (mul_assoc _ _ _)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hG _)
    (norm_nonneg (B.ExteriorAlgebra.repr F S)))

end General

/-! ### The weighted integration bound -/

section Bound

variable {R κ : Type*} [SeminormedCommRing R] [NormOneClass R] [Algebra ℚ R] [Fintype κ]
  [LinearOrder κ]

/-- **Normalized Gaussian integral of a monomial**: if `‖νₜ⁻¹‖ ≤ w_W ^ 2` for every mode, then
`‖∏ₜ νₜ⁻¹ ∫ exp (-∑ₜ νₜ ψ̄ₜ ψₜ) e_A‖ ≤ w_W ^ #A`. The integral vanishes unless `A` consists of
whole pairs `V × Fin 2`, and is then `± ∏_{t ∈ V} νₜ⁻¹`. -/
theorem norm_prod_inv_mul_berezin_exp_gaussianForm_diagonal_mul_basis_le (ν : κ → Rˣ)
    {wW : ℝ} (hwW : 0 ≤ wW) (hν : ∀ t, ‖(((ν t)⁻¹ : Rˣ) : R)‖ ≤ wW ^ 2)
    (A : Finset (κ ×ₗ Fin 2)) :
    ‖(∏ t, (((ν t)⁻¹ : Rˣ) : R)) * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : R))) *
          (Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra A)‖ ≤ wW ^ A.card := by
  have hinj : ∀ U V : Finset κ,
      (U ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding =
        (V ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding → U = V := fun U V h ↦ by
    ext t
    simpa [mem_map_toLex_product_univ] using congrArg (toLex (t, (0 : Fin 2)) ∈ ·) h
  rw [exp_gaussianForm_diagonal, Finset.sum_mul, map_sum, Finset.mul_sum]
  simp_rw [smul_mul_assoc, map_smul, smul_eq_mul]
  by_cases hex : ∃ U : Finset κ,
      (U ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding = Aᶜ
  · obtain ⟨U₀, hU₀⟩ := hex
    rw [Finset.sum_eq_single U₀ (fun U _ hU ↦ ?_) (fun h ↦ absurd (Finset.mem_univ U₀) h)]
    · obtain ⟨σ, hσ⟩ := berezin_basis_mul_basis (Pi.basisFun R (κ ×ₗ Fin 2))
        ((U₀ ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding) A
      have hc : (∏ t, (((ν t)⁻¹ : Rˣ) : R)) * ∏ t ∈ U₀, (ν t : R) =
          ∏ t ∈ U₀ᶜ, (((ν t)⁻¹ : Rˣ) : R) := by
        rw [← Finset.prod_mul_prod_compl U₀ (fun t ↦ (((ν t)⁻¹ : Rˣ) : R)), mul_right_comm,
          ← Finset.prod_mul_distrib]
        simp
      have hA : A = (U₀ᶜ ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding := by
        rw [← compl_compl A, ← hU₀]
        ext q
        simp
      rw [hσ, ite_eq_left hU₀, ← mul_assoc, hc]
      calc ‖(∏ t ∈ U₀ᶜ, (((ν t)⁻¹ : Rˣ) : R)) * ((σ : ℤ) : R)‖
          ≤ ‖∏ t ∈ U₀ᶜ, (((ν t)⁻¹ : Rˣ) : R)‖ * ‖((σ : ℤ) : R)‖ := norm_mul_le _ _
        _ = ‖∏ t ∈ U₀ᶜ, (((ν t)⁻¹ : Rˣ) : R)‖ := by
            rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
        _ ≤ ∏ t ∈ U₀ᶜ, ‖(((ν t)⁻¹ : Rˣ) : R)‖ :=
            Finset.le_prod_of_submultiplicative_of_nonneg _ norm_nonneg norm_one.le norm_mul_le _ _
        _ ≤ ∏ _t ∈ U₀ᶜ, wW ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ hν t
        _ = wW ^ A.card := by
            rw [Finset.prod_const, ← pow_mul, hA, card_map_toLex_product_univ, mul_comm]
    · obtain ⟨σ, hσ⟩ := berezin_basis_mul_basis (Pi.basisFun R (κ ×ₗ Fin 2))
        ((U ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding) A
      rw [hσ, ite_eq_right (fun h ↦ hU (hinj _ _ (h.trans hU₀.symm))), mul_zero, mul_zero]
  · rw [Finset.sum_eq_zero fun U _ ↦ ?_, norm_zero]
    · exact pow_nonneg hwW _
    obtain ⟨σ, hσ⟩ := berezin_basis_mul_basis (Pi.basisFun R (κ ×ₗ Fin 2))
      ((U ×ˢ Finset.univ).map (toLex : κ × Fin 2 ≃ _).toEmbedding) A
    rw [hσ, ite_eq_right (fun h ↦ hex ⟨U, h⟩), mul_zero, mul_zero]

variable {N J : Type*} [AddCommGroup N] [Module R N] [Fintype J] [LinearOrder J]

/-- **Weighted integration bound**: integrating out the pairs against the weighted identity
Gaussian `∏ₜ νₜ⁻¹ exp (-∑ₜ νₜ ψ̄ₜ ψₜ)` with `‖νₜ⁻¹‖ ≤ w_W ^ 2` does not increase the weighted
coefficient norm, when every integration generator carries the weight `w_W` and the external
generators keep their weights `w`. -/
theorem weightedCoeffNorm_smul_berezinPartial_exp_gaussianForm_diagonal_mul_le
    (b₂ : Basis J R N) {w : J → ℝ} (hw : 0 ≤ w) (ν : κ → Rˣ) {wW : ℝ} (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : Rˣ) : R)‖ ≤ wW ^ 2) (F : ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) :
    weightedCoeffNorm b₂ w ((∏ t, (((ν t)⁻¹ : Rˣ) : R)) •
        berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
          (map (LinearMap.inl R (κ ×ₗ Fin 2 → R) N)
            (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : R)))) * F)) ≤
      weightedCoeffNorm (((Pi.basisFun R (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) F :=
  weightedCoeffNorm_smul_berezinPartial_map_inl_mul_le _ b₂ hw _ _
    (fun A ↦ by
      rw [Finset.prod_const]
      exact norm_prod_inv_mul_berezin_exp_gaussianForm_diagonal_mul_basis_le ν hwW hν A) F

end Bound

end ExteriorAlgebra
