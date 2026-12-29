/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianExpectation

/-!
# Factorization of the Gaussian partial integral over disjoint sets of modes

The generators of `κ ×ₗ Fin 2 → ℂ` come in pairs `ψₜ = e (t, 0)`, `ψ̄ₜ = e (t, 1)`; the pairs of a
set of modes `V` are `pairSupp V = V × Fin 2`. For the weighted identity Gaussian
`G = exp (-∑ₜ νₜ ψ̄ₜ ψₜ)` the **Gaussian moment** of `a` is `m(a) = ∏ₜ νₜ⁻¹ ∫ G a`
(`diagonalGaussianMoment`).

* `diagonalGaussianMoment_basis_pairSupp`: `m(e_{V × Fin 2}) = ∏_{t ∈ V} νₜ⁻¹`, and
  `diagonalGaussianMoment_basis_eq_zero`: `m(e_S) = 0` unless `S` is a union of pairs.
* `diagonalGaussianMoment_mul`: **moments factor over disjoint sets of modes**: if `a₁, a₂` lie in
  the spans of the monomials of the pairs of disjoint `M₁, M₂`, then `m(a₁ a₂) = m(a₁) m(a₂)`.
* `localSpan M`: the span of the products `e_S c` of monomials `e_S` of the pairs of `M` by
  arbitrary external elements `c`, a subalgebra (`localSubalgebra M`) containing the generators of
  the modes of `M` and all external generators (`adjoin_le_localSubalgebra`).
* `gaussianPartialIntegral_mul`: **the Gaussian partial integral is multiplicative on elements
  local to disjoint sets of modes**: `ℐ (x₁ x₂) = ℐ x₁ ℐ x₂`; with `ℐ 1 = 1`
  (`gaussianPartialIntegral_one`).
* `WeightedEven.localEven Y`: the even elements local to the modes of a block set `Y`, closed
  (`WeightedEven.isClosed_localEven`) and monotone in `Y`; `WeightedEven.gaussianIntegral_prod`:
  the Gaussian integral factorizes over pairwise disjoint block sets.

This is the factorization over non-touching block sets required of the integration `ℐ` in
`SimpleGraph.map_exp_sum_eq_exp_sum_localClusterSum`, for the fermion fluctuations of NLM1 §6.1
(`WeightedEven.gaussianIntegral_prod`).
-/

@[expose] public section

noncomputable section

open Module Matrix Finset

namespace ExteriorAlgebra

section PairSupp

variable {κ : Type*} [DecidableEq κ]

/-- The generators of the pairs of the modes of `V`: `V × Fin 2`. -/
def pairSupp (V : Finset κ) : Finset (κ ×ₗ Fin 2) :=
  (V ×ˢ (univ : Finset (Fin 2))).map (toLex : κ × Fin 2 ≃ _).toEmbedding

omit [DecidableEq κ] in
theorem mem_pairSupp {V : Finset κ} {q : κ ×ₗ Fin 2} : q ∈ pairSupp V ↔ (ofLex q).1 ∈ V :=
  mem_map_toLex_product_univ

omit [DecidableEq κ] in
theorem pairSupp_injective : Function.Injective (pairSupp : Finset κ → Finset (κ ×ₗ Fin 2)) :=
  fun U V h => by
    ext t
    have := congrArg (toLex (t, (0 : Fin 2)) ∈ ·) h
    simpa [mem_pairSupp] using this

theorem compl_pairSupp [Fintype κ] (V : Finset κ) : (pairSupp V)ᶜ = pairSupp Vᶜ := by
  ext q; simp [mem_pairSupp]

omit [DecidableEq κ] in
theorem pairSupp_univ [Fintype κ] : pairSupp (univ : Finset κ) = univ := by
  ext q; simp [mem_pairSupp]

omit [DecidableEq κ] in
theorem pairSupp_empty : pairSupp (∅ : Finset κ) = ∅ := by
  ext q; simp [mem_pairSupp]

theorem pairSupp_union (U V : Finset κ) : pairSupp (U ∪ V) = pairSupp U ∪ pairSupp V := by
  ext q; simp [mem_pairSupp]

theorem pairSupp_inter (U V : Finset κ) : pairSupp (U ∩ V) = pairSupp U ∩ pairSupp V := by
  ext q; simp [mem_pairSupp]

omit [DecidableEq κ] in
theorem pairSupp_mono {U V : Finset κ} (h : U ⊆ V) : pairSupp U ⊆ pairSupp V := fun _ hq =>
  mem_pairSupp.2 (h (mem_pairSupp.1 hq))

omit [DecidableEq κ] in
theorem card_pairSupp (V : Finset κ) : (pairSupp V).card = 2 * V.card :=
  card_map_toLex_product_univ V

end PairSupp

variable {κ N : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]

/-- The **Gaussian moment** `m(a) = ∏ₜ νₜ⁻¹ ∫ exp (-∑ₜ νₜ ψ̄ₜ ψₜ) a`. -/
def diagonalGaussianMoment (ν : κ → ℂˣ) : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) • (berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))).comp
    (LinearMap.mulLeft ℂ (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : ℂ)))))

theorem diagonalGaussianMoment_apply (ν : κ → ℂˣ) (a : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    diagonalGaussianMoment ν a = (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) *
      berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (diagonal fun t ↦ (ν t : ℂ))) * a) :=
  rfl

/-- The pair product `ψₜ ψ̄ₜ`, central. -/
def pairProd (t : κ) : Subalgebra.center ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :=
  ⟨ι ℂ (Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → ℂ) *
    ι ℂ (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → ℂ), ι_mul_ι_mem_center _ _⟩

theorem basis_pairSupp (V : Finset κ) :
    (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (pairSupp V) =
      ((∏ t ∈ V, pairProd t : Subalgebra.center ℂ _) : ExteriorAlgebra ℂ _) := by
  have h := coe_prod_ι_mul_ι_eq_basis (Pi.basisFun ℂ (κ ×ₗ Fin 2)) V
  simp only [Pi.basisFun_apply] at h
  exact h.symm

/-- The monomials of the pairs of disjoint sets of modes multiply to that of the union. -/
theorem basis_pairSupp_mul_basis_pairSupp {U V : Finset κ} (h : Disjoint U V) :
    (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (pairSupp U) *
        (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (pairSupp V) =
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (pairSupp (U ∪ V)) := by
  rw [basis_pairSupp, basis_pairSupp, basis_pairSupp, ← Subalgebra.coe_mul,
    prod_union h]

variable (ν : κ → ℂˣ)

/-- **The moment of the monomial of a union of pairs**: `m(e_{V × Fin 2}) = ∏_{t ∈ V} νₜ⁻¹`. -/
theorem diagonalGaussianMoment_basis_pairSupp (V : Finset κ) :
    diagonalGaussianMoment ν ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (pairSupp V)) =
      ∏ t ∈ V, (((ν t)⁻¹ : ℂˣ) : ℂ) := by
  rw [diagonalGaussianMoment_apply, exp_gaussianForm_diagonal, sum_mul, map_sum]
  have hterm : ∀ U : Finset κ, berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
      (((∏ t ∈ U, (ν t : ℂ)) • (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (pairSupp U)) *
        (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (pairSupp V)) =
      if U = Vᶜ then ∏ t ∈ Vᶜ, (ν t : ℂ) else 0 := by
    intro U
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    by_cases hU : U = Vᶜ
    · subst hU
      rw [basis_pairSupp_mul_basis_pairSupp disjoint_compl_left, Finset.union_comm,
        Finset.union_compl, pairSupp_univ, berezin_basis_univ, mul_one]
      simp only [↓reduceIte]
    · simp only [hU, ↓reduceIte]
      obtain ⟨σ, hσ⟩ := berezin_basis_mul_basis (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (pairSupp U)
        (pairSupp V)
      have hne : ¬ pairSupp U = (pairSupp V)ᶜ := fun h =>
        hU (pairSupp_injective (h.trans (compl_pairSupp V)))
      simp only [hσ, hne, ↓reduceIte, mul_zero]
  refine (congrArg (fun z => (∏ t, (((ν t)⁻¹ : ℂˣ) : ℂ)) * z)
    (Finset.sum_congr rfl fun U _ => hterm U)).trans ?_
  rw [sum_ite_eq' univ Vᶜ]
  simp only [mem_univ, ↓reduceIte]
  rw [← prod_mul_prod_compl V, mul_assoc, ← prod_mul_distrib]
  simp

/-- **The moment of a monomial which is not a union of pairs vanishes.** -/
theorem diagonalGaussianMoment_basis_eq_zero {S : Finset (κ ×ₗ Fin 2)}
    (hS : ∀ V : Finset κ, S ≠ pairSupp V) :
    diagonalGaussianMoment ν ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S) = 0 := by
  rw [diagonalGaussianMoment_apply, exp_gaussianForm_diagonal, sum_mul, map_sum]
  refine (congrArg _ (sum_eq_zero fun U _ => ?_)).trans (mul_zero _)
  rw [smul_mul_assoc, map_smul]
  obtain ⟨σ, hσ⟩ := berezin_basis_mul_basis (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (pairSupp U) S
  have hne : ¬ pairSupp U = Sᶜ := fun h => hS Uᶜ (by rw [← compl_pairSupp, h, compl_compl])
  simp only [pairSupp] at hσ hne
  simp only [hσ, hne, ↓reduceIte, smul_zero]

omit [Fintype κ] [LinearOrder κ] in
/-- `pairSupp V ⊆ pairSupp M` iff `V ⊆ M`. -/
theorem pairSupp_subset_pairSupp {V M : Finset κ} : pairSupp V ⊆ pairSupp M ↔ V ⊆ M :=
  ⟨fun h t ht => by
    have := h (mem_pairSupp.2 (show (ofLex (toLex (t, (0 : Fin 2)))).1 ∈ V from ht))
    simpa [mem_pairSupp] using this, pairSupp_mono⟩

omit [Fintype κ] in
theorem disjoint_pairSupp {M₁ M₂ : Finset κ} (h : Disjoint M₁ M₂) :
    Disjoint (pairSupp M₁) (pairSupp M₂) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← pairSupp_inter, Finset.disjoint_iff_inter_eq_empty.1 h,
    pairSupp_empty]

omit [Fintype κ] in
/-- A union `S₁ ∪ S₂` of sets of generators of disjoint sets of modes is a union of pairs only if
both are. -/
theorem exists_pairSupp_of_union {M₁ M₂ : Finset κ} (hM : Disjoint M₁ M₂)
    {S₁ S₂ : Finset (κ ×ₗ Fin 2)} (h₁ : S₁ ⊆ pairSupp M₁) (h₂ : S₂ ⊆ pairSupp M₂) {W : Finset κ}
    (hW : S₁ ∪ S₂ = pairSupp W) : S₁ = pairSupp (W ∩ M₁) := by
  have hd : Disjoint S₂ (pairSupp M₁) :=
    Finset.disjoint_of_subset_left h₂ (disjoint_pairSupp hM).symm
  rw [pairSupp_inter, ← hW, Finset.union_inter_distrib_right, Finset.inter_eq_left.2 h₁,
    Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.union_empty]

/-- **Moments of monomials factor over disjoint sets of modes.** -/
theorem diagonalGaussianMoment_basis_mul_basis {M₁ M₂ : Finset κ} (hM : Disjoint M₁ M₂)
    {S₁ S₂ : Finset (κ ×ₗ Fin 2)} (h₁ : S₁ ⊆ pairSupp M₁) (h₂ : S₂ ⊆ pairSupp M₂) :
    diagonalGaussianMoment ν ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₁ *
        (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂) =
      diagonalGaussianMoment ν ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₁) *
        diagonalGaussianMoment ν ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂) := by
  have hS : Disjoint S₁ S₂ :=
    Finset.disjoint_of_subset_left h₁ (Finset.disjoint_of_subset_right h₂ (disjoint_pairSupp hM))
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₁ *
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂ =
        σ • (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (S₁.disjUnion S₂ hS) :=
    ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : S₁.card = S₁.card))
      (Set.powersetCard.ofCard (rfl : S₂.card = S₂.card)) hS⟩
  rw [Finset.disjUnion_eq_union, Units.smul_def] at hσ
  by_cases hp₁ : ∃ V₁, S₁ = pairSupp V₁
  · by_cases hp₂ : ∃ V₂, S₂ = pairSupp V₂
    · obtain ⟨V₁, rfl⟩ := hp₁
      obtain ⟨V₂, rfl⟩ := hp₂
      have hV : Disjoint V₁ V₂ := Finset.disjoint_of_subset_left (pairSupp_subset_pairSupp.1 h₁)
        (Finset.disjoint_of_subset_right (pairSupp_subset_pairSupp.1 h₂) hM)
      rw [basis_pairSupp_mul_basis_pairSupp hV, diagonalGaussianMoment_basis_pairSupp,
        diagonalGaussianMoment_basis_pairSupp, diagonalGaussianMoment_basis_pairSupp,
        prod_union hV]
    · push Not at hp₂
      rw [diagonalGaussianMoment_basis_eq_zero ν hp₂, mul_zero, hσ, map_zsmul,
        diagonalGaussianMoment_basis_eq_zero ν fun W hW => hp₂ (W ∩ M₂) ?_, smul_zero]
      rw [Finset.union_comm] at hW
      exact exists_pairSupp_of_union hM.symm h₂ h₁ hW
  · push Not at hp₁
    rw [diagonalGaussianMoment_basis_eq_zero ν hp₁, zero_mul, hσ, map_zsmul,
      diagonalGaussianMoment_basis_eq_zero ν fun W hW => hp₁ (W ∩ M₁)
        (exists_pairSupp_of_union hM h₁ h₂ hW), smul_zero]

/-- The span of the monomials of the pairs of `M`. -/
def monomialSpan (M : Finset κ) : Submodule ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :=
  Submodule.span ℂ ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra '' {S | S ⊆ pairSupp M})

/-- **Moments factor over disjoint sets of modes.** -/
theorem diagonalGaussianMoment_mul {M₁ M₂ : Finset κ} (hM : Disjoint M₁ M₂)
    {a₁ a₂ : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (ha₁ : a₁ ∈ monomialSpan M₁)
    (ha₂ : a₂ ∈ monomialSpan M₂) :
    diagonalGaussianMoment ν (a₁ * a₂) =
      diagonalGaussianMoment ν a₁ * diagonalGaussianMoment ν a₂ := by
  induction ha₁ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S₁, hS₁, rfl⟩ := hx
    induction ha₂ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨S₂, hS₂, rfl⟩ := hy
      exact diagonalGaussianMoment_basis_mul_basis ν hM hS₁ hS₂
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | smul c y _ hy => rw [mul_smul_comm, map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul,
        mul_left_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul,
      mul_assoc]

section Local

variable (N) in
/-- The span `L(M)` of the products `e_S c` of the monomials `e_S` of the pairs of `M` by external
elements `c`. -/
def localSpan (M : Finset κ) : Submodule ℂ (ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :=
  Submodule.span ℂ {x | ∃ S ⊆ pairSupp M, ∃ c : ExteriorAlgebra ℂ N,
    x = map (LinearMap.inl ℂ _ N) ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S) *
      map (LinearMap.inr ℂ _ N) c}

theorem localSpan_mono {M M' : Finset κ} (h : M ⊆ M') : localSpan N M ≤ localSpan N M' :=
  Submodule.span_mono fun _ ⟨S, hS, c, hx⟩ => ⟨S, hS.trans (pairSupp_mono h), c, hx⟩

theorem mem_localSpan {M : Finset κ} {S : Finset (κ ×ₗ Fin 2)} (hS : S ⊆ pairSupp M)
    (c : ExteriorAlgebra ℂ N) :
    map (LinearMap.inl ℂ _ N) ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S) *
      map (LinearMap.inr ℂ _ N) c ∈ localSpan N M :=
  Submodule.subset_span ⟨S, hS, c, rfl⟩

/-- **Products of local generators**: `(e_{S₁} c₁) (e_{S₂} c₂) = e_{S₁} e_{S₂} (ι^{#S₂} c₁) c₂`,
`ι` the grade involution. -/
theorem map_inl_mul_map_inr_mul_map_inl_mul_map_inr (S₁ S₂ : Finset (κ ×ₗ Fin 2))
    (c₁ c₂ : ExteriorAlgebra ℂ N) :
    (map (LinearMap.inl ℂ _ N) ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₁) *
        map (LinearMap.inr ℂ _ N) c₁) *
      (map (LinearMap.inl ℂ _ N) ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂) *
        map (LinearMap.inr ℂ _ N) c₂) =
      map (LinearMap.inl ℂ _ N) ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₁ *
          (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂) *
        map (LinearMap.inr ℂ _ N)
          ((CliffordAlgebra.involute : ExteriorAlgebra ℂ N → _)^[S₂.card] c₁ * c₂) := by
  obtain ⟨l, hl, hS⟩ := exists_map_basis_eq_list_prod (Pi.basisFun ℂ (κ ×ₗ Fin 2))
    (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N) S₂
  have hc : map (LinearMap.inr ℂ _ N) c₁ * map (LinearMap.inl ℂ _ N)
      ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂) =
      map (LinearMap.inl ℂ _ N) ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂) *
        map (LinearMap.inr ℂ _ N)
          ((CliffordAlgebra.involute : ExteriorAlgebra ℂ N → _)^[S₂.card] c₁) := by
    rw [hS, mul_list_prod_map_ι, hl, map_involute_iterate]
  calc _ = map (LinearMap.inl ℂ _ N) ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₁) *
        (map (LinearMap.inr ℂ _ N) c₁ * map (LinearMap.inl ℂ _ N)
          ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂)) * map (LinearMap.inr ℂ _ N) c₂ := by
        simp only [mul_assoc]
    _ = _ := by rw [hc, map_mul, map_mul]; simp only [mul_assoc]

/-- The local span is a subalgebra. -/
def localSubalgebra (M : Finset κ) : Subalgebra ℂ (ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) where
  carrier := localSpan N M
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    have h1 : (1 : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) ∈ localSpan N M := by
      have := mem_localSpan (N := N) (Finset.empty_subset (pairSupp M)) 1
      rwa [basis_empty, map_one, map_one, one_mul] at this
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r h1
  mul_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S₁, hS₁, c₁, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨S₂, hS₂, c₂, rfl⟩ := hy
        rw [map_inl_mul_map_inr_mul_map_inl_mul_map_inr]
        by_cases hd : Disjoint S₁ S₂
        · obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₁ *
              (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂ =
                σ • (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra (S₁.disjUnion S₂ hd) :=
            ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : S₁.card = S₁.card))
              (Set.powersetCard.ofCard (rfl : S₂.card = S₂.card)) hd⟩
          rw [hσ, Units.smul_def, map_zsmul, smul_mul_assoc]
          refine zsmul_mem (mem_localSpan ?_ _) _
          rw [Finset.disjUnion_eq_union]
          exact Finset.union_subset hS₁ hS₂
        · have h0 : (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₁ *
              (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S₂ = 0 :=
            basis_mul_of_not_disjoint _ (Set.powersetCard.ofCard (rfl : S₁.card = S₁.card))
              (Set.powersetCard.ofCard (rfl : S₂.card = S₂.card)) hd
          rw [h0, map_zero, zero_mul]
          exact Submodule.zero_mem _
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem coe_localSubalgebra (M : Finset κ) :
    ((localSubalgebra (N := N) M) : Set (ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N))) =
      localSpan N M :=
  rfl

theorem localSubalgebra_mono {M M' : Finset κ} (h : M ⊆ M') :
    localSubalgebra (N := N) M ≤ localSubalgebra M' :=
  fun _ hx => localSpan_mono h hx

/-- **The local subalgebra contains the generators of the modes of `M` and all external
generators.** -/
theorem adjoin_le_localSubalgebra (M : Finset κ) :
    Algebra.adjoin ℂ ((fun q => ι ℂ (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) N (Pi.single q 1))) ''
        (pairSupp M : Set (κ ×ₗ Fin 2)) ∪
      Set.range fun n : N => ι ℂ (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) N n)) ≤
      localSubalgebra M := by
  refine Algebra.adjoin_le fun x hx => ?_
  rcases hx with ⟨q, hq, rfl⟩ | ⟨n, rfl⟩
  · have h := mem_localSpan (N := N) (Finset.singleton_subset_iff.2 (mem_coe.1 hq)) 1
    rwa [map_one, mul_one, ← ι_eq_basis_singleton, map_apply_ι, Pi.basisFun_apply] at h
  · have h := mem_localSpan (N := N) (Finset.empty_subset (pairSupp M)) (ι ℂ n)
    rwa [basis_empty, map_one, one_mul, map_apply_ι] at h

end Local

section Factor

variable (ν : κ → ℂˣ)

/-- `ℐ (e c) = m(e) c` on products of an integrand by an external element. -/
theorem gaussianPartialIntegral_map_inl_mul_map_inr (a : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (c : ExteriorAlgebra ℂ N) :
    gaussianPartialIntegral ν (map (LinearMap.inl ℂ _ N) a * map (LinearMap.inr ℂ _ N) c) =
      diagonalGaussianMoment ν a • c := by
  rw [gaussianPartialIntegral_apply, ← mul_assoc, ← map_mul, berezinPartial_map_inl_mul_map_inr,
    smul_smul]
  rfl

/-- **The normalization** `ℐ 1 = 1`. -/
theorem gaussianPartialIntegral_one : gaussianPartialIntegral (N := N) ν 1 = 1 := by
  have h := gaussianPartialIntegral_map_inl_mul_map_inr (N := N) ν 1 1
  rw [map_one, map_one, one_mul] at h
  rw [h, ← basis_empty (Pi.basisFun ℂ (κ ×ₗ Fin 2)), ← pairSupp_empty,
    diagonalGaussianMoment_basis_pairSupp, prod_empty, one_smul]

/-- **The Gaussian partial integral is multiplicative on elements local to disjoint sets of
modes**: for `x₁ ∈ L(M₁)`, `x₂ ∈ L(M₂)` with `M₁ ∩ M₂ = ∅`, `ℐ (x₁ x₂) = ℐ x₁ ℐ x₂`. -/
theorem gaussianPartialIntegral_mul {M₁ M₂ : Finset κ} (hM : Disjoint M₁ M₂)
    {x₁ x₂ : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)} (hx₁ : x₁ ∈ localSpan N M₁)
    (hx₂ : x₂ ∈ localSpan N M₂) :
    gaussianPartialIntegral ν (x₁ * x₂) =
      gaussianPartialIntegral ν x₁ * gaussianPartialIntegral ν x₂ := by
  induction hx₁ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S₁, hS₁, c₁, rfl⟩ := hx
    induction hx₂ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨S₂, hS₂, c₂, rfl⟩ := hy
      rw [map_inl_mul_map_inr_mul_map_inl_mul_map_inr, gaussianPartialIntegral_map_inl_mul_map_inr,
        gaussianPartialIntegral_map_inl_mul_map_inr, gaussianPartialIntegral_map_inl_mul_map_inr,
        diagonalGaussianMoment_basis_mul_basis ν hM hS₁ hS₂, smul_mul_smul_comm]
      by_cases hp : ∃ V, S₂ = pairSupp V
      · obtain ⟨V, rfl⟩ := hp
        rw [card_pairSupp, CliffordAlgebra.involute_involutive.iterate_even (even_two_mul _), id]
      · push Not at hp
        rw [diagonalGaussianMoment_basis_eq_zero ν hp, mul_zero, zero_smul, zero_smul]
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | smul c y _ hy => rw [mul_smul_comm, map_smul, map_smul, hy, mul_smul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]

end Factor

namespace WeightedEven

variable {κ N J B : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N] [Fintype J]
  [LinearOrder J] (b₂ : Basis J ℂ N) (w : J → ℝ) (wW : ℝ) (ν : κ → ℂˣ) [DecidableEq B]
  (blk : κ → B)

/-- The modes in a block set `Y`, for an assignment `blk` of modes to blocks. -/
def modesOf (Y : Finset B) : Finset κ := univ.filter fun t => blk t ∈ Y

omit [LinearOrder κ] in
theorem modesOf_mono {Y Z : Finset B} (h : Y ⊆ Z) : modesOf blk Y ⊆ modesOf blk Z :=
  fun _ ht => mem_filter.2 ⟨mem_univ _, h (mem_filter.1 ht).2⟩

omit [LinearOrder κ] in
theorem disjoint_modesOf {Y Z : Finset B} (h : Disjoint Y Z) :
    Disjoint (modesOf blk Y) (modesOf blk Z) :=
  Finset.disjoint_left.2 fun _ hY hZ =>
    Finset.disjoint_left.1 h (mem_filter.1 hY).2 (mem_filter.1 hZ).2

/-- The even elements local to a block set `Y`: the preimage in `WeightedEven` of the local
subalgebra of the modes of `Y`. -/
def localEven (Y : Finset B) :
    Subalgebra ℂ (WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))) :=
  (localSubalgebra (N := N) (modesOf blk Y)).comap (val _ _)

omit [Fintype J] [LinearOrder J] in
theorem localEven_mono : Monotone (localEven b₂ w wW blk) := fun _ _ h _ hx =>
  localSubalgebra_mono (modesOf_mono blk h) hx

/-- **The local even subalgebras are closed.** -/
theorem isClosed_localEven [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
    (Y : Finset B) : IsClosed (SetLike.coe (localEven b₂ w wW blk Y)) :=
  (localEven b₂ w wW blk Y).toSubmodule.isClosed_of_finiteDimensional

omit [Fintype J] [LinearOrder J] in
theorem gaussianIntegral_one : gaussianIntegral b₂ w wW ν 1 = 1 :=
  val_injective _ _ (by
    rw [val_gaussianIntegral]
    simp only [map_one]
    exact gaussianPartialIntegral_one ν)

omit [Fintype J] [LinearOrder J] in
/-- **The Gaussian integral factorizes over disjoint block sets**: if the block sets of `Γ` are
pairwise disjoint and `g Y` is local to `Y`, then `ℐ (∏_{Y ∈ Γ} g Y) = ∏_{Y ∈ Γ} ℐ (g Y)`. -/
theorem gaussianIntegral_prod (Γ : Finset (Finset B))
    (hΓ : ∀ Y ∈ Γ, ∀ Z ∈ Γ, Y ≠ Z → Disjoint Y Z)
    (g : Finset B → WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))
    (hg : ∀ Y ∈ Γ, g Y ∈ localEven b₂ w wW blk Y) :
    gaussianIntegral b₂ w wW ν (∏ Y ∈ Γ, g Y) = ∏ Y ∈ Γ, gaussianIntegral b₂ w wW ν (g Y) := by
  classical
  induction Γ using Finset.induction_on with
  | empty => simp [gaussianIntegral_one]
  | insert Y₀ Γ hY₀ ih =>
    have hΓ' : ∀ Y ∈ Γ, ∀ Z ∈ Γ, Y ≠ Z → Disjoint Y Z := fun Y hY Z hZ =>
      hΓ Y (mem_insert_of_mem hY) Z (mem_insert_of_mem hZ)
    have hg' : ∀ Y ∈ Γ, g Y ∈ localEven b₂ w wW blk Y := fun Y hY => hg Y (mem_insert_of_mem hY)
    have hmem : ∏ Y ∈ Γ, g Y ∈ localEven b₂ w wW blk (Γ.biUnion id) :=
      Subalgebra.prod_mem _ fun Y hY => localEven_mono b₂ w wW blk
        (fun b hb => mem_biUnion.2 ⟨Y, hY, hb⟩) (hg' Y hY)
    have hdisj : Disjoint (modesOf blk Y₀) (modesOf blk (Γ.biUnion id)) :=
      disjoint_modesOf blk ((Finset.disjoint_biUnion_right _ _ _).2 fun Y hY =>
        hΓ Y₀ (mem_insert_self _ _) Y (mem_insert_of_mem hY) fun h => hY₀ (h ▸ hY))
    rw [prod_insert hY₀, prod_insert hY₀, ← ih hΓ' hg']
    refine val_injective _ _ ?_
    rw [val_gaussianIntegral, map_mul (val b₂ w), val_gaussianIntegral, val_gaussianIntegral,
      map_mul (val (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex toLex)
        (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))]
    exact gaussianPartialIntegral_mul ν hdisj (hg Y₀ (mem_insert_self _ _)) hmem

end WeightedEven

end ExteriorAlgebra
