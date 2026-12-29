/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.SymmetricMatrix
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Lambda2Pair
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.KulkarniNomizu

/-!
# Equivariant maps `Sym² V → Sym² Λ²` under the signed permutations

The signed permutations act on 4-tensors `Q_{αβγδ}` by `tensorAct4` (a sign for each index and
the permutation of all four). `Sym² Λ²` is the space of tensors antisymmetric in `(α, β)` and in
`(γ, δ)` and symmetric under `(αβ) ↔ (γδ)` (`IsSymSqLambda2`). The **Kulkarni–Nomizu product with
the identity**, `(A ⊙ δ)_{αβγδ} = A_{αγ} δ_{βδ} − A_{αδ} δ_{βγ} − A_{βγ} δ_{αδ} + A_{βδ} δ_{αγ}`
(`kulkarniNomizu`, the linear map of `Matrix.deltaKulkarniNomizu`), is an equivariant map
`Sym² V → Sym² Λ²` (`kulkarniNomizu_congrAct`, `isSymSqLambda2_kulkarniNomizu`). On the three
pieces of `Sym² V` it is [CA]'s `𝖳¹(δ) = ∑_{μ<ν} E_{μν}^{⊙2}` (twice),
`𝖳³(h) = ∑_{μ<ν} (h_μ + h_ν) E_{μν}^{⊙2}` and `𝖳⁶(e_σ ⊙ e_ρ) = ∑_κ E_{σκ} ⊙ E_{ρκ}`, and it
spans each `Hom_W(𝖵_r, Sym² Λ²)`:

* `exists_eq_smul_kulkarniNomizu_one`: `(Sym² Λ²)^W = R (δ ⊙ δ)`;
* `exists_eq_smul_kulkarniNomizu_tracelessDiagonal`,
  `exists_eq_smul_kulkarniNomizu_offDiagonalSymm`: every equivariant map `𝖵₃ → Sym² Λ²`, resp.
  `𝖵₆ → Sym² Λ²`, is a multiple of `A ↦ A ⊙ δ`;
* `kulkarniNomizu_one_apply`, `kulkarniNomizu_single_sub_single_apply`,
  `kulkarniNomizu_single_add_single_apply`: on three distinct indices the three restrictions
  are nonzero, so each `Hom_W(𝖵_r, Sym² Λ²)` is a line.

The proofs read the support off the sign changes (`eq_pairInd_mul_of_inl_invariant`; for `𝖵₆`
the parity rule of `SignedPerm.eq_sum_pattern`) and carry one value to all by the permutations
(`SignedPerm.exists_perm_apply_three`). Finally `−1` acts by `−1` on `V` and trivially on `R`,
`Sym² V` and `Sym² Λ²`, so `Hom_W(V ⊗ 𝖵_r, R ⊕ Sym² Λ²) = 0`
(`eq_zero_of_bilinear_invariant`, `eq_zero_of_bilinear_tensorAct4`).

## References

- [CA] Theorem 0, complete account, Ch. 10, Lemma 10.4:lem-hypercubic-decomposition (c), (d)
-/

@[expose] public section

open Equiv Finset Matrix SemidirectProduct

namespace SignedPerm

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]

/-- **The action of the signed permutations on 4-tensors**: a sign for each index and the
permutation of all four. -/
def tensorAct4 (r : SignedPerm ι) (Q : ι → ι → ι → ι → R) : ι → ι → ι → ι → R :=
  fun α β γ δ ↦ ((r.left α : ℤ) : R) * ((r.left β : ℤ) : R) * ((r.left γ : ℤ) : R) *
    ((r.left δ : ℤ) : R) * Q (r.right⁻¹ α) (r.right⁻¹ β) (r.right⁻¹ γ) (r.right⁻¹ δ)

/-- **`Sym² Λ²`**: antisymmetric in each pair, symmetric under the exchange of the pairs. -/
def IsSymSqLambda2 (Q : ι → ι → ι → ι → R) : Prop :=
  (∀ α β γ δ, Q β α γ δ = -Q α β γ δ) ∧ (∀ α β γ δ, Q α β δ γ = -Q α β γ δ) ∧
    ∀ α β γ δ, Q γ δ α β = Q α β γ δ

/-- **The Kulkarni–Nomizu product with the identity** as a linear map,
`(A ⊙ δ)_{αβγδ} = A_{αγ} δ_{βδ} − A_{αδ} δ_{βγ} − A_{βγ} δ_{αδ} + A_{βδ} δ_{αγ}`
(`Matrix.deltaKulkarniNomizu`). -/
def kulkarniNomizu : Matrix ι ι R →ₗ[R] ι → ι → ι → ι → R where
  toFun A := Matrix.deltaKulkarniNomizu A
  map_add' := Matrix.deltaKulkarniNomizu_add
  map_smul' c A := Matrix.deltaKulkarniNomizu_smul c A

omit [Fintype ι] in
theorem kulkarniNomizu_eq_deltaKulkarniNomizu (A : Matrix ι ι R) :
    kulkarniNomizu A = Matrix.deltaKulkarniNomizu A :=
  rfl

omit [Fintype ι] in
theorem kulkarniNomizu_apply (A : Matrix ι ι R) (α β γ δ : ι) :
    kulkarniNomizu A α β γ δ = A α γ * (if β = δ then 1 else 0) -
      A α δ * (if β = γ then 1 else 0) - A β γ * (if α = δ then 1 else 0) +
        A β δ * (if α = γ then 1 else 0) :=
  Matrix.deltaKulkarniNomizu_apply_eq_mul A α β γ δ

omit [Fintype ι] in
theorem isSymSqLambda2_kulkarniNomizu {A : Matrix ι ι R} (hA : ∀ μ ν, A ν μ = A μ ν) :
    IsSymSqLambda2 (kulkarniNomizu A) := by
  refine ⟨fun α β γ δ ↦ ?_, fun α β γ δ ↦ ?_, fun α β γ δ ↦ ?_⟩ <;>
    simp only [kulkarniNomizu_apply]
  · ring
  · ring
  · rw [hA γ α, hA γ β, hA δ α, hA δ β]
    simp only [eq_comm (a := γ), eq_comm (a := δ)]
    ring

omit [Fintype ι] in
theorem left_cast_mul_ite (r : SignedPerm ι) (β δ : ι) :
    ((r.left β : ℤ) : R) * ((r.left δ : ℤ) : R) * (if β = δ then 1 else 0) =
      if β = δ then 1 else 0 := by
  split_ifs with h
  · subst h; rw [mul_one, left_cast_mul_self]
  · rw [mul_zero]

/-- **The Kulkarni–Nomizu product is equivariant**. -/
theorem kulkarniNomizu_congrAct (r : SignedPerm ι) (A : Matrix ι ι R) :
    kulkarniNomizu (congrAct r A) = tensorAct4 r (kulkarniNomizu A) := by
  funext α β γ δ
  simp only [kulkarniNomizu_apply, tensorAct4, congrAct_apply, (r.right⁻¹).injective.eq_iff]
  have e1 := left_cast_mul_ite (R := R) r β δ
  have e2 := left_cast_mul_ite (R := R) r β γ
  have e3 := left_cast_mul_ite (R := R) r α δ
  have e4 := left_cast_mul_ite (R := R) r α γ
  linear_combination
    (-(((r.left α : ℤ) : R) * ((r.left γ : ℤ) : R) * A (r.right⁻¹ α) (r.right⁻¹ γ))) * e1 +
    (((r.left α : ℤ) : R) * ((r.left δ : ℤ) : R) * A (r.right⁻¹ α) (r.right⁻¹ δ)) * e2 +
    (((r.left β : ℤ) : R) * ((r.left γ : ℤ) : R) * A (r.right⁻¹ β) (r.right⁻¹ γ)) * e3 -
    (((r.left β : ℤ) : R) * ((r.left δ : ℤ) : R) * A (r.right⁻¹ β) (r.right⁻¹ δ)) * e4

omit [Fintype ι] in
theorem tensorAct4_inl_mulSingle (κ : ι) (Q : ι → ι → ι → ι → R) (α β γ δ : ι) :
    tensorAct4 (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) Q α β γ δ =
      coordSign κ α * coordSign κ β * coordSign κ γ * coordSign κ δ * Q α β γ δ := by
  have hs : ∀ x : ι, (((Pi.mulSingle κ (-1) : ι → ℤˣ) x : ℤ) : R) = coordSign κ x := fun x ↦ by
    by_cases hx : x = κ
    · subst hx; simp [coordSign]
    · simp [coordSign, hx]
  simp [tensorAct4, hs]

omit [Fintype ι] in
theorem coordSign_mul_self_eq (κ x : ι) : coordSign (R := R) κ x * coordSign κ x = 1 := by
  unfold coordSign; split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem tensorAct4_inr (σ : Perm ι) (Q : ι → ι → ι → ι → R) (α β γ δ : ι) :
    tensorAct4 (inr σ : SignedPerm ι) Q α β γ δ = Q (σ⁻¹ α) (σ⁻¹ β) (σ⁻¹ γ) (σ⁻¹ δ) := by
  simp [tensorAct4]

omit [Fintype ι] [DecidableEq ι] in
theorem tensorAct4_sub_smul (r : SignedPerm ι) (Q Q' : ι → ι → ι → ι → R) (c : R) :
    tensorAct4 r (Q - c • Q') = tensorAct4 r Q - c • tensorAct4 r Q' := by
  funext α β γ δ
  simp only [tensorAct4, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem IsSymSqLambda2.sub_smul {Q Q' : ι → ι → ι → ι → R} (hQ : IsSymSqLambda2 Q)
    (hQ' : IsSymSqLambda2 Q') (c : R) : IsSymSqLambda2 (Q - c • Q') := by
  refine ⟨fun α β γ δ ↦ ?_, fun α β γ δ ↦ ?_, fun α β γ δ ↦ ?_⟩ <;>
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · rw [hQ.1, hQ'.1]; ring
  · rw [hQ.2.1, hQ'.2.1]; ring
  · rw [hQ.2.2, hQ'.2.2]

omit [Fintype ι] [DecidableEq ι] in
theorem exists_perm_apply_two {a b a' b' : ι} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ π : Perm ι, π a = a' ∧ π b = b' := by
  have hinj : ∀ {x y : ι}, x ≠ y → Function.Injective ![x, y] := fun {x y} hxy i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxy
    · exact absurd hij.symm hxy
    · rfl
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair ![a, b] ![a', b'] (hinj hab) (hinj hab')
  exact ⟨σ, hσ 0, hσ 1⟩

/-! ### The support of a sign-invariant element -/

omit [Fintype ι] in
/-- **A sign-invariant element of `Sym² Λ²` lives on the diagonal pairs**:
`Q_{αβγδ} = [αβ = γδ] Q_{αβαβ}`, `[αβ = γδ]` the signed pair indicator (`pairInd`). -/
theorem eq_pairInd_mul_of_inl_invariant [CharZero R] {Q : ι → ι → ι → ι → R}
    (hQ : IsSymSqLambda2 Q)
    (hs : ∀ κ, tensorAct4 (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) Q = Q) (α β γ δ : ι) :
    Q α β γ δ = pairInd α β γ δ * Q α β α β := by
  rcases eq_or_ne α β with rfl | hαβ
  · rw [eq_zero_of_eq_neg' (hQ.1 α α γ δ), eq_zero_of_eq_neg' (hQ.1 α α α α), mul_zero]
  rcases eq_or_ne γ δ with rfl | hγδ
  · rw [eq_zero_of_eq_neg' (hQ.2.1 α β γ γ)]
    simp [pairInd]
  by_cases h1 : α = γ ∧ β = δ
  · obtain ⟨rfl, rfl⟩ := h1
    rw [pairInd_self hαβ, one_mul]
  by_cases h2 : α = δ ∧ β = γ
  · obtain ⟨rfl, rfl⟩ := h2
    rw [pairInd_swap (Ne.symm hαβ), hQ.2.1]
    ring
  rw [pairInd_eq_zero h1 h2, zero_mul]
  by_contra hQ0
  have hsign : ∀ κ, coordSign (R := R) κ α * coordSign κ β * coordSign κ γ * coordSign κ δ = 1 :=
    fun κ ↦ by
      have e := congrFun (congrFun (congrFun (congrFun (hs κ) α) β) γ) δ
      rw [tensorAct4_inl_mulSingle] at e
      exact mul_right_cancel₀ hQ0 (e.trans (one_mul _).symm)
  have hα : γ = α ∨ δ = α := by
    have := hsign α
    rw [coordSign_self, coordSign_of_ne hαβ.symm] at this
    exact coordSign_two_eq_neg_one (by linear_combination -this)
  have hβ : γ = β ∨ δ = β := by
    have := hsign β
    rw [coordSign_self, coordSign_of_ne hαβ] at this
    exact coordSign_two_eq_neg_one (by linear_combination -this)
  rcases hα with hα | hα <;> rcases hβ with hβ | hβ
  · exact hαβ (hα.symm.trans hβ)
  · exact h1 ⟨hα.symm, hβ.symm⟩
  · exact h2 ⟨hα.symm, hβ.symm⟩
  · exact hαβ (hα.symm.trans hβ)

/-! ### `𝖵₁`: the invariants of `Sym² Λ²` -/

omit [Fintype ι] in
theorem kulkarniNomizu_one_apply (α β γ δ : ι) :
    kulkarniNomizu (1 : Matrix ι ι R) α β γ δ = 2 * pairInd α β γ δ := by
  simp only [kulkarniNomizu_apply, Matrix.one_apply, pairInd]
  split_ifs <;> simp_all <;> ring

omit [Fintype ι] in
/-- **`(Sym² Λ²)^W = R (δ ⊙ δ)`** ([CA] Lemma 10.4:lem-hypercubic-decomposition (c) for `𝖵₁`):
an element of `Sym² Λ²` fixed by every signed permutation is a multiple of `kulkarniNomizu 1`. -/
theorem exists_eq_smul_kulkarniNomizu_one [CharZero R] {Q : ι → ι → ι → ι → R}
    (hQ : IsSymSqLambda2 Q) (hinv : ∀ r : SignedPerm ι, tensorAct4 r Q = Q) :
    ∃ c : R, Q = c • kulkarniNomizu (1 : Matrix ι ι R) := by
  have hsupp := eq_pairInd_mul_of_inl_invariant hQ fun κ ↦ hinv _
  by_cases h2 : ∃ a b : ι, a ≠ b
  · obtain ⟨a, b, hab⟩ := h2
    refine ⟨Q a b a b / 2, funext fun α ↦ funext fun β ↦ funext fun γ ↦ funext fun δ ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      kulkarniNomizu_one_apply, hsupp]
    rcases eq_or_ne α β with rfl | hαβ
    · rw [show pairInd (R := R) α α γ δ = 0 by simp only [pairInd]; ring]
      ring
    obtain ⟨π, hπa, hπb⟩ := exists_perm_apply_two hab hαβ
    have e := congrFun (congrFun (congrFun (congrFun (hinv (inr π)) α) β) α) β
    rw [tensorAct4_inr] at e
    rw [← e, show π⁻¹ α = a by rw [← hπa]; simp, show π⁻¹ β = b by rw [← hπb]; simp]
    ring
  · push Not at h2
    refine ⟨0, funext fun α ↦ funext fun β ↦ funext fun γ ↦ funext fun δ ↦ ?_⟩
    rw [hsupp, h2 α β, show pairInd (R := R) β β γ δ = 0 by simp only [pairInd]; ring]
    simp

/-! ### `𝖵₃` -/

omit [Fintype ι] in
theorem kulkarniNomizu_single_sub_single_apply {a b e : ι} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    kulkarniNomizu (single a a (1 : R) - single b b 1) a e a e = 1 := by
  simp [kulkarniNomizu_apply, hae, hbe, Ne.symm hab, Ne.symm hae]

omit [Fintype ι] in
theorem isSymSqLambda2_kulkarniNomizu_of_diagonal {A : Matrix ι ι R}
    (hA : ∀ μ ν, μ ≠ ν → A μ ν = 0) : IsSymSqLambda2 (kulkarniNomizu A) :=
  isSymSqLambda2_kulkarniNomizu fun μ ν ↦ by
    rcases eq_or_ne μ ν with rfl | h
    · rfl
    · rw [hA ν μ (Ne.symm h), hA μ ν h]

/-- **`Hom_W(𝖵₃, Sym² Λ²)` is spanned by `h ↦ h ⊙ δ`** ([CA] Lemma
10.4:lem-hypercubic-decomposition (c) for `𝖵₃`, `𝖳³(h) = ∑_{μ<ν} (h_μ + h_ν) E_{μν}^{⊙2}`): an
equivariant linear map from the traceless diagonal matrices to `Sym² Λ²` is a multiple of
`kulkarniNomizu`. -/
theorem exists_eq_smul_kulkarniNomizu_tracelessDiagonal [CharZero R]
    (Φ : Matrix ι ι R →ₗ[R] ι → ι → ι → ι → R)
    (hΦ : ∀ A ∈ tracelessDiagonalSubmodule R, IsSymSqLambda2 (Φ A))
    (heq : ∀ r : SignedPerm ι, ∀ A ∈ tracelessDiagonalSubmodule R,
      Φ (congrAct r A) = tensorAct4 r (Φ A)) :
    ∃ c : R, ∀ A ∈ tracelessDiagonalSubmodule R, Φ A = c • kulkarniNomizu A := by
  classical
  set D : ι → ι → Matrix ι ι R := fun μ ν ↦ single μ μ 1 - single ν ν 1
  have hD : ∀ μ ν, D μ ν ∈ tracelessDiagonalSubmodule R := single_sub_single_mem
  -- the constant, read off at one triple of distinct indices
  obtain ⟨c, hc⟩ : ∃ c : R, ∀ a b e : ι, a ≠ b → a ≠ e → b ≠ e →
      (Φ (D a b) - c • kulkarniNomizu (D a b)) a e a e = 0 := by
    by_cases h3 : ∃ a b e : ι, a ≠ b ∧ a ≠ e ∧ b ≠ e
    · obtain ⟨a, b, e, hab, hae, hbe⟩ := h3
      refine ⟨Φ (D a b) a e a e, fun a' b' e' hab' hae' hbe' ↦ ?_⟩
      obtain ⟨π, hπa, hπb, hπe⟩ := exists_perm_apply_three hab hae hbe hab' hae' hbe'
      have hDπ : D a' b' = congrAct (inr π : SignedPerm ι) (D a b) := by
        simp only [D]; rw [congrAct_inr_single_sub_single, hπa, hπb]
      have e1 := congrFun (congrFun (congrFun (congrFun (heq (inr π) _ (hD a b)) a') e') a') e'
      rw [tensorAct4_inr, show π⁻¹ a' = a by rw [← hπa]; simp,
        show π⁻¹ e' = e by rw [← hπe]; simp, ← hDπ] at e1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [e1, kulkarniNomizu_single_sub_single_apply hab' hae' hbe']
      ring
    · push Not at h3
      exact ⟨0, fun a b e hab hae hbe ↦ absurd (h3 a b e hab hae) hbe⟩
  refine ⟨c, ?_⟩
  set Ψ : Matrix ι ι R →ₗ[R] ι → ι → ι → ι → R := Φ - c • kulkarniNomizu
  have hΨ : ∀ A ∈ tracelessDiagonalSubmodule R, IsSymSqLambda2 (Ψ A) := fun A hA ↦
    (hΦ A hA).sub_smul (isSymSqLambda2_kulkarniNomizu_of_diagonal hA.1) c
  have hΨeq : ∀ r : SignedPerm ι, ∀ A ∈ tracelessDiagonalSubmodule R,
      Ψ (congrAct r A) = tensorAct4 r (Ψ A) := fun r A hA ↦ by
    simp only [Ψ, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [heq r A hA, kulkarniNomizu_congrAct, tensorAct4_sub_smul]
  -- the value at a triple vanishes for all triples
  have key3 : ∀ μ ν β : ι, μ ≠ ν → μ ≠ β → ν ≠ β → Ψ (D μ ν) μ β μ β = 0 :=
    fun μ ν β h1 h2 h3 ↦ hc μ ν β h1 h2 h3
  have hzero : ∀ μ ν, Ψ (D μ ν) = 0 := by
    intro μ ν
    rcases eq_or_ne μ ν with rfl | hμν
    · simp [D]
    set Q := Ψ (D μ ν) with hQdef
    have hQ : IsSymSqLambda2 Q := hΨ _ (hD μ ν)
    have hs : ∀ κ, tensorAct4 (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) Q = Q := fun κ ↦ by
      rw [← hΨeq _ _ (hD μ ν), congrAct_inl_of_diagonal κ (hD μ ν).1]
    have hsw : tensorAct4 (inr (swap μ ν) : SignedPerm ι) Q = -Q := by
      rw [← hΨeq _ _ (hD μ ν)]
      simp only [D]
      rw [congrAct_swap_single_sub_single, map_neg]
    have hsw' : ∀ α β, Q (swap μ ν α) (swap μ ν β) (swap μ ν α) (swap μ ν β) = -Q α β α β :=
      fun α β ↦ by
        have := congrFun (congrFun (congrFun (congrFun hsw α) β) α) β
        rwa [tensorAct4_inr, Perm.inv_def, Equiv.symm_swap] at this
    have hdbl : ∀ α β, Q β α β α = Q α β α β := fun α β ↦ by
      rw [hQ.1, hQ.2.1, neg_neg]
    have hdiag : ∀ α β, Q α β α β = 0 := by
      intro α β
      by_cases hαβ : α = β
      · rw [hαβ]; exact eq_zero_of_eq_neg' (hQ.1 β β β β)
      have hneg : ∀ β', μ ≠ β' → ν ≠ β' → Q ν β' ν β' = 0 := fun β' h1 h2 ↦ by
        have h' := key3 ν μ β' (Ne.symm hμν) h2 h1
        have e : D μ ν = -D ν μ := by simp only [D]; abel
        rw [hQdef, e, map_neg]
        simp [h']
      by_cases hα : α = μ ∨ α = ν <;> by_cases hβ : β = μ ∨ β = ν
      · have e1 : swap μ ν α = β ∧ swap μ ν β = α := by
          rcases hα with h | h <;> rcases hβ with h' | h' <;>
            simp_all [swap_apply_left, swap_apply_right]
        have := hsw' α β
        rw [e1.1, e1.2, hdbl] at this
        exact eq_zero_of_eq_neg' this
      · push Not at hβ
        rcases hα with h | h
        · rw [h]; exact key3 μ ν β hμν (Ne.symm hβ.1) (Ne.symm hβ.2)
        · rw [h]; exact hneg β (Ne.symm hβ.1) (Ne.symm hβ.2)
      · push Not at hα
        rw [← hdbl]
        rcases hβ with h | h
        · rw [h]; exact key3 μ ν α hμν (Ne.symm hα.1) (Ne.symm hα.2)
        · rw [h]; exact hneg α (Ne.symm hα.1) (Ne.symm hα.2)
      · push Not at hα hβ
        have := hsw' α β
        rw [swap_apply_of_ne_of_ne hα.1 hα.2, swap_apply_of_ne_of_ne hβ.1 hβ.2] at this
        exact eq_zero_of_eq_neg' this
    funext α β γ δ
    rw [eq_pairInd_mul_of_inl_invariant hQ hs, hdiag, mul_zero]
    rfl
  intro A hA
  have := eq_zero_on_tracelessDiagonal Ψ hzero A hA
  simp only [Ψ, LinearMap.sub_apply, LinearMap.smul_apply] at this
  exact sub_eq_zero.1 this

/-! ### `𝖵₆` -/

omit [Fintype ι] in
theorem kulkarniNomizu_single_add_single_apply {a b e : ι} (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) :
    kulkarniNomizu (single a b (1 : R) + single b a 1) a e b e = 1 := by
  simp [kulkarniNomizu_apply, hab, hae, hbe, Ne.symm hab, Ne.symm hbe]

theorem congrAct_inl_single_add_single_eq (κ : ι) (ν ρ : ι) :
    congrAct (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) (single ν ρ (1 : R) + single ρ ν 1) =
      (coordSign (R := R) κ ν * coordSign κ ρ) • (single ν ρ (1 : R) + single ρ ν 1) := by
  ext x y
  rw [congrAct_inl_mulSingle_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, single_apply, smul_eq_mul]
  by_cases h1 : ν = x ∧ ρ = y
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [coordSign]
  by_cases h2 : ρ = x ∧ ν = y
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [coordSign, and_self, ite_true]
    by_cases hxy : ρ = ν
    · subst hxy; split_ifs <;> simp_all
    · simp only [hxy, Ne.symm hxy, false_and, ite_false, zero_add]
      ring
  simp [h1, h2]

/-- **`Hom_W(𝖵₆, Sym² Λ²)` is spanned by `A ↦ A ⊙ δ`** ([CA] Lemma
10.4:lem-hypercubic-decomposition (c) for `𝖵₆`, `𝖳⁶(e_σ ⊙ e_ρ) = ∑_κ E_{σκ} ⊙ E_{ρκ}`): an
equivariant linear map from the off-diagonal symmetric matrices to `Sym² Λ²` is a multiple of
`kulkarniNomizu`. The sign changes confine `Φ(E_{νρ} + E_{ρν})` to the components
`(νλ, ρλ)` and `(ρλ, νλ)` (`SignedPerm.eq_sum_pattern`), and the permutations carry one of them
to all. -/
theorem exists_eq_smul_kulkarniNomizu_offDiagonalSymm [CharZero R]
    (Φ : Matrix ι ι R →ₗ[R] ι → ι → ι → ι → R)
    (hΦ : ∀ A ∈ offDiagonalSymmSubmodule R, IsSymSqLambda2 (Φ A))
    (heq : ∀ r : SignedPerm ι, ∀ A ∈ offDiagonalSymmSubmodule R,
      Φ (congrAct r A) = tensorAct4 r (Φ A)) :
    ∃ c : R, ∀ A ∈ offDiagonalSymmSubmodule R, Φ A = c • kulkarniNomizu A := by
  classical
  set S : ι → ι → Matrix ι ι R := fun ν ρ ↦ single ν ρ 1 + single ρ ν 1
  have hS : ∀ ν ρ, ν ≠ ρ → S ν ρ ∈ offDiagonalSymmSubmodule R := fun ν ρ h ↦
    single_add_single_mem h
  obtain ⟨c, hc⟩ : ∃ c : R, ∀ a b e : ι, a ≠ b → a ≠ e → b ≠ e →
      (Φ (S a b) - c • kulkarniNomizu (S a b)) a e b e = 0 := by
    by_cases h3 : ∃ a b e : ι, a ≠ b ∧ a ≠ e ∧ b ≠ e
    · obtain ⟨a, b, e, hab, hae, hbe⟩ := h3
      refine ⟨Φ (S a b) a e b e, fun a' b' e' hab' hae' hbe' ↦ ?_⟩
      obtain ⟨π, hπa, hπb, hπe⟩ := exists_perm_apply_three hab hae hbe hab' hae' hbe'
      have hSπ : S a' b' = congrAct (inr π : SignedPerm ι) (S a b) := by
        simp only [S]; rw [congrAct_inr_single_add_single, hπa, hπb]
      have e1 := congrFun (congrFun (congrFun (congrFun (heq (inr π) _ (hS a b hab)) a') e')
        b') e'
      rw [tensorAct4_inr, show π⁻¹ a' = a by rw [← hπa]; simp,
        show π⁻¹ e' = e by rw [← hπe]; simp, show π⁻¹ b' = b by rw [← hπb]; simp,
        ← hSπ] at e1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [e1, kulkarniNomizu_single_add_single_apply hab' hae' hbe']
      ring
    · push Not at h3
      exact ⟨0, fun a b e hab hae hbe ↦ absurd (h3 a b e hab hae) hbe⟩
  refine ⟨c, ?_⟩
  set Ψ : Matrix ι ι R →ₗ[R] ι → ι → ι → ι → R := Φ - c • kulkarniNomizu
  have hΨ : ∀ A ∈ offDiagonalSymmSubmodule R, IsSymSqLambda2 (Ψ A) := fun A hA ↦
    (hΦ A hA).sub_smul (isSymSqLambda2_kulkarniNomizu hA.1) c
  have hΨeq : ∀ r : SignedPerm ι, ∀ A ∈ offDiagonalSymmSubmodule R,
      Ψ (congrAct r A) = tensorAct4 r (Ψ A) := fun r A hA ↦ by
    simp only [Ψ, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [heq r A hA, kulkarniNomizu_congrAct, tensorAct4_sub_smul]
  -- the six-index tensor of the values on the basis
  set T : ι → ι → ι → ι → ι → ι → R := fun ν ρ α β γ δ ↦ if ν = ρ then 0 else Ψ (S ν ρ) α β γ δ
  have h₂ : ∀ ν ρ α β γ δ, T ν ρ α β γ δ = -T ν ρ β α γ δ := fun ν ρ α β γ δ ↦ by
    simp only [T]
    split_ifs with h
    · simp
    · rw [(hΨ _ (hS ν ρ h)).1]
  have h₄ : ∀ ν ρ α β γ δ, T ν ρ α β γ δ = -T ν ρ α β δ γ := fun ν ρ α β γ δ ↦ by
    simp only [T]
    split_ifs with h
    · simp
    · rw [(hΨ _ (hS ν ρ h)).2.1]
  have hs : ∀ κ ν ρ α β γ δ, T ν ρ α β γ δ = coordSign κ ν * coordSign κ ρ *
      (coordSign κ α * coordSign κ β * coordSign κ γ * coordSign κ δ) * T ν ρ α β γ δ := by
    intro κ ν ρ α β γ δ
    simp only [T]
    split_ifs with h
    · simp
    · have e := congrFun (congrFun (congrFun (congrFun
        (hΨeq (inl (Pi.mulSingle κ (-1))) _ (hS ν ρ h)) α) β) γ) δ
      rw [show S ν ρ = single ν ρ 1 + single ρ ν 1 from rfl, congrAct_inl_single_add_single_eq,
        map_smul, tensorAct4_inl_mulSingle] at e
      simp only [Pi.smul_apply, smul_eq_mul] at e
      have hν := coordSign_mul_self_eq (R := R) κ ν
      have hρ := coordSign_mul_self_eq (R := R) κ ρ
      linear_combination (coordSign κ ν * coordSign κ ρ) * e -
        Ψ (single ν ρ 1 + single ρ ν 1) α β γ δ * (coordSign κ ρ * coordSign κ ρ) * hν -
        Ψ (single ν ρ 1 + single ρ ν 1) α β γ δ * hρ
  have hzero : ∀ ν ρ, ν ≠ ρ → Ψ (S ν ρ) = 0 := by
    intro ν ρ hνρ
    funext α β γ δ
    have e := eq_sum_pattern h₂ h₄ hs hνρ α β γ δ
    simp only [T, ite_eq_right hνρ] at e
    rw [e]
    refine sum_eq_zero fun l _ ↦ ?_
    split_ifs with hl
    · rfl
    · push Not at hl
      have h1 : Ψ (S ν ρ) ν l ρ l = 0 := hc ν ρ l hνρ (Ne.symm hl.1) (Ne.symm hl.2)
      have h2 : Ψ (S ν ρ) ρ l ν l = 0 := by rw [(hΨ _ (hS ν ρ hνρ)).2.2]; exact h1
      rw [h1, h2]
      simp
  intro A hA
  have := eq_zero_on_offDiagonalSymm Ψ (fun a b hab ↦ hzero a b hab) A hA
  simp only [Ψ, LinearMap.sub_apply, LinearMap.smul_apply] at this
  exact sub_eq_zero.1 this

/-! ### `Hom_W(V ⊗ 𝖵_r, R ⊕ Sym² Λ²) = 0` -/

theorem congrAct_negOne (A : Matrix ι ι R) : congrAct (negOne : SignedPerm ι) A = A := by
  ext μ ν
  simp [congrAct_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem tensorAct4_negOne (Q : ι → ι → ι → ι → R) : tensorAct4 (negOne : SignedPerm ι) Q = Q := by
  funext α β γ δ
  simp [tensorAct4]

/-- **`Hom_W(V ⊗ 𝖵_r, R) = 0`** ([CA] Lemma 10.4:lem-hypercubic-decomposition (d)): `−1` acts by
`−1` on `V` and trivially on matrices, so an invariant bilinear form on `V × U` vanishes. -/
theorem eq_zero_of_bilinear_invariant [CharZero R] {M : Type*} [AddCommGroup M] [Module R M]
    [NoZeroSMulDivisors R M] (Ψ : (ι → R) →ₗ[R] Matrix ι ι R →ₗ[R] M) (U : Set (Matrix ι ι R))
    (h : ∀ v, ∀ A ∈ U, Ψ ((negOne : SignedPerm ι) • v) (congrAct negOne A) = Ψ v A) :
    ∀ v, ∀ A ∈ U, Ψ v A = 0 := fun v A hA ↦ by
  have e := h v A hA
  rw [negOne_smul, congrAct_negOne, map_neg, LinearMap.neg_apply] at e
  have : (2 : R) • Ψ v A = 0 := by rw [two_smul]; nth_rw 1 [← e]; exact neg_add_cancel _
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- **`Hom_W(V ⊗ 𝖵_r, Sym² Λ²) = 0`** ([CA] Lemma 10.4:lem-hypercubic-decomposition (d)): `−1`
acts trivially on 4-tensors. -/
theorem eq_zero_of_bilinear_tensorAct4 [CharZero R]
    (Ψ : (ι → R) →ₗ[R] Matrix ι ι R →ₗ[R] ι → ι → ι → ι → R) (U : Set (Matrix ι ι R))
    (h : ∀ v, ∀ A ∈ U, Ψ ((negOne : SignedPerm ι) • v) (congrAct negOne A) =
      tensorAct4 negOne (Ψ v A)) :
    ∀ v, ∀ A ∈ U, Ψ v A = 0 :=
  eq_zero_of_bilinear_invariant Ψ U fun v A hA ↦ by rw [h v A hA, tensorAct4_negOne]

end SignedPerm
