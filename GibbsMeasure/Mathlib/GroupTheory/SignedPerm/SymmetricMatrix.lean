/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.SkewAdjoint

/-!
# Signed permutations acting on symmetric matrices

The signed permutations of a finite `ι` act on matrices by congruence,
`A ↦ (toMatrix r) A (toMatrix r)ᵀ` (`SignedPerm.congrAct`). On the symmetric matrices
`Sym² V`, `V = R^ι`, this representation splits into three invariant pieces: the scalars
`𝖵₁ = R δ`, the traceless diagonal matrices `𝖵₃` (`tracelessDiagonalSubmodule`) and the
off-diagonal symmetric matrices `𝖵₆` (`offDiagonalSymmSubmodule`); every symmetric matrix is
uniquely the sum of its three parts (`eq_add_add_of_symm`, `eq_zero_of_add_add_eq_zero`).

* `𝖵₃` and `𝖵₆` are irreducible (`eq_bot_or_eq_tracelessDiagonalSubmodule`,
  `eq_bot_or_eq_offDiagonalSymmSubmodule`): the transpositions turn a non-constant diagonal into
  a difference `E_{μμ} − E_{νν}`, the sign changes isolate one pair `E_{μν} + E_{νμ}` of an
  off-diagonal matrix, and the permutations carry these to spanning sets.
* The three pieces are pairwise inequivalent: every equivariant map between two different ones
  vanishes (`eq_zero_of_scalar_to_tracelessDiagonal`, …), because the sign changes act trivially
  on the diagonal matrices and by a nontrivial character on each line of `𝖵₆`, and the
  permutations fix no nonzero traceless diagonal.
* `Hom_W(𝖵₃, R) = Hom_W(𝖵₆, R) = 0` (`eq_zero_of_invariant_tracelessDiagonal`,
  `eq_zero_of_invariant_offDiagonalSymm`).

## References

- [CA] Theorem 0, complete account, Ch. 10, Lemma 10.4:lem-hypercubic-decomposition (a), (b)
-/

@[expose] public section

open Equiv Finset Matrix SemidirectProduct

namespace SignedPerm

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]

/-- **The congruence action** `A ↦ (toMatrix r) A (toMatrix r)ᵀ` of the signed permutations on
matrices. -/
def congrAct (r : SignedPerm ι) (A : Matrix ι ι R) : Matrix ι ι R :=
  toMatrix R r * A * (toMatrix R r)ᵀ

theorem congrAct_apply (r : SignedPerm ι) (A : Matrix ι ι R) (μ ν : ι) :
    congrAct r A μ ν =
      ((r.left μ : ℤ) : R) * ((r.left ν : ℤ) : R) * A (r.right⁻¹ μ) (r.right⁻¹ ν) :=
  toMatrix_mul_mul_transpose_apply r A μ ν

omit [Fintype ι] [DecidableEq ι] in
/-- The signs of a signed permutation square to one. -/
theorem left_cast_mul_self (r : SignedPerm ι) (x : ι) :
    ((r.left x : ℤ) : R) * ((r.left x : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem congrAct_add (r : SignedPerm ι) (A B : Matrix ι ι R) :
    congrAct r (A + B) = congrAct r A + congrAct r B := by
  simp [congrAct, Matrix.mul_add, Matrix.add_mul]

theorem congrAct_smul (r : SignedPerm ι) (c : R) (A : Matrix ι ι R) :
    congrAct r (c • A) = c • congrAct r A := by
  simp [congrAct]

theorem congrAct_one (r : SignedPerm ι) : congrAct r (1 : Matrix ι ι R) = 1 := by
  ext μ ν
  rw [congrAct_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : μ = ν
  · subst h; simp [left_cast_mul_self]
  · simp [h]

theorem congrAct_inl_mulSingle_apply (κ : ι) (A : Matrix ι ι R) (μ ν : ι) :
    congrAct (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) A μ ν =
      (if μ = κ then -1 else 1) * (if ν = κ then -1 else 1) * A μ ν :=
  toMatrix_inl_mulSingle_mul_mul_transpose_apply κ A μ ν

theorem congrAct_inr (σ : Perm ι) (A : Matrix ι ι R) :
    congrAct (inr σ : SignedPerm ι) A = A.submatrix σ.symm σ.symm :=
  toMatrix_inr_mul_mul_transpose σ A

/-! ### The three pieces -/

variable (R) in
/-- **The traceless diagonal matrices** `𝖵₃`. -/
def tracelessDiagonalSubmodule : Submodule R (Matrix ι ι R) where
  carrier := {A | (∀ μ ν, μ ≠ ν → A μ ν = 0) ∧ ∑ μ, A μ μ = 0}
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    exact ⟨fun μ ν h ↦ by simp [hA μ ν h, hB μ ν h], by simp [sum_add_distrib, hA', hB']⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp⟩
  smul_mem' := by
    rintro c A ⟨hA, hA'⟩
    exact ⟨fun μ ν h ↦ by simp [hA μ ν h], by simp [← mul_sum, hA']⟩

variable (R) in
/-- **The off-diagonal symmetric matrices** `𝖵₆`. -/
def offDiagonalSymmSubmodule : Submodule R (Matrix ι ι R) where
  carrier := {A | (∀ μ ν, A ν μ = A μ ν) ∧ ∀ μ, A μ μ = 0}
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    exact ⟨fun μ ν ↦ by simp [hA μ ν, hB μ ν], fun μ ↦ by simp [hA' μ, hB' μ]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' := by
    rintro c A ⟨hA, hA'⟩
    exact ⟨fun μ ν ↦ by simp [hA μ ν], fun μ ↦ by simp [hA' μ]⟩

theorem congrAct_mem_tracelessDiagonal (r : SignedPerm ι) {A : Matrix ι ι R}
    (hA : A ∈ tracelessDiagonalSubmodule R) : congrAct r A ∈ tracelessDiagonalSubmodule R := by
  refine ⟨fun μ ν h ↦ ?_, ?_⟩
  · rw [congrAct_apply, hA.1 _ _ ((r.right⁻¹).injective.ne h), mul_zero]
  · simp only [congrAct_apply, left_cast_mul_self, one_mul]
    rw [Equiv.sum_comp (r.right⁻¹) fun μ ↦ A μ μ]
    exact hA.2

theorem congrAct_mem_offDiagonalSymm (r : SignedPerm ι) {A : Matrix ι ι R}
    (hA : A ∈ offDiagonalSymmSubmodule R) : congrAct r A ∈ offDiagonalSymmSubmodule R := by
  refine ⟨fun μ ν ↦ ?_, fun μ ↦ ?_⟩
  · rw [congrAct_apply, congrAct_apply, hA.1]; ring
  · rw [congrAct_apply, hA.2, mul_zero]

/-- **The decomposition `Sym² V = 𝖵₁ ⊕ 𝖵₃ ⊕ 𝖵₆`**: a symmetric matrix is its trace part, its
traceless diagonal part and its off-diagonal part. -/
theorem eq_add_add_of_symm [CharZero R] [Nonempty ι] {A : Matrix ι ι R}
    (hA : ∀ μ ν, A ν μ = A μ ν) :
    ∃ (c : R) (D O : Matrix ι ι R), D ∈ tracelessDiagonalSubmodule R ∧
      O ∈ offDiagonalSymmSubmodule R ∧ A = c • 1 + D + O := by
  have hn : (Fintype.card ι : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set c : R := (∑ μ, A μ μ) / Fintype.card ι
  refine ⟨c, diagonal (fun μ ↦ A μ μ) - c • 1, A - diagonal (fun μ ↦ A μ μ), ⟨fun μ ν h ↦ ?_, ?_⟩,
    ⟨fun μ ν ↦ ?_, fun μ ↦ ?_⟩, by abel⟩
  · simp [diagonal_apply_ne _ h, one_apply_ne h]
  · simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, c]
    field_simp
    ring
  · by_cases h : μ = ν
    · subst h; rfl
    · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h), hA μ ν]
  · simp

/-- **The decomposition is direct**. -/
theorem eq_zero_of_add_add_eq_zero [CharZero R] [Nonempty ι] {c : R} {D O : Matrix ι ι R}
    (hD : D ∈ tracelessDiagonalSubmodule R) (hO : O ∈ offDiagonalSymmSubmodule R)
    (h : c • 1 + D + O = 0) : c = 0 ∧ D = 0 ∧ O = 0 := by
  have hn : (Fintype.card ι : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hdiag : ∀ μ, c + D μ μ = 0 := fun μ ↦ by
    have := congrFun (congrFun h μ) μ
    simpa [hO.2 μ] using this
  have hc : c = 0 := by
    have hs : ∑ μ, (c + D μ μ) = 0 := sum_eq_zero fun μ _ ↦ hdiag μ
    rw [sum_add_distrib, hD.2, add_zero, sum_const, card_univ, nsmul_eq_mul] at hs
    exact (mul_eq_zero.1 hs).resolve_left hn
  have hD0 : D = 0 := by
    ext μ ν
    by_cases hμν : μ = ν
    · subst hμν; have := hdiag μ; rw [hc, zero_add] at this; exact this
    · exact hD.1 μ ν hμν
  refine ⟨hc, hD0, ?_⟩
  rw [hc, hD0, zero_smul, add_zero, zero_add] at h
  exact h

/-! ### Spanning sets -/

/-- A traceless diagonal matrix is `∑_a A_{aa} (E_{aa} − E_{a₀a₀})`. -/
theorem eq_sum_single_sub_single {A : Matrix ι ι R} (hA : A ∈ tracelessDiagonalSubmodule R)
    (a₀ : ι) : A = ∑ a, A a a • (single a a (1 : R) - single a₀ a₀ 1) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul,
    mul_sub]
  by_cases hxy : x = y
  · subst hxy
    simp only [and_self, mul_ite, mul_one, mul_zero, sum_sub_distrib, Fintype.sum_ite_eq']
    by_cases hx : a₀ = x
    · simp [hx, hA.2]
    · simp [hx]
  · have c1 : ∀ a, ¬(a = x ∧ a = y) := fun a h' ↦ hxy (h'.1.symm.trans h'.2)
    rw [hA.1 x y hxy]
    simp [c1]

/-- An off-diagonal symmetric matrix is `∑_{a,b} (A_{ab}/2) (E_{ab} + E_{ba})`. -/
theorem eq_sum_single_add_single [CharZero R] {A : Matrix ι ι R}
    (hA : A ∈ offDiagonalSymmSubmodule R) :
    A = ∑ a, ∑ b, (A a b / 2) • (single a b (1 : R) + single b a 1) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, single_apply, smul_eq_mul,
    mul_add, sum_add_distrib, ite_and, mul_ite, mul_one, mul_zero]
  simp only [Fintype.sum_ite_eq']
  have e1 : ∑ a, ∑ b, (if a = x then if b = y then A a b / 2 else 0 else 0) = A x y / 2 := by
    rw [Fintype.sum_eq_single x fun a ha ↦ by simp [ha]]
    simp
  rw [e1, hA.1 x y]
  ring

/-- A linear map vanishing on the differences `E_{aa} − E_{bb}` vanishes on `𝖵₃`. -/
theorem eq_zero_on_tracelessDiagonal {M : Type*} [AddCommGroup M] [Module R M]
    (Φ : Matrix ι ι R →ₗ[R] M) (h : ∀ a b, Φ (single a a (1 : R) - single b b 1) = 0) :
    ∀ A ∈ tracelessDiagonalSubmodule R, Φ A = 0 := fun A hA ↦ by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [show A = 0 from ext fun a ↦ isEmptyElim a, map_zero]
  rw [eq_sum_single_sub_single hA (Classical.arbitrary ι), map_sum]
  exact sum_eq_zero fun a _ ↦ by rw [map_smul, h, smul_zero]

omit [Fintype ι] in
/-- A linear map vanishing on the matrices `E_{ab} + E_{ba}`, `a ≠ b`, vanishes on `𝖵₆`. -/
theorem eq_zero_on_offDiagonalSymm [Finite ι] [CharZero R] {M : Type*} [AddCommGroup M]
    [Module R M] (Φ : Matrix ι ι R →ₗ[R] M)
    (h : ∀ a b, a ≠ b → Φ (single a b (1 : R) + single b a 1) = 0) :
    ∀ A ∈ offDiagonalSymmSubmodule R, Φ A = 0 := fun A hA ↦ by
  have := Fintype.ofFinite ι
  rw [eq_sum_single_add_single hA, map_sum]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [map_sum]
  refine sum_eq_zero fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab; rw [hA.2 a, zero_div, zero_smul, map_zero]
  · rw [map_smul, h a b hab, smul_zero]

/-! ### Irreducibility -/

/-- The difference `E_{μμ} − E_{νν}`. -/
theorem single_sub_single_mem (μ ν : ι) :
    single μ μ (1 : R) - single ν ν 1 ∈ tracelessDiagonalSubmodule R := by
  refine ⟨fun a b h ↦ ?_, ?_⟩
  · have h1 : ¬(μ = a ∧ μ = b) := fun h' ↦ h (h'.1.symm.trans h'.2)
    have h2 : ¬(ν = a ∧ ν = b) := fun h' ↦ h (h'.1.symm.trans h'.2)
    simp only [Matrix.sub_apply, single_apply, h1, h2, ite_false, sub_zero]
  · simp [single_apply, sum_sub_distrib]

theorem congrAct_inr_single_sub_single (σ : Perm ι) (μ ν : ι) :
    congrAct (inr σ : SignedPerm ι) (single μ μ (1 : R) - single ν ν 1) =
      single (σ μ) (σ μ) 1 - single (σ ν) (σ ν) 1 := by
  rw [congrAct_inr]
  ext a b
  simp only [submatrix_apply, Matrix.sub_apply, single_apply, Equiv.eq_symm_apply]

/-- **`𝖵₃` is irreducible**: a nonzero subspace of the traceless diagonal matrices stable under
the signed permutations is all of `𝖵₃`. -/
theorem eq_bot_or_eq_tracelessDiagonalSubmodule [CharZero R] {U : Submodule R (Matrix ι ι R)}
    (hU : U ≤ tracelessDiagonalSubmodule R)
    (hinv : ∀ r : SignedPerm ι, ∀ A ∈ U, congrAct r A ∈ U) :
    U = ⊥ ∨ U = tracelessDiagonalSubmodule R := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hD := hU hh
  obtain ⟨μ, ν, hμν⟩ : ∃ μ ν, h μ μ ≠ h ν ν := by
    by_contra hc
    push Not at hc
    apply hh0
    rcases isEmpty_or_nonempty ι with hne | hne
    · exact ext fun a ↦ isEmptyElim a
    have μ₀ : ι := Classical.arbitrary ι
    have hn : (Fintype.card ι : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h0 : h μ₀ μ₀ = 0 := by
      have := hD.2
      rw [sum_congr rfl fun μ _ ↦ hc μ μ₀, sum_const, card_univ, nsmul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hn
    ext a b
    by_cases hab : a = b
    · subst hab; rw [hc a μ₀, h0]; rfl
    · exact hD.1 a b hab
  have hne : μ ≠ ν := fun e ↦ hμν (e ▸ rfl)
  -- the transposition of `μ` and `ν`
  have hτ : h - congrAct (inr (swap μ ν) : SignedPerm ι) h =
      (h μ μ - h ν ν) • (single μ μ (1 : R) - single ν ν 1) := by
    rw [congrAct_inr]
    ext a b
    simp only [Matrix.sub_apply, submatrix_apply, Matrix.smul_apply, single_apply, smul_eq_mul,
      Equiv.symm_swap]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = μ
      · subst ha; simp [swap_apply_left, Ne.symm hne]
      · by_cases hb : a = ν
        · subst hb; simp [swap_apply_right, Ne.symm ha]
        · simp [swap_apply_of_ne_of_ne ha hb, Ne.symm ha, Ne.symm hb]
    · have h1 : ¬(μ = a ∧ μ = b) := fun h' ↦ hab (h'.1.symm.trans h'.2)
      have h2 : ¬(ν = a ∧ ν = b) := fun h' ↦ hab (h'.1.symm.trans h'.2)
      rw [hD.1 a b hab, hD.1 _ _ ((swap μ ν).injective.ne hab)]
      simp [h1, h2]
  have hE : single μ μ (1 : R) - single ν ν 1 ∈ U := by
    have := U.smul_mem (h μ μ - h ν ν)⁻¹ (hτ ▸ U.sub_mem hh (hinv _ h hh))
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hμν), one_smul] at this
  have hall : ∀ a b : ι, single a a (1 : R) - single b b 1 ∈ U := fun a b ↦ by
    rcases eq_or_ne a b with rfl | hab
    · rw [sub_self]; exact U.zero_mem
    · have hinj : ∀ {x y : ι}, x ≠ y → Function.Injective ![x, y] := fun {x y} hxy i j hij ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hxy
        · exact absurd hij.symm hxy
        · rfl
      obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair ![μ, ν] ![a, b] (hinj hne) (hinj hab)
      have := hinv (inr σ) _ hE
      rw [congrAct_inr_single_sub_single] at this
      simpa using (show σ μ = a from hσ 0) ▸ (show σ ν = b from hσ 1) ▸ this
  refine le_antisymm hU fun A hA ↦ ?_
  rw [eq_sum_single_sub_single hA μ]
  exact U.sum_mem fun a _ ↦ U.smul_mem _ (hall a μ)

omit [Fintype ι] in
/-- The symmetric elementary matrix `E_{μν} + E_{νμ}`. -/
theorem single_add_single_mem {μ ν : ι} (h : μ ≠ ν) :
    single μ ν (1 : R) + single ν μ 1 ∈ offDiagonalSymmSubmodule R := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · simp only [Matrix.add_apply, single_apply]
    split_ifs <;> simp_all
  · have c1 : ¬(μ = a ∧ ν = a) := fun h' ↦ h (h'.1.trans h'.2.symm)
    have c2 : ¬(ν = a ∧ μ = a) := fun h' ↦ h (h'.2.trans h'.1.symm)
    simp only [Matrix.add_apply, single_apply, c1, c2, ite_false, add_zero]

theorem congrAct_inr_single_add_single (σ : Perm ι) (μ ν : ι) :
    congrAct (inr σ : SignedPerm ι) (single μ ν (1 : R) + single ν μ 1) =
      single (σ μ) (σ ν) 1 + single (σ ν) (σ μ) 1 := by
  rw [congrAct_inr]
  ext a b
  simp only [submatrix_apply, Matrix.add_apply, single_apply, Equiv.eq_symm_apply]

/-- **`𝖵₆` is irreducible**: a nonzero subspace of the off-diagonal symmetric matrices stable
under the signed permutations is all of `𝖵₆`. -/
theorem eq_bot_or_eq_offDiagonalSymmSubmodule [CharZero R] {U : Submodule R (Matrix ι ι R)}
    (hU : U ≤ offDiagonalSymmSubmodule R)
    (hinv : ∀ r : SignedPerm ι, ∀ A ∈ U, congrAct r A ∈ U) :
    U = ⊥ ∨ U = offDiagonalSymmSubmodule R := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  obtain ⟨A, hA, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨μ, ν, hμν⟩ : ∃ μ ν, A μ ν ≠ 0 := by
    by_contra h
    exact hA0 (ext fun μ ν ↦ by_contra fun h' ↦ h ⟨μ, ν, h'⟩)
  have hS := hU hA
  have hne : μ ≠ ν := by
    rintro rfl
    exact hμν (hS.2 μ)
  set P : ι → Matrix ι ι R → Matrix ι ι R := fun κ X ↦
    X - congrAct (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) X
  have hP : ∀ κ, ∀ X ∈ U, P κ X ∈ U := fun κ X hX ↦ U.sub_mem hX (hinv _ X hX)
  have hP' : ∀ κ X a b, P κ X a b = if (a = κ ↔ b = κ) then 0 else 2 * X a b := by
    intro κ X a b
    simp only [P, Matrix.sub_apply, congrAct_inl_mulSingle_apply]
    by_cases ha : a = κ <;> by_cases hb : b = κ <;> simp [ha, hb] <;> ring
  have hB : P ν (P μ A) = (4 * A μ ν) • (single μ ν (1 : R) + single ν μ 1) := by
    ext a b
    rw [hP', hP']
    simp only [Matrix.smul_apply, Matrix.add_apply, single_apply, smul_eq_mul]
    by_cases h₁ : a = μ ∧ b = ν
    · obtain ⟨rfl, rfl⟩ := h₁
      simp [hne, Ne.symm hne]
      ring
    by_cases h₂ : a = ν ∧ b = μ
    · obtain ⟨rfl, rfl⟩ := h₂
      simp [hne, Ne.symm hne]
      linear_combination 4 * hS.1 b a
    have r₁ : ¬(μ = a ∧ ν = b) := fun h ↦ h₁ ⟨h.1.symm, h.2.symm⟩
    have r₂ : ¬(ν = a ∧ μ = b) := fun h ↦ h₂ ⟨h.1.symm, h.2.symm⟩
    simp only [r₁, r₂, ite_false, add_zero, mul_zero]
    split_ifs with c₁ c₂
    · rfl
    · exact mul_zero _
    · exfalso
      by_cases ha : a = ν
      · have hb : b ≠ ν := fun hb ↦ c₁ ⟨fun _ ↦ hb, fun _ ↦ ha⟩
        have haμ : a ≠ μ := fun h ↦ hne (h ▸ ha)
        have hbμ : b = μ := by
          by_contra hbμ
          exact c₂ ⟨fun h ↦ (haμ h).elim, fun h ↦ (hbμ h).elim⟩
        exact h₂ ⟨ha, hbμ⟩
      · have hb : b = ν := by
          by_contra hb
          exact c₁ ⟨fun h ↦ (ha h).elim, fun h ↦ (hb h).elim⟩
        have hbμ : b ≠ μ := fun h ↦ hne (h ▸ hb)
        have haμ : a = μ := by
          by_contra haμ
          exact c₂ ⟨fun h ↦ (haμ h).elim, fun h ↦ (hbμ h).elim⟩
        exact h₁ ⟨haμ, hb⟩
  have h4 : (4 : R) * A μ ν ≠ 0 :=
    mul_ne_zero (by rw [show (4 : R) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hμν
  have hE : single μ ν (1 : R) + single ν μ 1 ∈ U := by
    have := U.smul_mem (4 * A μ ν)⁻¹ (hB ▸ hP ν _ (hP μ A hA))
    rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at this
  have hall : ∀ a b : ι, a ≠ b → single a b (1 : R) + single b a 1 ∈ U := fun a b hab ↦ by
    have hinj : ∀ {x y : ι}, x ≠ y → Function.Injective ![x, y] := fun {x y} hxy i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hxy
      · exact absurd hij.symm hxy
      · rfl
    obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair ![μ, ν] ![a, b] (hinj hne) (hinj hab)
    have := hinv (inr σ) _ hE
    rw [congrAct_inr_single_add_single] at this
    simpa using (show σ μ = a from hσ 0) ▸ (show σ ν = b from hσ 1) ▸ this
  refine le_antisymm hU fun B hB' ↦ ?_
  rw [eq_sum_single_add_single hB']
  exact U.sum_mem fun a _ ↦ U.sum_mem fun b _ ↦ by
    by_cases hab : a = b
    · subst hab; rw [hB'.2 a, zero_div, zero_smul]; exact U.zero_mem
    · exact U.smul_mem _ (hall a b hab)

/-! ### The actions on the generators -/

theorem congrAct_swap_single_sub_single (a b : ι) :
    congrAct (inr (swap a b) : SignedPerm ι) (single a a (1 : R) - single b b 1) =
      -(single a a (1 : R) - single b b 1) := by
  rw [congrAct_inr_single_sub_single, swap_apply_left, swap_apply_right, neg_sub]

theorem congrAct_inl_single_add_single {a b : ι} (hab : a ≠ b) :
    congrAct (inl (Pi.mulSingle a (-1)) : SignedPerm ι) (single a b (1 : R) + single b a 1) =
      -(single a b (1 : R) + single b a 1) := by
  ext x y
  rw [congrAct_inl_mulSingle_apply]
  simp only [Matrix.neg_apply, Matrix.add_apply, single_apply]
  by_cases h1 : a = x ∧ b = y
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hab, Ne.symm hab]
  by_cases h2 : b = x ∧ a = y
  · obtain ⟨rfl, rfl⟩ := h2
    simp [hab, Ne.symm hab]
  simp [h1, h2]

theorem congrAct_inl_of_diagonal (κ : ι) {A : Matrix ι ι R}
    (hA : ∀ μ ν, μ ≠ ν → A μ ν = 0) :
    congrAct (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) A = A := by
  ext μ ν
  rw [congrAct_inl_mulSingle_apply]
  by_cases h : μ = ν
  · subst h; split_ifs <;> ring
  · rw [hA μ ν h, mul_zero]

/-! ### `Hom_W(𝖵₃, R) = Hom_W(𝖵₆, R) = 0` and inequivalence -/

/-- **`Hom_W(𝖵₃, R) = 0`**: an invariant linear functional on `𝖵₃` vanishes (the
transposition of `a` and `b` reverses `E_{aa} − E_{bb}`). -/
theorem eq_zero_of_invariant_tracelessDiagonal [CharZero R] {M : Type*} [AddCommGroup M]
    [Module R M] [NoZeroSMulDivisors R M] (f : Matrix ι ι R →ₗ[R] M)
    (hf : ∀ r : SignedPerm ι, ∀ A ∈ tracelessDiagonalSubmodule R, f (congrAct r A) = f A) :
    ∀ A ∈ tracelessDiagonalSubmodule R, f A = 0 :=
  eq_zero_on_tracelessDiagonal f fun a b ↦ by
    have e := hf (inr (swap a b)) _ (single_sub_single_mem a b)
    rw [congrAct_swap_single_sub_single, map_neg] at e
    have : (2 : R) • f (single a a 1 - single b b 1) = 0 := by rw [two_smul]; nth_rw 1 [← e]; abel
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- **`Hom_W(𝖵₆, R) = 0`**: an invariant linear functional on `𝖵₆` vanishes (the sign change at
`a` reverses `E_{ab} + E_{ba}`). -/
theorem eq_zero_of_invariant_offDiagonalSymm [CharZero R] {M : Type*} [AddCommGroup M]
    [Module R M] [NoZeroSMulDivisors R M] (f : Matrix ι ι R →ₗ[R] M)
    (hf : ∀ r : SignedPerm ι, ∀ A ∈ offDiagonalSymmSubmodule R, f (congrAct r A) = f A) :
    ∀ A ∈ offDiagonalSymmSubmodule R, f A = 0 :=
  eq_zero_on_offDiagonalSymm f fun a b hab ↦ by
    have e := hf (inl (Pi.mulSingle a (-1))) _ (single_add_single_mem hab)
    rw [congrAct_inl_single_add_single hab, map_neg] at e
    have : (2 : R) • f (single a b 1 + single b a 1) = 0 := by rw [two_smul]; nth_rw 1 [← e]; abel
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- **No equivariant map `𝖵₁ → 𝖵₃`**: a traceless diagonal matrix fixed by the permutations is
zero. -/
theorem eq_zero_of_scalar_to_tracelessDiagonal [CharZero R] {D : Matrix ι ι R}
    (hD : D ∈ tracelessDiagonalSubmodule R) (hinv : ∀ r : SignedPerm ι, congrAct r D = D) :
    D = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ext fun a ↦ isEmptyElim a
  have hn : (Fintype.card ι : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : ∀ a b, D a a = D b b := fun a b ↦ by
    have := congrFun (congrFun (hinv (inr (swap a b))) b) b
    rw [congrAct_inr, submatrix_apply, Equiv.symm_swap, swap_apply_right] at this
    exact this
  set a₀ := Classical.arbitrary ι
  have h0 : D a₀ a₀ = 0 := by
    have := hD.2
    rw [sum_congr rfl fun a _ ↦ hc a a₀, sum_const, card_univ, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hn
  ext a b
  by_cases hab : a = b
  · subst hab; rw [hc a a₀, h0]; rfl
  · exact hD.1 a b hab

/-- **No equivariant map `𝖵₁ → 𝖵₆`**: an off-diagonal symmetric matrix fixed by the sign changes
is zero. -/
theorem eq_zero_of_scalar_to_offDiagonalSymm [CharZero R] {O : Matrix ι ι R}
    (hO : O ∈ offDiagonalSymmSubmodule R) (hinv : ∀ r : SignedPerm ι, congrAct r O = O) :
    O = 0 := by
  ext a b
  by_cases hab : a = b
  · subst hab; exact hO.2 a
  · have := congrFun (congrFun (hinv (inl (Pi.mulSingle a (-1)))) a) b
    rw [congrAct_inl_mulSingle_apply] at this
    simp only [ite_true, Ne.symm hab, ite_false, mul_one, neg_mul, one_mul] at this
    have h2 : (2 : R) * O a b = 0 := by rw [two_mul]; nth_rw 1 [← this]; exact neg_add_cancel _
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **No equivariant map `𝖵₃ → 𝖵₆`**: the sign changes fix the diagonal matrices and fix no
nonzero off-diagonal one. -/
theorem eq_zero_of_tracelessDiagonal_to_offDiagonalSymm [CharZero R]
    (Φ : Matrix ι ι R →ₗ[R] Matrix ι ι R)
    (hΦ : ∀ A ∈ tracelessDiagonalSubmodule R, Φ A ∈ offDiagonalSymmSubmodule R)
    (heq : ∀ r : SignedPerm ι, ∀ A ∈ tracelessDiagonalSubmodule R,
      Φ (congrAct r A) = congrAct r (Φ A)) :
    ∀ A ∈ tracelessDiagonalSubmodule R, Φ A = 0 := fun A hA ↦ by
  ext a b
  by_cases hab : a = b
  · subst hab; exact (hΦ A hA).2 a
  · have e := congrFun (congrFun (heq (inl (Pi.mulSingle a (-1))) A hA) a) b
    rw [congrAct_inl_of_diagonal a hA.1, congrAct_inl_mulSingle_apply] at e
    simp only [ite_true, Ne.symm hab, ite_false, mul_one, neg_mul, one_mul] at e
    have h2 : (2 : R) * Φ A a b = 0 := by rw [two_mul]; nth_rw 2 [e]; exact add_neg_cancel _
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **No equivariant map `𝖵₆ → 𝖵₃`**: the sign change at `a` reverses `E_{ab} + E_{ba}` and fixes
the diagonal matrices. -/
theorem eq_zero_of_offDiagonalSymm_to_tracelessDiagonal [CharZero R]
    (Φ : Matrix ι ι R →ₗ[R] Matrix ι ι R)
    (hΦ : ∀ A ∈ offDiagonalSymmSubmodule R, Φ A ∈ tracelessDiagonalSubmodule R)
    (heq : ∀ r : SignedPerm ι, ∀ A ∈ offDiagonalSymmSubmodule R,
      Φ (congrAct r A) = congrAct r (Φ A)) :
    ∀ A ∈ offDiagonalSymmSubmodule R, Φ A = 0 :=
  eq_zero_on_offDiagonalSymm Φ fun a b hab ↦ by
    have hm := single_add_single_mem (R := R) hab
    have e := heq (inl (Pi.mulSingle a (-1))) _ hm
    rw [congrAct_inl_single_add_single hab, map_neg,
      congrAct_inl_of_diagonal a (hΦ _ hm).1] at e
    have : (2 : R) • Φ (single a b 1 + single b a 1) = 0 := by
      rw [two_smul]; nth_rw 1 [← e]; exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero

end SignedPerm
