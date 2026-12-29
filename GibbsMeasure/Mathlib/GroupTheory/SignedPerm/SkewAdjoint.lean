/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Signed permutations acting on skew-symmetric matrices

The signed permutations of a finite `ι` act on matrices by congruence,
`A ↦ (toMatrix r) A (toMatrix r)ᵀ` (conjugation, since `(toMatrix r)ᵀ = toMatrix r⁻¹`), with
entries `t μ t ν A (σ⁻¹ μ) (σ⁻¹ ν)` for `r = ⟨t, σ⟩` (`toMatrix_mul_mul_transpose_apply`). On the
skew-symmetric matrices `skewAdjointMatricesSubmodule 1` (`Λ²`, the Lie algebra `𝔰𝔬(ι)`) this
representation has no invariant vector (`eq_zero_of_toMatrix_mul_mul_transpose_eq`) and is
irreducible (`eq_bot_or_eq_skewAdjointMatricesSubmodule`): the sign changes act on the basis
vectors `e_μ ∧ e_ν` (`skewSingle`) by pairwise distinct characters, so an invariant subspace is
spanned by the basis vectors it contains, and the permutations carry any one to all.

`negOne`, the central element `-1` that changes every sign, acts by `-1` on vectors
(`negOne_smul`, `toMatrix_negOne`), hence by `(-1)ⁿ` on `n`-tensors.
-/

@[expose] public section

open Equiv Finset Matrix SemidirectProduct

namespace SignedPerm

variable {ι R : Type*}

/-! ### The central element `-1` -/

/-- The signed permutation `-1`, changing every sign. -/
def negOne : SignedPerm ι :=
  inl fun _ ↦ -1

@[simp]
theorem negOne_left (i : ι) : (negOne : SignedPerm ι).left i = -1 :=
  rfl

@[simp]
theorem negOne_right : (negOne : SignedPerm ι).right = 1 :=
  rfl

theorem negOne_smul {M : Type*} [AddCommGroup M] (x : ι → M) :
    (negOne : SignedPerm ι) • x = -x := by
  ext i
  simp [smul_apply]

theorem toMatrix_negOne [Fintype ι] [DecidableEq ι] [CommRing R] :
    toMatrix R (negOne : SignedPerm ι) = -1 := by
  ext i j
  rw [toMatrix_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [Ne.symm h, h]

/-! ### The congruence action -/

variable [Fintype ι] [DecidableEq ι]

theorem toMatrix_mul_mul_transpose_apply [CommRing R] (r : SignedPerm ι) (A : Matrix ι ι R)
    (μ ν : ι) :
    (toMatrix R r * A * (toMatrix R r)ᵀ) μ ν =
      ((r.left μ : ℤ) : R) * ((r.left ν : ℤ) : R) * A (r.right⁻¹ μ) (r.right⁻¹ ν) := by
  have hrow : ∀ b, (toMatrix R r * A) μ b = ((r.left μ : ℤ) : R) * A (r.right⁻¹ μ) b := fun b ↦ by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (r.right⁻¹ μ) fun a ha ↦ by
      rw [toMatrix_apply, ite_eq_right_iff.2 fun h ↦ (ha (by simp [← h])).elim, zero_mul]]
    simp [toMatrix_apply]
  rw [Matrix.mul_apply, Fintype.sum_eq_single (r.right⁻¹ ν) fun b hb ↦ by
    rw [transpose_apply, toMatrix_apply, ite_eq_right_iff.2 fun h ↦ (hb (by simp [← h])).elim,
      mul_zero]]
  rw [hrow, transpose_apply, toMatrix_apply, ite_eq_left (by simp)]
  ring

theorem toMatrix_inl_mulSingle_mul_mul_transpose_apply [CommRing R] (κ : ι) (A : Matrix ι ι R)
    (μ ν : ι) :
    (toMatrix R (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) * A *
        (toMatrix R (inl (Pi.mulSingle κ (-1)) : SignedPerm ι))ᵀ) μ ν =
      (if μ = κ then -1 else 1) * (if ν = κ then -1 else 1) * A μ ν := by
  rw [toMatrix_mul_mul_transpose_apply]
  by_cases hμ : μ = κ <;> by_cases hν : ν = κ <;> simp [hμ, hν]

theorem toMatrix_inr_mul_mul_transpose [CommRing R] (σ : Perm ι) (A : Matrix ι ι R) :
    toMatrix R (inr σ : SignedPerm ι) * A * (toMatrix R (inr σ : SignedPerm ι))ᵀ =
      A.submatrix σ.symm σ.symm := by
  ext μ ν
  rw [toMatrix_mul_mul_transpose_apply]
  simp [Perm.inv_def]

/-! ### Skew-symmetric matrices -/

/-- The elementary skew-symmetric matrix `e_μ ∧ e_ν = c (E_{μν} - E_{νμ})`. -/
def _root_.Matrix.skewSingle [Zero R] [Sub R] (μ ν : ι) (c : R) : Matrix ι ι R :=
  single μ ν c - single ν μ c

omit [Fintype ι] in
theorem _root_.Matrix.skewSingle_apply [AddGroup R] (μ ν : ι) (c : R) (a b : ι) :
    skewSingle μ ν c a b =
      (if μ = a ∧ ν = b then c else 0) - (if ν = a ∧ μ = b then c else 0) := by
  simp [skewSingle, single_apply]

omit [Fintype ι] in
theorem _root_.Matrix.skewSingle_swap [AddCommGroup R] (μ ν : ι) (c : R) (a b : ι) :
    skewSingle μ ν c b a = -skewSingle μ ν c a b := by
  simp only [skewSingle_apply, @and_comm (μ = b), @and_comm (ν = b)]
  abel

theorem mem_skewAdjointMatricesSubmodule_one_iff [CommRing R] {A : Matrix ι ι R} :
    A ∈ skewAdjointMatricesSubmodule (1 : Matrix ι ι R) ↔ ∀ μ ν, A ν μ = -A μ ν := by
  rw [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    Matrix.mul_one, Matrix.one_mul]
  constructor
  · intro h μ ν
    simpa using congrFun (congrFun h μ) ν
  · intro h
    ext μ ν
    simpa using h μ ν

theorem _root_.Matrix.skewSingle_mem [CommRing R] (μ ν : ι) (c : R) :
    skewSingle μ ν c ∈ skewAdjointMatricesSubmodule (1 : Matrix ι ι R) :=
  mem_skewAdjointMatricesSubmodule_one_iff.2 fun a b ↦ skewSingle_swap μ ν c a b

theorem toMatrix_inr_mul_skewSingle_mul_transpose [CommRing R] (σ : Perm ι) (μ ν : ι) (c : R) :
    toMatrix R (inr σ : SignedPerm ι) * skewSingle μ ν c *
        (toMatrix R (inr σ : SignedPerm ι))ᵀ = skewSingle (σ μ) (σ ν) c := by
  rw [toMatrix_inr_mul_mul_transpose]
  ext a b
  simp only [submatrix_apply, skewSingle_apply, Equiv.eq_symm_apply]

/-- A skew-symmetric matrix is the sum of its halved entries times the elementary skew-symmetric
matrices. -/
theorem eq_sum_skewSingle [Field R] [NeZero (2 : R)] {A : Matrix ι ι R}
    (hA : A ∈ skewAdjointMatricesSubmodule (1 : Matrix ι ι R)) :
    A = ∑ μ, ∑ ν, skewSingle μ ν (A μ ν / 2) := by
  have hskew := mem_skewAdjointMatricesSubmodule_one_iff.1 hA
  ext a b
  simp only [Matrix.sum_apply, skewSingle_apply, sum_sub_distrib]
  have h₁ : ∑ μ, ∑ ν, (if μ = a ∧ ν = b then A μ ν / 2 else 0) = A a b / 2 := by
    simp [ite_and]
  have h₂ : ∑ μ, ∑ ν, (if ν = a ∧ μ = b then A μ ν / 2 else 0) = A b a / 2 := by
    simp [ite_and]
  rw [h₁, h₂, hskew a b]
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  field_simp
  ring

theorem diag_eq_zero_of_mem_skewAdjointMatricesSubmodule [CommRing R] [NoZeroDivisors R]
    [NeZero (2 : R)] {A : Matrix ι ι R}
    (hA : A ∈ skewAdjointMatricesSubmodule (1 : Matrix ι ι R)) (μ : ι) : A μ μ = 0 := by
  have h := mem_skewAdjointMatricesSubmodule_one_iff.1 hA μ μ
  have h2 : (2 : R) * A μ μ = 0 := by rw [two_mul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **No skew-symmetric matrix is invariant under the signed permutations**:
`Hom_{W_ι}(Λ², R) = 0`. The sign change at `μ` reverses the entry `A μ ν`, `ν ≠ μ`. -/
theorem eq_zero_of_toMatrix_mul_mul_transpose_eq [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]
    {A : Matrix ι ι R} (hA : A ∈ skewAdjointMatricesSubmodule (1 : Matrix ι ι R))
    (hinv : ∀ r : SignedPerm ι, toMatrix R r * A * (toMatrix R r)ᵀ = A) : A = 0 := by
  ext μ ν
  rcases eq_or_ne μ ν with rfl | h
  · exact diag_eq_zero_of_mem_skewAdjointMatricesSubmodule hA μ
  · have e := congrFun (congrFun (hinv (inl (Pi.mulSingle μ (-1)))) μ) ν
    rw [toMatrix_inl_mulSingle_mul_mul_transpose_apply] at e
    simp only [ite_true, Ne.symm h, ite_false, mul_one, neg_mul, one_mul] at e
    have h2 : (2 : R) * A μ ν = 0 := by rw [two_mul]; nth_rw 2 [← e]; exact add_neg_cancel _
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **`Λ² = 𝔰𝔬(ι)` is an irreducible representation of the signed permutations**: a subspace of
the skew-symmetric matrices stable under the congruences `A ↦ (toMatrix r) A (toMatrix r)ᵀ` is `⊥`
or all of them. The sign changes act on the basis vectors `e_μ ∧ e_ν` by pairwise distinct
characters, so the projections `½ (A - ε_κ A ε_κ)` of a nonzero `A ∈ U` isolate one of them, and
the permutations carry it to all. -/
theorem eq_bot_or_eq_skewAdjointMatricesSubmodule [Field R] [NeZero (2 : R)]
    {U : Submodule R (Matrix ι ι R)} (hU : U ≤ skewAdjointMatricesSubmodule (1 : Matrix ι ι R))
    (hinv : ∀ r : SignedPerm ι, ∀ A ∈ U, toMatrix R r * A * (toMatrix R r)ᵀ ∈ U) :
    U = ⊥ ∨ U = skewAdjointMatricesSubmodule (1 : Matrix ι ι R) := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  right
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  obtain ⟨A, hA, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨μ, ν, hμν⟩ : ∃ μ ν, A μ ν ≠ 0 := by
    by_contra h
    exact hA0 (ext fun μ ν ↦ by_contra fun h' ↦ h ⟨μ, ν, h'⟩)
  have hskew := mem_skewAdjointMatricesSubmodule_one_iff.1 (hU hA)
  have hne : μ ≠ ν := by
    rintro rfl
    exact hμν (diag_eq_zero_of_mem_skewAdjointMatricesSubmodule (hU hA) μ)
  set P : ι → Matrix ι ι R → Matrix ι ι R := fun κ X ↦
    X - toMatrix R (inl (Pi.mulSingle κ (-1)) : SignedPerm ι) * X *
      (toMatrix R (inl (Pi.mulSingle κ (-1)) : SignedPerm ι))ᵀ
  have hP : ∀ κ, ∀ X ∈ U, P κ X ∈ U := fun κ X hX ↦ U.sub_mem hX (hinv _ X hX)
  have hP' : ∀ κ X a b, P κ X a b = if (a = κ ↔ b = κ) then 0 else 2 * X a b := by
    intro κ X a b
    simp only [P, Matrix.sub_apply, toMatrix_inl_mulSingle_mul_mul_transpose_apply]
    by_cases ha : a = κ <;> by_cases hb : b = κ <;> simp [ha, hb] <;> ring
  have hB : P ν (P μ A) = skewSingle μ ν (4 * A μ ν) := by
    ext a b
    rw [hP', hP', skewSingle_apply]
    by_cases h₁ : a = μ ∧ b = ν
    · obtain ⟨rfl, rfl⟩ := h₁
      simp only [hne, Ne.symm hne, iff_false, iff_true, not_true_eq_false, ite_false, ite_true,
        and_self, sub_zero]
      ring
    by_cases h₂ : a = ν ∧ b = μ
    · obtain ⟨rfl, rfl⟩ := h₂
      simp only [hne, Ne.symm hne, iff_false, iff_true, not_true_eq_false, ite_false, ite_true,
        and_self, zero_sub]
      rw [hskew]
      ring
    have r₁ : ¬(μ = a ∧ ν = b) := fun h ↦ h₁ ⟨h.1.symm, h.2.symm⟩
    have r₂ : ¬(ν = a ∧ μ = b) := fun h ↦ h₂ ⟨h.1.symm, h.2.symm⟩
    simp only [r₁, r₂, ite_false, sub_zero]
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
  have hE : skewSingle μ ν (1 : R) ∈ U := by
    have := U.smul_mem (4 * A μ ν)⁻¹ (hB ▸ hP ν _ (hP μ A hA))
    have e : (4 * A μ ν)⁻¹ • skewSingle μ ν (4 * A μ ν) = skewSingle μ ν (1 : R) := by
      ext a b
      simp only [Matrix.smul_apply, skewSingle_apply, smul_eq_mul, mul_sub]
      split_ifs <;> simp only [mul_zero, sub_zero, zero_sub, inv_mul_cancel₀ h4]
    rwa [e] at this
  have hall : ∀ κ l (c : R), skewSingle κ l c ∈ U := fun κ l c ↦ by
    have hsm : skewSingle κ l c = c • skewSingle κ l (1 : R) := by
      ext a b
      simp only [Matrix.smul_apply, skewSingle_apply, smul_eq_mul, mul_sub]
      split_ifs <;> simp
    rw [hsm]
    refine U.smul_mem _ ?_
    rcases eq_or_ne κ l with rfl | hκl
    · have : skewSingle κ κ (1 : R) = 0 := by ext a b; simp [skewSingle_apply]
      exact this ▸ U.zero_mem
    · have hinj : ∀ {x y : ι}, x ≠ y → Function.Injective ![x, y] := fun {x y} hxy i j hij ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hxy
        · exact absurd hij.symm hxy
        · rfl
      obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair ![μ, ν] ![κ, l] (hinj hne) (hinj hκl)
      have := hinv (inr σ) _ hE
      rw [toMatrix_inr_mul_skewSingle_mul_transpose] at this
      simpa using (show σ μ = κ from hσ 0) ▸ (show σ ν = l from hσ 1) ▸ this
  refine le_antisymm hU fun A' hA' ↦ ?_
  rw [eq_sum_skewSingle hA']
  exact U.sum_mem fun κ _ ↦ U.sum_mem fun l _ ↦ hall κ l _

end SignedPerm
