/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Basic

/-!
# Signed permutations acting on tensor components

A signed permutation `r = ⟨t, σ⟩` of `ι` acts on the components `c : (κ → ι) → R` of a tensor in
`(R^ι)^{⊗κ}` by `(r • c) i = (∏ₖ t (i k)) * c (σ⁻¹ ∘ i)` (`tensorSMul`), the `κ`-th tensor
power of the action on `R^ι`. This is an action (`tensorSMul_one`, `tensorSMul_mul`), and the sum
`tensorAverage c = ∑ r, r • c` over a finite `ι` is invariant (`tensorSMul_tensorAverage`): its
components are unchanged by relabelling the index values (`tensorAverage_comp`) and are fixed by
every sign change (`prod_mul_tensorAverage`), the hypotheses of the parity rule
`SignedPerm.even_card_filter_of_forall_prod_mul_eq`.

The matrix of `r` acts on families of vectors of any module as `r` does
(`sum_toMatrix_smul`).
-/

@[expose] public section

open Equiv Finset SemidirectProduct

namespace SignedPerm

variable {ι κ R : Type*} [CommRing R] [Fintype κ]

/-- The action of a signed permutation on tensor components:
`(r • c) i = (∏ₖ t (i k)) * c (σ⁻¹ ∘ i)` for `r = ⟨t, σ⟩`. -/
def tensorSMul (r : SignedPerm ι) (c : (κ → ι) → R) : (κ → ι) → R :=
  fun i ↦ (∏ k, ((r.left (i k) : ℤ) : R)) * c (fun k ↦ r.right⁻¹ (i k))

@[simp]
theorem tensorSMul_one (c : (κ → ι) → R) : tensorSMul 1 c = c := by
  funext i
  simp [tensorSMul]

theorem tensorSMul_mul (r r' : SignedPerm ι) (c : (κ → ι) → R) :
    tensorSMul (r * r') c = tensorSMul r (tensorSMul r' c) := by
  funext i
  simp only [tensorSMul, mul_left_apply, Units.val_mul, Int.cast_mul, prod_mul_distrib,
    mul_right, _root_.mul_inv_rev, Perm.mul_apply, mul_assoc]

theorem tensorSMul_inl (t : ι → ℤˣ) (c : (κ → ι) → R) (i : κ → ι) :
    tensorSMul (inl t) c i = (∏ k, ((t (i k) : ℤ) : R)) * c i := by
  simp [tensorSMul]

theorem tensorSMul_inr (σ : Perm ι) (c : (κ → ι) → R) (i : κ → ι) :
    tensorSMul (inr σ) c i = c (fun k ↦ σ⁻¹ (i k)) := by
  simp [tensorSMul]

variable [Fintype ι] [DecidableEq ι]

/-- The sum `∑ r, r • c` of the tensor components over the signed permutations. -/
def tensorAverage (c : (κ → ι) → R) : (κ → ι) → R :=
  ∑ r : SignedPerm ι, tensorSMul r c

omit [Fintype ι] [DecidableEq ι] in
theorem tensorSMul_sum (r : SignedPerm ι) {α : Type*} (s : Finset α) (c : α → (κ → ι) → R) :
    tensorSMul r (∑ a ∈ s, c a) = ∑ a ∈ s, tensorSMul r (c a) := by
  funext i
  simp [tensorSMul, Finset.sum_apply, mul_sum]

/-- The sum over the signed permutations is invariant. -/
theorem tensorSMul_tensorAverage (r : SignedPerm ι) (c : (κ → ι) → R) :
    tensorSMul r (tensorAverage c) = tensorAverage c := by
  rw [tensorAverage, tensorSMul_sum]
  simp_rw [← tensorSMul_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun _ ↦ rfl

/-- The components of the invariant tensor are unchanged by relabelling the index values. -/
theorem tensorAverage_comp (c : (κ → ι) → R) (σ : Perm ι) (i : κ → ι) :
    tensorAverage c (fun k ↦ σ (i k)) = tensorAverage c i := by
  have h := congrFun (tensorSMul_tensorAverage (inr σ) c) (fun k ↦ σ (i k))
  rw [tensorSMul_inr] at h
  simpa using h.symm

/-- The components of the invariant tensor are fixed by every sign change. -/
theorem prod_mul_tensorAverage (c : (κ → ι) → R) (t : ι → ℤˣ) (i : κ → ι) :
    (∏ k, ((t (i k) : ℤ) : R)) * tensorAverage c i = tensorAverage c i := by
  rw [← tensorSMul_inl, tensorSMul_tensorAverage]

/-- The matrix of a signed permutation acts on a family of vectors as the signed permutation:
`∑ₐ (toMatrix r)_{μa} • v a = t μ • v (σ⁻¹ μ)`. -/
theorem sum_toMatrix_smul {M : Type*} [AddCommGroup M] [Module R M] (r : SignedPerm ι)
    (v : ι → M) (μ : ι) :
    ∑ a, toMatrix R r μ a • v a = ((r.left μ : ℤ) : R) • v (r.right⁻¹ μ) := by
  rw [Fintype.sum_eq_single (r.right⁻¹ μ) fun a ha ↦ by
    rw [toMatrix_apply, ite_eq_right_iff.2 fun h ↦ (ha (by simp [← h])).elim, zero_smul]]
  simp [toMatrix_apply]

end SignedPerm
