/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The reduced determinant of a Hermitian matrix from its characteristic polynomial

For a Hermitian matrix the characteristic polynomial is `∏ᵢ (X - λᵢ)`
(`Matrix.IsHermitian.charpoly_eq`), so it is `X ^ #{λ = 0} * ∏_{λ ≠ 0} (X - λ)`
(`Matrix.IsHermitian.charpoly_eq_X_pow_mul_prod`). Consequently, if
`charpoly A = X ^ m * q` with `q(0) ≠ 0`, then `A` has exactly `card n - m` nonzero eigenvalues
and their product, the reduced determinant `det′ A`, is `(-1) ^ (card n - m) q(0)`
(`Matrix.IsHermitian.prod_eigenvalues_ne_zero_of_charpoly_eq`).
-/

@[expose] public section

open Polynomial Finset

theorem Polynomial.eq_and_eq_of_X_pow_mul_eq_X_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {a b : ℕ} {p q : R[X]} (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0)
    (h : X ^ a * p = X ^ b * q) : a = b ∧ p = q := by
  have key : ∀ {a b : ℕ} {p q : R[X]}, q.eval 0 ≠ 0 → X ^ a * p = X ^ b * q → a ≤ b := by
    intro a b p q hq h
    by_contra hab
    push Not at hab
    obtain ⟨c, rfl⟩ : ∃ c, a = b + (c + 1) := ⟨a - b - 1, by omega⟩
    rw [pow_add, mul_assoc] at h
    have h' := mul_left_cancel₀ (pow_ne_zero b X_ne_zero) h
    apply hq
    have := congrArg (eval 0) h'
    simpa using this.symm
  have hab : a = b := le_antisymm (key hq h) (key hp h.symm)
  subst hab
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero a X_ne_zero) h⟩

namespace Matrix.IsHermitian

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
  (hA : A.IsHermitian)

include hA in
theorem charpoly_eq_X_pow_mul_prod :
    A.charpoly = X ^ #{i | hA.eigenvalues i = 0} *
      ∏ i ∈ univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), (X - C (hA.eigenvalues i : 𝕜)) := by
  rw [hA.charpoly_eq, ← prod_filter_mul_prod_filter_not univ (fun i ↦ hA.eigenvalues i = 0)]
  congr 1
  rw [prod_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2, RCLike.ofReal_zero, map_zero,
    sub_zero], prod_const]

include hA in
/-- **The reduced determinant from the characteristic polynomial**: if
`charpoly A = X ^ m * q` with `q(0) ≠ 0`, then `A` has `card n - m` nonzero eigenvalues, with
product `(-1) ^ (card n - m) q(0)`. -/
theorem prod_eigenvalues_ne_zero_of_charpoly_eq {m : ℕ} {q : 𝕜[X]} (hq : q.eval 0 ≠ 0)
    (h : A.charpoly = X ^ m * q) :
    #{i | hA.eigenvalues i ≠ 0} = Fintype.card n - m ∧
      ((∏ i ∈ univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), hA.eigenvalues i : ℝ) : 𝕜) =
        (-1) ^ (Fintype.card n - m) * q.eval 0 := by
  set r := ∏ i ∈ univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), (X - C (hA.eigenvalues i : 𝕜))
  have hr : r.eval 0 = (-1) ^ #{i | hA.eigenvalues i ≠ 0} *
      ((∏ i ∈ univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), hA.eigenvalues i : ℝ) : 𝕜) := by
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C, zero_sub, prod_neg, RCLike.ofReal_prod]
  have hr0 : r.eval 0 ≠ 0 := by
    rw [hr]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
    rw [RCLike.ofReal_prod]
    exact prod_ne_zero_iff.2 fun i hi ↦ RCLike.ofReal_ne_zero.2 (mem_filter.1 hi).2
  obtain ⟨hm, hrq⟩ := Polynomial.eq_and_eq_of_X_pow_mul_eq_X_pow_mul hr0 hq
    ((charpoly_eq_X_pow_mul_prod hA).symm.trans h)
  have hcard : #{i | hA.eigenvalues i ≠ 0} = Fintype.card n - m := by
    rw [← hm, ← card_univ, ← card_filter_add_card_filter_not (s := univ)
      (fun i ↦ hA.eigenvalues i = 0)]
    simp
  refine ⟨hcard, ?_⟩
  rw [← hrq, hr, ← hcard, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]

end Matrix.IsHermitian
