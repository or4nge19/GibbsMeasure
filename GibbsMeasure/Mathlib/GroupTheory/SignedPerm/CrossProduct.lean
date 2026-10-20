/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Invariant bilinear and trilinear forms of the rotations of the cube

The signed permutations of `Fin 3` of sign `1` are the rotations of the cube, a subgroup of
`SO(3)` of order `24`. A bilinear form on `R³` invariant under them is a multiple of the dot
product (`SignedPerm.eq_mul_dotProduct_of_sign_eq_one`), and a trilinear form is a multiple of
the triple product `u ⬝ᵥ (v ⨯₃ w)` (`SignedPerm.eq_mul_triple_of_sign_eq_one`): the invariant
tensors of `SO(3)` in degrees two and three are `δ` and `ε`, already for this finite subgroup.
Sign changes of two coordinates kill the components with an index occurring an odd number of
times, the cyclic permutation identifies the rest, and a transposition composed with a sign
change makes `ε` alternating.
-/

@[expose] public section

open Equiv Finset Matrix SemidirectProduct

namespace SignedPerm

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

theorem eq_zero_of_eq_neg' {b : R} (h : b = -b) : b = 0 := by
  have h2 : (2 : R) * b = 0 := by
    rw [two_mul]
    nth_rw 1 [h]
    exact neg_add_cancel b
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

omit [IsDomain R] [CharZero R] in
theorem inl_smul_single (t : Fin 3 → ℤˣ) (i : Fin 3) :
    (inl t : SignedPerm (Fin 3)) • (Pi.single i 1 : Fin 3 → R) =
      ((t i : ℤ) : R) • Pi.single i 1 := by
  rw [inl_smul]
  ext j
  by_cases h : j = i
  · subst h
    simp [Units.smul_def]
  · simp [h]

omit [IsDomain R] [CharZero R] in
theorem inr_smul_single (σ : Perm (Fin 3)) (i : Fin 3) :
    (inr σ : SignedPerm (Fin 3)) • (Pi.single i 1 : Fin 3 → R) = Pi.single (σ i) 1 := by
  rw [smul_single]
  simp

theorem sign_inr_finRotate : sign (inr (finRotate 3) : SignedPerm (Fin 3)) = 1 := by
  rw [sign_inr]
  decide

/-- **Invariant bilinear forms of the rotations of the cube**: a bilinear form on `R³` invariant
under the signed permutations of sign `1` is a multiple of the dot product. -/
theorem eq_mul_dotProduct_of_sign_eq_one (B : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] R)
    (hB : ∀ r : SignedPerm (Fin 3), sign r = 1 → ∀ u v, B (r • u) (r • v) = B u v)
    (u v : Fin 3 → R) : B u v = B (Pi.single 0 1) (Pi.single 0 1) * (u ⬝ᵥ v) := by
  have hoff : ∀ i j : Fin 3, i ≠ j → B (Pi.single i 1) (Pi.single j 1) = 0 := fun i j hij ↦ by
    let t : Fin 3 → ℤˣ := fun k ↦ if k = j then 1 else -1
    have ht : sign (inl t : SignedPerm (Fin 3)) = 1 := by
      rw [sign_inl]
      fin_cases j <;> decide
    have h := hB (inl t) ht (Pi.single i 1) (Pi.single j 1)
    rw [inl_smul_single, inl_smul_single] at h
    simp only [t, ite_eq_right_iff.2 fun h ↦ (hij h).elim,
      ite_eq_left_iff.2 fun h ↦ (h rfl).elim, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at h
    exact eq_zero_of_eq_neg' (by simpa using h.symm)
  have hrot : ∀ i : Fin 3, B (Pi.single (finRotate 3 i) 1) (Pi.single (finRotate 3 i) 1) =
      B (Pi.single i 1) (Pi.single i 1) := fun i ↦ by
    rw [← inr_smul_single]
    exact hB _ sign_inr_finRotate _ _
  have h₁ := hrot 0
  have h₂ := hrot 1
  simp only [show finRotate 3 0 = 1 from rfl, show finRotate 3 1 = 2 from rfl] at h₁ h₂
  conv_lhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v]
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, dotProduct]
  rw [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide), hoff 1 2 (by decide),
    hoff 2 0 (by decide), hoff 2 1 (by decide), h₂, h₁]
  ring

/-- **Invariant trilinear forms of the rotations of the cube**: a trilinear form on `R³` invariant
under the signed permutations of sign `1` is a multiple of the triple product. -/
theorem eq_mul_triple_of_sign_eq_one
    (T : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] R)
    (hT : ∀ r : SignedPerm (Fin 3), sign r = 1 → ∀ u v w, T (r • u) (r • v) (r • w) = T u v w)
    (u v w : Fin 3 → R) :
    T u v w = T (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) * (u ⬝ᵥ (v ⨯₃ w)) := by
  have hzero : ∀ i j k : Fin 3, (∃ t : Fin 3 → ℤˣ, ∏ l, t l = 1 ∧ t i * t j * t k = -1) →
      T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = 0 := fun i j k ⟨t, ht, htijk⟩ ↦ by
    have h := hT (inl t) (by rw [sign_inl, ht]) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
    simp only [inl_smul_single, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have hc : ((t i : ℤ) : R) * (((t j : ℤ) : R) * ((t k : ℤ) : R)) = -1 := by
      rw [← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, htijk]
      simp
    exact eq_zero_of_eq_neg' (by
      linear_combination -h + T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) * hc)
  have hrot : ∀ i j k : Fin 3, T (Pi.single (finRotate 3 i) 1) (Pi.single (finRotate 3 j) 1)
      (Pi.single (finRotate 3 k) 1) = T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) :=
    fun i j k ↦ by
      rw [← inr_smul_single, ← inr_smul_single, ← inr_smul_single]
      exact hT _ sign_inr_finRotate _ _ _
  have hodd : T (Pi.single 1 1) (Pi.single 0 1) (Pi.single 2 1) =
      -T (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) := by
    let r : SignedPerm (Fin 3) := inl ![1, 1, -1] * inr (swap 0 1)
    have hr : sign r = 1 := by
      simp only [r, map_mul, sign_inl, sign_inr]
      decide
    have h := hT r hr (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
    simp only [r, mul_smul, inr_smul_single, inl_smul_single] at h
    rw [show (swap (0 : Fin 3) 1) 0 = 1 by decide, show (swap (0 : Fin 3) 1) 1 = 0 by decide,
      show (swap (0 : Fin 3) 1) 2 = 2 by decide] at h
    simp at h
    linear_combination -h
  have e₁ := hrot 0 1 2
  have e₂ := hrot 1 2 0
  have e₃ := hrot 1 0 2
  have e₄ := hrot 2 1 0
  simp only [show finRotate 3 0 = 1 from rfl, show finRotate 3 1 = 2 from rfl,
    show finRotate 3 2 = 0 from rfl] at e₁ e₂ e₃ e₄
  conv_lhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v, pi_eq_sum_univ' w]
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  simp (disch := decide) only [hzero, mul_zero, add_zero, zero_add]
  rw [e₂, e₁, e₄, e₃, hodd]
  simp only [cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

end SignedPerm
