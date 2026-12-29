/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Insertion

/-!
# Diagonal weights and localisation on Fock space

Relabelling a local matrix, applying diagonal factors, and tensoring with the complementary
phase is its localisation followed by the global phase. This uses the existing `fockMap` and
`fockTensor`, over any commutative ring and any embedding of finite ordered mode sets.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ExteriorAlgebra

variable {R α κ : Type*} [CommRing R] [Fintype α] [LinearOrder α] [Fintype κ] [LinearOrder κ]

/-- Diagonal factors on a relabelled local matrix can be applied before relabelling, while
the phases on the local and complementary modes combine into the global Fock weight. -/
theorem fockTensor_fockMap_diagonal (f : α ↪ κ) (T : Matrix (Finset α) (Finset α) R)
    (d d' θ : κ → R) :
    let Λ := Finset.univ.map f
    fockTensor Λ (fockWeight d * fockMap f (T * fockWeight (fun m ↦ θ (f m))) * fockWeight d')
        (fockWeight fun m ↦ if m ∈ Λ then 0 else θ m) =
      fockTensor Λ (fockMap f (fockWeight (fun m ↦ d (f m)) * T *
        fockWeight (fun m ↦ d' (f m)))) 1 * fockWeight θ := by
  classical
  let Λ := Finset.univ.map f
  have hright (T : Matrix (Finset α) (Finset α) R) :
      fockMap f (T * fockWeight (fun m ↦ θ (f m))) = fockMap f T * fockWeight θ := by
    have key := fockMap_diagonal_mul_mul_diagonal f T (fun _ ↦ (1 : R)) θ
    change fockMap f (fockWeight (fun _ ↦ (1 : R)) * T * fockWeight (fun m ↦ θ (f m))) =
      fockWeight (fun _ ↦ (1 : R)) * fockMap f T * fockWeight θ at key
    simpa only [fockWeight_one, one_mul] using key
  have hdiag : fockWeight (fun m ↦ d (f m)) *
      (T * fockWeight (fun m ↦ θ (f m))) * fockWeight (fun m ↦ d' (f m)) =
      (fockWeight (fun m ↦ d (f m)) * T * fockWeight (fun m ↦ d' (f m))) *
        fockWeight (fun m ↦ θ (f m)) := by
    ext a b
    simp only [fockWeight, diagonal_mul, mul_diagonal]
    ring
  have hoff (A : Matrix (Finset κ) (Finset κ) R) :
      fockTensor Λ A (fockWeight fun m ↦ if m ∈ Λ then 0 else θ m) =
        fockTensor Λ A (fockWeight θ) := by
    have hp (a : Finset κ) :
        ∏ m ∈ a \ Λ, (if m ∈ Λ then 0 else θ m) = ∏ m ∈ a \ Λ, θ m :=
      Finset.prod_congr rfl fun m hm ↦ ite_eq_right (Finset.mem_sdiff.1 hm).2
    ext a b
    simp only [fockTensor, of_apply, fockWeight, diagonal_apply, hp]
  have hmap := fockMap_diagonal_mul_mul_diagonal f
    (T * fockWeight fun m ↦ θ (f m)) d d'
  change fockMap f (fockWeight (fun m ↦ d (f m)) *
    (T * fockWeight (fun m ↦ θ (f m))) * fockWeight (fun m ↦ d' (f m))) =
      fockWeight d * fockMap f (T * fockWeight (fun m ↦ θ (f m))) * fockWeight d' at hmap
  change fockTensor Λ _ _ = _
  rw [← hmap, hdiag, hright, hoff]
  have key := fockTensor_mul_diagonal Λ
    (fockMap f (fockWeight (fun m ↦ d (f m)) * T * fockWeight (fun m ↦ d' (f m))))
    (1 : Matrix (Finset κ) (Finset κ) R) θ
  simpa only [one_mul, fockWeight] using key


omit [Fintype κ] in
/-- The Fock tensor product preserves finite sums in its first factor. -/
theorem fockTensor_finsetSum_left {J : Type*} (s : Finset J) (Λ : Finset κ)
    (T : J → Matrix (Finset κ) (Finset κ) R) (M : Matrix (Finset κ) (Finset κ) R) :
    fockTensor Λ (∑ j ∈ s, T j) M = ∑ j ∈ s, fockTensor Λ (T j) M := by
  ext a b
  simp only [fockTensor, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]

omit [Fintype κ] in
/-- Relabelling a Fock matrix preserves finite sums. -/
theorem fockMap_finsetSum {J : Type*} (s : Finset J) (f : α ↪ κ)
    (T : J → Matrix (Finset α) (Finset α) R) :
    fockMap f (∑ j ∈ s, T j) = ∑ j ∈ s, fockMap f (T j) := by
  ext a b
  simp only [fockMap, Matrix.of_apply, Matrix.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i.map f = a <;> by_cases hj : j.map f = b <;>
    simp only [hi, hj, ↓reduceIte, Finset.mul_sum, Finset.sum_const_zero]

omit [Fintype κ] in
/-- Scalar multiplication of the first factor passes through the Fock tensor product. -/
theorem fockTensor_smul_left (Λ : Finset κ)
    (T M : Matrix (Finset κ) (Finset κ) R) (z : R) :
    fockTensor Λ (z • T) M = z • fockTensor Λ T M := by
  ext a b
  simp only [fockTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype κ] in
/-- Relabelling a Fock matrix preserves scalar multiplication. -/
theorem fockMap_smul (f : α ↪ κ) (T : Matrix (Finset α) (Finset α) R) (z : R) :
    fockMap f (z • T) = z • fockMap f T := by
  ext a b
  simp only [fockMap, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- A local matrix's covariance under diagonal mode weights survives the tensor inclusion
into a larger Fock space, with the same scalar character. -/
theorem fockTensor_fockMap_mul_fockWeight (f : α ↪ κ)
    (T : Matrix (Finset α) (Finset α) R) (d : κ → R) (z : R)
    (hT : fockWeight (fun m ↦ d (f m)) * T =
      z • (T * fockWeight (fun m ↦ d (f m)))) :
    fockWeight d * fockTensor (Finset.univ.map f) (fockMap f T) 1 =
      z • (fockTensor (Finset.univ.map f) (fockMap f T) 1 * fockWeight d) := by
  have hl : fockMap f (fockWeight (fun m ↦ d (f m)) * T) =
      fockWeight d * fockMap f T := by
    simpa only [fockWeight, Finset.prod_const_one, Matrix.diagonal_one,
      Matrix.mul_one] using fockMap_diagonal_mul_mul_diagonal f T d (fun _ ↦ 1)
  have hr : fockMap f (T * fockWeight (fun m ↦ d (f m))) =
      fockMap f T * fockWeight d := by
    simpa only [fockWeight, Finset.prod_const_one, Matrix.diagonal_one,
      Matrix.one_mul] using fockMap_diagonal_mul_mul_diagonal f T (fun _ ↦ 1) d
  have hmap : fockWeight d * fockMap f T = z • (fockMap f T * fockWeight d) := by
    rw [← hl, hT, fockMap_smul, hr]
  have hleft := fockTensor_diagonal_mul (Finset.univ.map f) (fockMap f T) 1 d
  have hright := fockTensor_mul_diagonal (Finset.univ.map f) (fockMap f T) 1 d
  simp only [Matrix.mul_one, Matrix.one_mul] at hleft hright
  change fockTensor _ (fockWeight d * fockMap f T) (fockWeight d) =
    fockWeight d * fockTensor _ (fockMap f T) 1 at hleft
  change fockTensor _ (fockMap f T * fockWeight d) (fockWeight d) =
    fockTensor _ (fockMap f T) 1 * fockWeight d at hright
  rw [← hleft, hmap, fockTensor_smul_left, hright]

end ExteriorAlgebra
