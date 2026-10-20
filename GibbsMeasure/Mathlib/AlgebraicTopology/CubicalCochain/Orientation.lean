/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback

/-!
# Orientation of fixed directions and transpositions

A permutation fixing every direction of a cell preserves its orientation.
Exchanging two of its directions reverses it, in every degree and over any
commutative coefficient ring.
-/

@[expose] public section

namespace CubicalCochain

open Finset

variable {ι R : Type*} [LinearOrder ι] [CommRing R]

theorem orientation_one_of_forall_eq (σ : Equiv.Perm ι) (I : Finset ι)
    (h : ∀ i ∈ I, σ i = i) : orientation (R := R) σ (fun _ ↦ 1) I = 1 := by
  simp only [orientation, Units.val_one, Int.cast_one, prod_const_one, one_mul]
  apply prod_eq_one
  intro a ha
  apply prod_eq_one
  intro b hb
  have hab : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
  simp [h a ha, h b hb, hab]

/-- Swapping two directions present in a cell reverses its orientation. -/
theorem orientation_swap_of_mem {a b : ι} (hab : a ≠ b) {I : Finset ι}
    (ha : a ∈ I) (hb : b ∈ I) :
    orientation (R := R) (Equiv.swap a b) (fun _ ↦ 1) I = -1 := by
  let f (j x : ι) : R :=
    (if j < x ∧ Equiv.swap a b x < Equiv.swap a b j then -1 else 1) *
      (if x < j ∧ Equiv.swap a b j < Equiv.swap a b x then -1 else 1)
  have hba : b ∈ I.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hfix : orientation (R := R) (Equiv.swap a b) (fun _ ↦ 1)
      ((I.erase a).erase b) = 1 := by
    apply orientation_one_of_forall_eq
    intro i hi
    exact Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hi).2).1
      (mem_erase.mp hi).1
  have haa : f a a = 1 := by simp [f]
  have hbb : f b b = 1 := by simp [f]
  have hab' : f a b = -1 := by
    rcases lt_or_gt_of_ne hab with h | h <;> simp [f, h, h.not_gt]
  have hpair (i : ι) (hi : i ∈ (I.erase a).erase b) : f a i * f b i = 1 := by
    have hia := (mem_erase.mp (mem_erase.mp hi).2).1
    have hib := (mem_erase.mp hi).1
    simp only [f, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hia hib]
    rcases lt_or_gt_of_ne hab with hab | hba <;>
      rcases lt_or_gt_of_ne hia with hia | hai <;>
      rcases lt_or_gt_of_ne hib with hib | hbi <;>
      simp_all [lt_asymm]
  rw [orientation_eq_mul_erase _ _ ha, orientation_eq_mul_erase _ _ hba, hfix]
  simp only [Units.val_one, Int.cast_one]
  change (1 : R) * (1 * 1 * ∏ i ∈ I.erase a, f b i) * (∏ i ∈ I, f a i) = -1
  rw [← mul_prod_erase I (f a) ha, ← mul_prod_erase (I.erase a) (f a) hba,
    ← mul_prod_erase (I.erase a) (f b) hba, haa, hab', hbb]
  calc
    _ = -(∏ i ∈ (I.erase a).erase b, f a i * f b i) := by
      rw [prod_mul_distrib (f := f a) (g := f b)]
      ring
    _ = -1 := by rw [prod_eq_one hpair]

end CubicalCochain
