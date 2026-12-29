/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization.Diagonal
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary changes of phase in Fock localisation

Mode phases act on occupations by their exterior products. Their unitary conjugation
commutes with the signed tensor inclusion, including the complementary occupations.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ExteriorAlgebra

/-- Exterior products of unitary mode phases form a unitary occupation matrix. -/
theorem fockWeight_mem_unitaryGroup {R I : Type*} [CommRing R] [StarRing R]
    [Fintype I] [DecidableEq I] {d : I → R} (hd : ∀ i, d i ∈ unitary R) :
    fockWeight d ∈ Matrix.unitaryGroup (Finset I) R := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    conjTranspose_fockWeight, fockWeight_mul]
  have h : d * star d = fun _ ↦ 1 := by
    funext i
    exact (hd i).2
  rw [h, fockWeight_one]

/-- Changing mode phases before signed tensor inclusion is conjugation by the full
occupation unitary. The complementary phases cancel, rather than being discarded. -/
theorem fockTensor_fockMap_conj_fockWeight {R α κ : Type*} [CommRing R] [StarRing R]
    [Fintype α] [LinearOrder α] [Fintype κ] [LinearOrder κ]
    (f : α ↪ κ) (T : Matrix (Finset α) (Finset α) R) {d : κ → R}
    (hd : ∀ i, d i ∈ unitary R) :
    fockTensor (Finset.univ.map f)
        (fockMap f (fockWeight (d ∘ f) * T * (fockWeight (d ∘ f))ᴴ)) 1 =
      fockWeight d * fockTensor (Finset.univ.map f) (fockMap f T) 1 * (fockWeight d)ᴴ := by
  have hcancel : fockWeight d * (fockWeight d)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (fockWeight_mem_unitaryGroup hd)
  have hleft := fockTensor_diagonal_mul (Finset.univ.map f) (fockMap f T) 1 d
  have hright := fockTensor_mul_diagonal (Finset.univ.map f)
    (fockWeight d * fockMap f T) (fockWeight d) (star d)
  simp only [Matrix.mul_one] at hleft
  change fockTensor _ (fockWeight d * fockMap f T) (fockWeight d) = _ at hleft
  change fockTensor _ ((fockWeight d * fockMap f T) * fockWeight (star d))
    (fockWeight d * fockWeight (star d)) = _ at hright
  rw [← conjTranspose_fockWeight, hcancel, hleft] at hright
  have hmap := fockMap_diagonal_mul_mul_diagonal f T d (star d)
  change fockMap f (fockWeight (d ∘ f) * T * fockWeight (star (d ∘ f))) =
    fockWeight d * fockMap f T * fockWeight (star d) at hmap
  rw [conjTranspose_fockWeight, hmap, ← conjTranspose_fockWeight]
  simpa only [conjTranspose_fockWeight, fockWeight, Matrix.diagonal_conjTranspose,
    Pi.star_def, star_prod] using hright

end ExteriorAlgebra
