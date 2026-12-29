/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Affine
/-!
# Coordinate mirrors as affine signed permutations

The coordinate normal `e_μ` is a mirror normal (`dotProduct_single_self_dvd_two`), so
`mirrorReflection (Pi.single μ 1) _ c` sends coordinate `μ` to `c - x μ` and fixes
all other coordinates. Reflections in distinct coordinate directions commute,
for every pair of mirror offsets, including site and link planes.
-/

@[expose] public section

open Matrix

/-- **The coordinate normals are mirror normals**: `e_μ ⬝ᵥ e_μ ∣ 2`, the hypothesis of
`AffineSignedPerm.mirrorReflection` for the coordinate mirrors `x_μ = c/2`. -/
theorem dotProduct_single_self_dvd_two {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι) :
    Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1 ∣ 2 := by
  simp

namespace AffineSignedPerm

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A coordinate mirror changes only its normal coordinate. -/
theorem mirrorReflection_single_smul_apply (μ : ι) (c : ℤ) (x : ι → R) (i : ι) :
    (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c • x) i =
      if i = μ then (c : R) - x i else x i := by
  rw [mirrorReflection_smul]
  rcases eq_or_ne i μ with rfl | hi
  · simp [Pi.single_apply, dotProduct]
    ring
  · simp [Pi.single_apply, hi]

/-- Coordinate mirrors in distinct directions commute at arbitrary offsets. -/
theorem mirrorReflection_single_comm {μ ν : ι} (hμν : μ ≠ ν) (c d : ℤ) :
    mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c *
        mirrorReflection (Pi.single ν 1) (dotProduct_single_self_dvd_two ν) d =
      mirrorReflection (Pi.single ν 1) (dotProduct_single_self_dvd_two ν) d *
        mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) c := by
  apply ext_smul (R := ℤ)
  intro x
  ext i
  simp only [mul_smul, mirrorReflection_single_smul_apply]
  split_ifs <;> simp_all

end AffineSignedPerm
