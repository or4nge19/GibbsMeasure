/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-!
# Sums of squares of products over a finite product

For functions `φ i : G → R` on a finite type `G`, the product function `x ↦ ∏ i, φ i (x i)` on
`ι → G` has

* `∑ₓ (∏ i, φ i (x i))² = ∏ i, ∑ₛ φ i(s)²` (`Fintype.sum_prod_sq`);
* along a coordinate `ν`, translating by `e`,
  `∑ₓ (∏ i, φ i ((x + e_ν) i) - ∏ i, φ i (x i))² = ∑ₛ (φ ν (s + e) - φ ν s)² ∏_{i ≠ ν} ∑ₛ φ i(s)²`
  (`Fintype.sum_prod_add_single_sub_prod_sq`).

These are the `ℓ²` norms of a separable lattice function and of its differences.

Searched (pin `d13f23b7`): `Finset.prod_univ_sum`, `Fintype.prod_sum` (the expansion used here);
no squared or difference form.
-/

@[expose] public section

open Finset

namespace Fintype

variable {ι G R : Type*} [Fintype ι] [DecidableEq ι] [Fintype G]

/-- **The sum of squares of a product function**: `∑ₓ (∏ i, φ i (x i))² = ∏ i, ∑ₛ φ i(s)²`. -/
theorem sum_prod_sq [CommSemiring R] (φ : ι → G → R) :
    ∑ x : ι → G, (∏ i, φ i (x i)) ^ 2 = ∏ i, ∑ s, φ i s ^ 2 := by
  simp_rw [← Finset.prod_pow]
  exact (Fintype.prod_sum fun i s ↦ φ i s ^ 2).symm

/-- **The sum of squares of a difference of a product function along one coordinate**:
`∑ₓ (∏ i, φ i ((x + e_ν) i) - ∏ i, φ i (x i))² = ∑ₛ (φ ν (s + e) - φ ν s)² ∏_{i ≠ ν} ∑ₛ φ i(s)²`.
-/
theorem sum_prod_add_single_sub_prod_sq [AddGroup G] [CommRing R] (φ : ι → G → R) (ν : ι)
    (e : G) :
    ∑ x : ι → G, (∏ i, φ i ((x + Pi.single ν e : ι → G) i) - ∏ i, φ i (x i)) ^ 2 =
      (∑ s, (φ ν (s + e) - φ ν s) ^ 2) * ∏ i ∈ univ.erase ν, ∑ s, φ i s ^ 2 := by
  set ψ : ι → G → R := Function.update φ ν fun s ↦ φ ν (s + e) - φ ν s with hψ
  have hpt : ∀ x : ι → G,
      ∏ i, φ i ((x + Pi.single ν e : ι → G) i) - ∏ i, φ i (x i) = ∏ i, ψ i (x i) := by
    intro x
    have h1 : ∏ i ∈ univ.erase ν, φ i ((x + Pi.single ν e : ι → G) i) =
        ∏ i ∈ univ.erase ν, φ i (x i) :=
      prod_congr rfl fun i hi ↦ by
        rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi), add_zero]
    have h2 : ∏ i ∈ univ.erase ν, ψ i (x i) = ∏ i ∈ univ.erase ν, φ i (x i) :=
      prod_congr rfl fun i hi ↦ by simp only [hψ, Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase univ _ (mem_univ ν), ← mul_prod_erase univ (fun i ↦ φ i (x i))
      (mem_univ ν), ← mul_prod_erase univ (fun i ↦ ψ i (x i)) (mem_univ ν), h1, h2]
    simp only [hψ, Function.update_self, Pi.add_apply, Pi.single_eq_same]
    ring
  simp_rw [hpt]
  rw [sum_prod_sq, ← mul_prod_erase univ _ (mem_univ ν)]
  congr 1
  · simp only [hψ, Function.update_self]
  · exact prod_congr rfl fun i hi ↦ by
      simp only [hψ, Function.update_of_ne (ne_of_mem_erase hi)]

end Fintype
