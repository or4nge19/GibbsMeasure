/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Periodize

/-!
# Periodization of matrices whose column fibre sums are constant along the row fibres

For maps `πr : ι' → ι` of the rows and `πc : κ' → κ` of the columns, and a section `σ` of `πr`,
a matrix `A` whose fibre sums `∑_{πc t = j} A(i', t)` depend on the row `i'` only through `πr i'`
acts on pulled-back vectors through its periodization `Matrix.periodize σ πc 1 A`:
`A (v ∘ πc) = (periodize σ πc 1 A v) ∘ πr`. This is the intertwining of a covariant kernel on a
cover with its periodic image kernel.

* `Matrix.mulVec_comp_eq_periodize_mulVec_comp`.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} {ι ι' κ κ' : Type*}

/-- **A matrix whose column fibre sums are constant on the row fibres acts on pullbacks through
its periodization**: if `∑_{πc t = j} A(i', t)` equals its value at the row `σ (πr i')`, then
`A (v ∘ πc) = (periodize σ πc 1 A v) ∘ πr`. -/
theorem mulVec_comp_eq_periodize_mulVec_comp [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [CommSemiring R] (σ : ι → ι') (πr : ι' → ι) (πc : κ' → κ) (A : Matrix ι' κ' R)
    (hA : ∀ i' j, ∑ t with πc t = j, A i' t = ∑ t with πc t = j, A (σ (πr i')) t)
    (v : κ → R) :
    A *ᵥ (fun t ↦ v (πc t)) = fun i' ↦ (periodize σ πc 1 A *ᵥ v) (πr i') := by
  have key : ∀ i', (A *ᵥ fun t ↦ v (πc t)) i' = ∑ j, v j * ∑ t with πc t = j, A i' t := by
    intro i'
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_fiberwise_of_maps_to (g := πc) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_filter.1 ht).2, mul_comm]
  funext i'
  rw [periodize_mulVec]
  simp only [Pi.one_apply, one_mul]
  rw [key, key]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hA]

end Matrix
