/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Matrices that act on pulled-back vectors through their fibre sums

For maps `πr : ι' → ι` of the rows and `πc : κ' → κ` of the columns, a matrix `A : Matrix ι' κ' R`
maps every pulled-back vector `v ∘ πc` to the pullback `(A₁ v) ∘ πr` exactly when its column fibre
sums are the entries of `A₁`: `∑_{πc t = j} A(i', t) = A₁(πr i', j)`. The identity therefore
passes to the image of the entries under a ring homomorphism (e.g. from real to complex
matrices).

* `Matrix.mulVec_comp_eq_of_sum_filter`, `Matrix.sum_filter_eq_of_mulVec_comp`: the two
  directions;
* `Matrix.map_mulVec_comp_of_mulVec_comp`: the identity for `A.map f`, `A₁.map f`.
-/

@[expose] public section

open Finset

namespace Matrix

variable {R S : Type*} {ι ι' κ κ' : Type*}

/-- **A matrix whose column fibre sums are the entries of `A₁` acts on pullbacks through `A₁`**:
if `∑_{πc t = j} A(i', t) = A₁(πr i', j)`, then `A (v ∘ πc) = (A₁ v) ∘ πr`. -/
theorem mulVec_comp_eq_of_sum_filter [Fintype κ] [Fintype κ'] [DecidableEq κ] [CommSemiring R]
    (πr : ι' → ι) (πc : κ' → κ) {A : Matrix ι' κ' R} {A₁ : Matrix ι κ R}
    (hA : ∀ i' j, ∑ t with πc t = j, A i' t = A₁ (πr i') j) (v : κ → R) :
    A *ᵥ (fun t ↦ v (πc t)) = fun i' ↦ (A₁ *ᵥ v) (πr i') := by
  funext i'
  have key : (A *ᵥ fun t ↦ v (πc t)) i' = ∑ j, v j * ∑ t with πc t = j, A i' t := by
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_fiberwise_of_maps_to (g := πc) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_filter.1 ht).2, mul_comm]
  rw [key]
  simp only [mulVec, dotProduct, hA]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **The column fibre sums of a matrix that acts on pullbacks through `A₁` are the entries of
`A₁`**: if `A (v ∘ πc) = (A₁ v) ∘ πr` for every `v`, then `∑_{πc t = j} A(i', t) = A₁(πr i', j)`. -/
theorem sum_filter_eq_of_mulVec_comp [Fintype κ] [Fintype κ'] [DecidableEq κ] [CommSemiring R]
    (πr : ι' → ι) (πc : κ' → κ) {A : Matrix ι' κ' R} {A₁ : Matrix ι κ R}
    (hA : ∀ v : κ → R, A *ᵥ (fun t ↦ v (πc t)) = fun i' ↦ (A₁ *ᵥ v) (πr i')) (i' : ι') (j : κ) :
    ∑ t with πc t = j, A i' t = A₁ (πr i') j := by
  have h := congrFun (hA (Pi.single j 1)) i'
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_filter]
  exact h

/-- **The intertwining passes to the image of the entries under a ring homomorphism**: if
`A (v ∘ πc) = (A₁ v) ∘ πr` for every `v` over `R`, then `(A.map f) (v ∘ πc) = (A₁.map f v) ∘ πr`
for every `v` over `S`. -/
theorem map_mulVec_comp_of_mulVec_comp [Fintype κ] [Fintype κ'] [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (πr : ι' → ι) (πc : κ' → κ) {A : Matrix ι' κ' R}
    {A₁ : Matrix ι κ R}
    (hA : ∀ v : κ → R, A *ᵥ (fun t ↦ v (πc t)) = fun i' ↦ (A₁ *ᵥ v) (πr i')) (v : κ → S) :
    A.map f *ᵥ (fun t ↦ v (πc t)) = fun i' ↦ (A₁.map f *ᵥ v) (πr i') := by
  classical
  exact mulVec_comp_eq_of_sum_filter πr πc (fun i' j ↦ by
    simp only [map_apply]
    rw [← map_sum, sum_filter_eq_of_mulVec_comp πr πc hA i' j]) v

end Matrix
