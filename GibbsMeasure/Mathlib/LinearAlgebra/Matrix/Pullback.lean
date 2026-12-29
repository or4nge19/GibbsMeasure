/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrix operators under pullback of finite index sets

Fibre sums characterize matrices that intertwine pullback. Invertibility descends along
surjective index maps, and inverses intertwine with the same pullback.
-/

@[expose] public section

open Finset

namespace Finset

variable {X X' : Type*} [Fintype X'] [DecidableEq X]

/-- The fibres of `π × id` are the fibres of `π`, times a point. -/
theorem sum_filter_prodMap_eq {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]
    (π : X' → X) (y : X × κ) (F : X' × κ → M) :
    ∑ s ∈ univ.filter (fun s : X' × κ ↦ (π s.1, s.2) = y), F s =
      ∑ x ∈ univ.filter (π · = y.1), F (x, y.2) := by
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : π x = y.1 <;> simp [hx, Prod.ext_iff]

end Finset

namespace Matrix

variable {R R' X X' α : Type*} [Fintype X] [Fintype X'] [DecidableEq X]

/-- **Pulling back along a map of the columns**: if the sums over the fibres of `π` of the rows of
`A'` are the rows of `A` read through `π'`, then `A' (v ∘ π) = (A v) ∘ π'`. -/
theorem mulVec_comp_of_sum_fiber [NonUnitalNonAssocSemiring α] {A' : Matrix R' X' α}
    {A : Matrix R X α} {π : X' → X} {π' : R' → R}
    (hA : ∀ r y, ∑ x ∈ univ.filter (π · = y), A' r x = A (π' r) y) (v : X → α) :
    (A' *ᵥ fun x ↦ v (π x)) = fun r ↦ (A *ᵥ v) (π' r) := by
  funext r
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_fiberwise univ π (fun x ↦ A' r x * v (π x))]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← hA r y, sum_mul]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]

omit [Fintype X] [Fintype X'] [DecidableEq X] in
/-- **Pulling back along a map of the rows of the adjoint**: if the sums over the fibres of `π'`
of the columns of `A'` are the columns of `A` read through `π`, then
`A'ᴴ (w ∘ π') = (Aᴴ w) ∘ π`. -/
theorem conjTranspose_mulVec_comp_of_sum_fiber [NonUnitalNonAssocSemiring α] [StarRing α]
    [Fintype R] [Fintype R'] [DecidableEq R] {A' : Matrix R' X' α} {A : Matrix R X α}
    {π : X' → X} {π' : R' → R}
    (hA : ∀ x r, ∑ s ∈ univ.filter (π' · = r), A' s x = A r (π x)) (w : R → α) :
    (A'ᴴ *ᵥ fun s ↦ w (π' s)) = fun x ↦ (Aᴴ *ᵥ w) (π x) := by
  funext x
  simp only [mulVec, dotProduct, conjTranspose_apply]
  rw [← Finset.sum_fiberwise univ π' (fun s ↦ star (A' s x) * w (π' s))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← hA x r, star_sum, sum_mul]
  exact sum_congr rfl fun s hs ↦ by rw [(mem_filter.1 hs).2]

/-- **Invertibility descends along a surjective map** intertwining two matrices. -/
theorem isUnit_of_mulVec_comp_surjective {K : Type*} [Field K] [DecidableEq X']
    {B : Matrix X X K} {B' : Matrix X' X' K} {π : X' → X} (hπ : Function.Surjective π)
    (hB : ∀ v, (B' *ᵥ fun x ↦ v (π x)) = fun x ↦ (B *ᵥ v) (π x)) (hB' : IsUnit B') :
    IsUnit B := by
  rw [← mulVec_injective_iff_isUnit] at hB' ⊢
  intro v w hvw
  have h : (fun x ↦ v (π x)) = fun x ↦ w (π x) := hB' (by simp only [hB, hvw])
  funext y
  obtain ⟨x, rfl⟩ := hπ y
  exact congrFun h x

/-- **The inverses of two intertwined invertible matrices are intertwined.** -/
theorem inv_mulVec_comp {K : Type*} [Field K] [DecidableEq X']
    {B : Matrix X X K} {B' : Matrix X' X' K} {π : X' → X}
    (hB : ∀ v, (B' *ᵥ fun x ↦ v (π x)) = fun x ↦ (B *ᵥ v) (π x)) (hB' : IsUnit B')
    (hBu : IsUnit B) (f : X → K) :
    (B'⁻¹ *ᵥ fun x ↦ f (π x)) = fun x ↦ (B⁻¹ *ᵥ f) (π x) := by
  have h1 : (B' *ᵥ fun x ↦ (B⁻¹ *ᵥ f) (π x)) = fun x ↦ f (π x) := by
    rw [hB, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hBu), one_mulVec]
  rw [← h1, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hB'), one_mulVec]

end Matrix
