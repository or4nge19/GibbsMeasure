/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Kronecker

/-!
# Colour slices of a pair `X ⊗ₖ 1_κ`, `X ⊗ₖ 1_κ'`

Let `A` and `A'` be matrices whose relabellings are `X ⊗ₖ 1_κ` and `X ⊗ₖ 1_κ'` for ONE `X` (the
pairs of `Mathlib/Analysis/CStarAlgebra/Matrix/Kronecker`). Then the colour `i` of `A v` is the
colour `j` of `A' w` whenever the colour `j` of `w` is the colour `i` of `v`
(`Matrix.mulVec_apply_eq_mulVec_apply_of_kronecker_one`): a statement proved for `A'` at one
colour (`κ' = Unit`) holds for `A` colour by colour, with the same constants. A kernel vector
of `A'` lifted to one colour is a kernel vector of `A`
(`Matrix.mulVec_lift_eq_zero_of_kronecker_one`); at a one-point colour type `κ'`, a linear
equation (`Matrix.mulVec_eq_of_kronecker_one`) and the orthogonality to the kernel
(`Matrix.forall_star_dotProduct_eq_zero_of_kronecker_one`) restrict to every colour.

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/Matrix/Kronecker.lean`; the carrier's
`Kronecker.lean` has the action of one relabelled `X ⊗ₖ 1` on a colour
(`Matrix.mulVec_apply_eq_mulVec_of_submatrix_eq_kronecker_one`), not the comparison of two.
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

variable {R : Type*} [CommRing R] {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
  {a b α β α' β' : Type*}

/-- **Colour slices of a pair**: if `A` and `A'` relabelled are `X ⊗ₖ 1` at the colour types
`κ` and `κ'` for one `X`, and the colour `j` of `w` is the colour `i` of `v`, then the colour `j`
of `A' w` is the colour `i` of `A v`. -/
theorem mulVec_apply_eq_mulVec_apply_of_kronecker_one [Finite b] [Fintype β] [Fintype β']
    [Finite κ] [Finite κ'] {A : Matrix α β R} {A' : Matrix α' β' R} {eα : α ≃ a × κ}
    {eβ : β ≃ b × κ} {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'}
    (h : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    (v : β → R) (w : β' → R) (i : κ) (j : κ')
    (hw : ∀ y, w (eβ'.symm (y, j)) = v (eβ.symm (y, i))) (x : a) :
    (A *ᵥ v) (eα.symm (x, i)) = (A' *ᵥ w) (eα'.symm (x, j)) := by
  cases nonempty_fintype b
  obtain ⟨X, hX, hX'⟩ := h
  rw [mulVec_apply_eq_mulVec_of_submatrix_eq_kronecker_one hX,
    mulVec_apply_eq_mulVec_of_submatrix_eq_kronecker_one hX']
  simp only [hw]

/-- **A linear equation of a pair restricts to a colour**: at a colour type `κ'` with one point,
if `A v = w` and `v'`, `w'` are the colour `i` of `v`, `w`, then `A' v' = w'`. -/
theorem mulVec_eq_of_kronecker_one [Finite b] [Fintype β] [Fintype β'] [Finite κ] [Finite κ']
    [Subsingleton κ'] {A : Matrix α β R} {A' : Matrix α' β' R} {eα : α ≃ a × κ}
    {eβ : β ≃ b × κ} {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'}
    (h : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    (v : β → R) (w : α → R) (v' : β' → R) (w' : α' → R) (i : κ) (j : κ')
    (hv : ∀ y, v' (eβ'.symm (y, j)) = v (eβ.symm (y, i)))
    (hw : ∀ x, w' (eα'.symm (x, j)) = w (eα.symm (x, i))) (hvw : A *ᵥ v = w) :
    A' *ᵥ v' = w' := by
  funext r
  obtain ⟨x, j', rfl⟩ : ∃ x j', eα'.symm (x, j') = r := ⟨(eα' r).1, (eα' r).2, by simp⟩
  obtain rfl : j' = j := Subsingleton.elim _ _
  rw [← mulVec_apply_eq_mulVec_apply_of_kronecker_one h v v' i j' hv x, hvw, hw]

/-- **The lift to one colour of a kernel vector of a pair is a kernel vector**: if `A' v' = 0`, the
vector carried by the colour `i` with the colour `j` of `v'` there is in the kernel of `A`. -/
theorem mulVec_lift_eq_zero_of_kronecker_one [Finite b] [Fintype β] [Fintype β'] [Finite κ]
    [Finite κ'] {A : Matrix α β R} {A' : Matrix α' β' R} {eα : α ≃ a × κ} {eβ : β ≃ b × κ}
    {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'}
    (h : ∃ X : Matrix a b R, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    (v' : β' → R) (i : κ) (j : κ') (hv' : A' *ᵥ v' = 0) :
    A *ᵥ (fun r ↦ if (eβ r).2 = i then v' (eβ'.symm ((eβ r).1, j)) else 0) = 0 := by
  refine funext fun r ↦ ?_
  obtain ⟨x, i', rfl⟩ : ∃ x i', eα.symm (x, i') = r := ⟨(eα r).1, (eα r).2, by simp⟩
  by_cases hi : i' = i
  · rw [mulVec_apply_eq_mulVec_apply_of_kronecker_one h _ v' i' j (fun y ↦ by simp [hi]) x, hv']
    rfl
  · rw [mulVec_apply_eq_mulVec_apply_of_kronecker_one h _ 0 i' j (fun y ↦ by simp [hi]) x,
      mulVec_zero]
    rfl

/-- **Orthogonality to the kernel of a pair restricts to a colour**: at a colour type `κ'` with
one point, if `g ⊥ ker A` and `g'` is the colour `i` of `g`, then `g' ⊥ ker A'` (lift `δ' ∈ ker A'`
to the vector carried by the colour `i`, `Matrix.mulVec_lift_eq_zero_of_kronecker_one`). -/
theorem forall_star_dotProduct_eq_zero_of_kronecker_one {𝕜 : Type*} [RCLike 𝕜] [Finite a]
    [Finite b] [Fintype β] [Fintype β'] [Finite κ] [Finite κ'] [Subsingleton κ']
    {A : Matrix α β 𝕜} {A' : Matrix α' β' 𝕜} {eα : α ≃ a × κ} {eβ : β ≃ b × κ}
    {eα' : α' ≃ a × κ'} {eβ' : β' ≃ b × κ'}
    (h : ∃ X : Matrix a b 𝕜, A.submatrix eα.symm eβ.symm = X ⊗ₖ 1 ∧
      A'.submatrix eα'.symm eβ'.symm = X ⊗ₖ 1)
    (g : β → 𝕜) (g' : β' → 𝕜) (i : κ) (j : κ')
    (hg : ∀ y, g' (eβ'.symm (y, j)) = g (eβ.symm (y, i)))
    (hcrit : ∀ δ, A *ᵥ δ = 0 → star δ ⬝ᵥ g = 0) :
    ∀ δ', A' *ᵥ δ' = 0 → star δ' ⬝ᵥ g' = 0 := by
  cases nonempty_fintype a
  cases nonempty_fintype b
  cases nonempty_fintype κ'
  intro δ' hδ'
  have h1 := hcrit _ (mulVec_lift_eq_zero_of_kronecker_one h δ' i j hδ')
  have e1 : star (fun r ↦ if (eβ r).2 = i then δ' (eβ'.symm ((eβ r).1, j)) else 0) ⬝ᵥ g =
      ∑ y, star (δ' (eβ'.symm (y, j))) * g (eβ.symm (y, i)) :=
    sum_single_colour eβ i (fun r z ↦ star z * g r) (fun _ ↦ by simp)
      (fun y ↦ δ' (eβ'.symm (y, j)))
  have e2 : star δ' ⬝ᵥ g' = ∑ y, star (δ' (eβ'.symm (y, j))) * g' (eβ'.symm (y, j)) := by
    rw [dotProduct, ← eβ'.symm.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun y _ ↦ Fintype.sum_subsingleton _ j
  rw [e1] at h1
  rw [e2]
  simpa only [hg] using h1

end Matrix
