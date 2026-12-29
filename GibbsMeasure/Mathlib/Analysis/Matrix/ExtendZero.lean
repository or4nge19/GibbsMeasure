/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# The extension by zero of a matrix along an injection

`Matrix.of_extend_mulVec_eq` (its action) and `Matrix.star_dotProduct_of_extend_mulVec` (its form).
-/

@[expose] public section

open Finset

namespace Matrix

variable {β β' : Type*} [Fintype β] [Fintype β'] {e : β' → β}

/-- The extension by zero of `G` along `e` acts on `w` as `G` on `w ∘ e`, extended by zero. -/
theorem of_extend_mulVec_eq (he : Function.Injective e) (G : Matrix β' β' ℂ) (w : β → ℂ) :
    (Matrix.of fun i j ↦ Function.extend e (fun a ↦ Function.extend e (G a) 0 j) 0 i) *ᵥ w =
      Function.extend e (G *ᵥ (w ∘ e)) 0 := by
  funext i
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    rw [he.extend_apply]
    simp only [mulVec, dotProduct, of_apply, he.extend_apply, Function.comp_apply]
    exact sum_extend_zero he (G a) (fun x y ↦ y * w x) fun x ↦ zero_mul _
  · rw [Function.extend_apply' _ _ _ hi]
    simp only [mulVec, dotProduct, of_apply, Function.extend_apply' _ _ _ hi, Pi.zero_apply,
      zero_mul, sum_const_zero]

/-- The form of the extension by zero of `G` is the form of `G` on the restrictions. -/
theorem star_dotProduct_of_extend_mulVec (he : Function.Injective e) (G : Matrix β' β' ℂ)
    (f g : β → ℂ) :
    star g ⬝ᵥ ((Matrix.of fun i j ↦ Function.extend e (fun a ↦ Function.extend e (G a) 0 j) 0 i) *ᵥ
      f) = star (g ∘ e) ⬝ᵥ (G *ᵥ (f ∘ e)) := by
  rw [of_extend_mulVec_eq he]
  simp only [dotProduct]
  exact sum_extend_zero he (G *ᵥ (f ∘ e)) (fun x y ↦ star (g x) * y) fun x ↦ mul_zero _

/-- info:
'Matrix.of_extend_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.of_extend_mulVec_eq

/-- info:
'Matrix.star_dotProduct_of_extend_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.star_dotProduct_of_extend_mulVec

end Matrix
