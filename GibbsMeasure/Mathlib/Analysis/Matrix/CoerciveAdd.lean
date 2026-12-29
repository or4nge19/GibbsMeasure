/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CoerciveSub

/-! # A coercive sum is bounded by twice its main part -/

@[expose] public section

open Finset

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- If `∑ Γ ‖v‖² ≤ C Re ⟨v, (A + B) v⟩`, `Re ⟨v, B v⟩ ≤ β ∑ Γ ‖v‖²` and `2 C β ≤ 1`, then
`Re ⟨v, (A + B) v⟩ ≤ 2 Re ⟨v, A v⟩`. -/
theorem re_star_dotProduct_add_mulVec_le_two_mul {A B : Matrix n n 𝕜} {Γ : n → ℝ}
    (hΓ : ∀ i, 0 ≤ Γ i) {C β : ℝ} (hC : 0 < C) (hβ : 0 ≤ β) (hCβ : 2 * (C * β) ≤ 1)
    (v : n → 𝕜) (h : ∑ i, Γ i * ‖v i‖ ^ 2 ≤ C * RCLike.re (star v ⬝ᵥ ((A + B) *ᵥ v)))
    (hB : RCLike.re (star v ⬝ᵥ (B *ᵥ v)) ≤ β * ∑ i, Γ i * ‖v i‖ ^ 2) :
    RCLike.re (star v ⬝ᵥ ((A + B) *ᵥ v)) ≤ 2 * RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
  have hS : 0 ≤ ∑ i, Γ i * ‖v i‖ ^ 2 := sum_nonneg fun i _ ↦ mul_nonneg (hΓ i) (sq_nonneg _)
  have hX : 0 ≤ RCLike.re (star v ⬝ᵥ ((A + B) *ᵥ v)) :=
    (mul_nonneg_iff_of_pos_left hC).1 (hS.trans h)
  have h1 := mul_le_mul_of_nonneg_left h hβ
  have h2 := mul_le_mul_of_nonneg_right hCβ hX
  have hsplit : RCLike.re (star v ⬝ᵥ ((A + B) *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (A *ᵥ v)) + RCLike.re (star v ⬝ᵥ (B *ᵥ v)) := by
    rw [add_mulVec, dotProduct_add, map_add]
  nlinarith only [h1, h2, hsplit, hB]

end Matrix

/-- info: 'Matrix.re_star_dotProduct_add_mulVec_le_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_add_mulVec_le_two_mul
