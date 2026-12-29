/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Elementary inequalities for the real scalar product

The two inequalities `0 ≤ x ⬝ᵥ x` and `2 |x ⬝ᵥ y| ≤ x ⬝ᵥ x + y ⬝ᵥ y` on `ι → ℝ`.  The second is
the polarisation bound; it is weaker than Cauchy–Schwarz but suffices wherever a bilinear energy
has to be dominated by a sum of one-site energies.

## Main results

* `Matrix.sub_dotProduct_sub`
* `Matrix.add_dotProduct_add_le`
* `Matrix.dotProduct_self_nonneg`
* `Matrix.two_mul_abs_dotProduct_le`
* `Matrix.sq_dotProduct_le`: Cauchy–Schwarz, `(x · y)² ≤ |x|² |y|²`
* `Matrix.sub_dotProduct_sub_le`
* `Matrix.sum_smul_dotProduct_sum_smul_le`: Jensen, `|∑ w_i v_i|² ≤ ∑ w_i |v_i|²` for convex weights
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- **The square of a difference**, `|u - v|² = |u|² - 2 u·v + |v|²`. -/
lemma sub_dotProduct_sub {α : Type*} [CommRing α] (u v : ι → α) :
    (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u]
  ring

/-- The real scalar product is positive semidefinite. -/
lemma dotProduct_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- **The polarisation bound** `2 |x · y| ≤ |x|² + |y|²`, from `0 ≤ |x ± y|²`. -/
lemma two_mul_abs_dotProduct_le (x y : ι → ℝ) : 2 * |x ⬝ᵥ y| ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have h1 : 0 ≤ (x - y) ⬝ᵥ (x - y) := dotProduct_self_nonneg _
  have h2 : 0 ≤ (x + y) ⬝ᵥ (x + y) := dotProduct_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x] at h1
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x] at h2
  rcases abs_cases (x ⬝ᵥ y) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> linarith

/-- **The parallelogram bound** `|u + v|² ≤ 2|u|² + 2|v|²`. -/
lemma add_dotProduct_add_le (u v : ι → ℝ) :
    (u + v) ⬝ᵥ (u + v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  have h := two_mul_abs_dotProduct_le u v
  have h2 := le_abs_self (u ⬝ᵥ v)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]
  linarith

/-- **The parallelogram bound** for a difference, `|u - v|² ≤ 2|u|² + 2|v|²`. -/
lemma sub_dotProduct_sub_le (u v : ι → ℝ) :
    (u - v) ⬝ᵥ (u - v) ≤ 2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v) := by
  simpa [sub_eq_add_neg] using add_dotProduct_add_le u (-v)

/-- **Cauchy–Schwarz** for the real scalar product, `(x · y)² ≤ |x|² |y|²`. -/
lemma sq_dotProduct_le (x y : ι → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- The scalar product of two vectors is bounded by the half-sum of their square lengths. -/
lemma dotProduct_le_half_add (x y : ι → ℝ) : x ⬝ᵥ y ≤ (x ⬝ᵥ x + y ⬝ᵥ y) / 2 := by
  have := two_mul_abs_dotProduct_le x y
  have h := le_abs_self (x ⬝ᵥ y)
  linarith

/-- **Jensen's inequality for the square length**: for weights `w ≥ 0` with `∑ w = 1`,
`|∑ w_i v_i|² ≤ ∑ w_i |v_i|²` (coordinatewise Cauchy–Schwarz,
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`). -/
lemma sum_smul_dotProduct_sum_smul_le {α : Type*} (s : Finset α) {w : α → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (v : α → ι → ℝ) :
    (∑ i ∈ s, w i • v i) ⬝ᵥ (∑ i ∈ s, w i • v i) ≤ ∑ i ∈ s, w i * (v i ⬝ᵥ v i) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s h0 (r := fun i ↦ w i * v i c)
    (g := fun i ↦ w i * (v i c * v i c)) (fun i hi ↦ mul_nonneg (h0 i hi) (mul_self_nonneg _))
    (fun i _ ↦ le_of_eq (by ring))
  rw [h1, one_mul, sq] at h
  exact h

end Matrix
