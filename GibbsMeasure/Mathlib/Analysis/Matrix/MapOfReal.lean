/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive

/-!
# Real rectangular matrices on complex vectors: the square length of the image

For a real matrix `P`, the square length of `P x` at a complex vector `x` is the sum of the square
lengths of `P (Re x)` and `P (Im x)`; hence a bound `|P r|² ≤ c |r|²` on the real vectors holds on
the complex ones. The square case `Re ⟨ψ, S ψ⟩` is `Matrix.re_star_dotProduct_map_ofReal_mulVec`.
-/

@[expose] public section

open Finset

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **A real rectangular matrix on complex vectors**: `|P x|² = |P Re x|² + |P Im x|²`. -/
theorem re_star_dotProduct_map_ofReal_mulVec_self (P : Matrix m n ℝ) (x : n → ℂ) :
    RCLike.re (star (P.map Complex.ofRealHom *ᵥ x) ⬝ᵥ (P.map Complex.ofRealHom *ᵥ x)) =
      (P *ᵥ fun j ↦ (x j).re) ⬝ᵥ (P *ᵥ fun j ↦ (x j).re) +
        (P *ᵥ fun j ↦ (x j).im) ⬝ᵥ (P *ᵥ fun j ↦ (x j).im) := by
  have hre (i : m) : ((P.map Complex.ofRealHom *ᵥ x) i).re = (P *ᵥ fun j ↦ (x j).re) i := by
    simp only [mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe, Complex.re_sum,
      Complex.re_ofReal_mul]
  have him (i : m) : ((P.map Complex.ofRealHom *ᵥ x) i).im = (P *ᵥ fun j ↦ (x j).im) i := by
    simp only [mulVec, dotProduct, map_apply, Complex.ofRealHom_eq_coe, Complex.im_sum,
      Complex.im_ofReal_mul]
  rw [re_star_dotProduct_self]
  simp only [dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← hre, ← him, Complex.sq_norm, Complex.normSq_apply]

/-- **A bound of a real matrix on the real vectors holds on the complex vectors**: if
`|P r|² ≤ c |r|²` for every real `r`, then `|P x|² ≤ c |x|²` for every complex `x`. -/
theorem re_star_dotProduct_map_ofReal_mulVec_self_le {P : Matrix m n ℝ} {c : ℝ}
    (h : ∀ r : n → ℝ, (P *ᵥ r) ⬝ᵥ (P *ᵥ r) ≤ c * (r ⬝ᵥ r)) (x : n → ℂ) :
    RCLike.re (star (P.map Complex.ofRealHom *ᵥ x) ⬝ᵥ (P.map Complex.ofRealHom *ᵥ x)) ≤
      c * RCLike.re (star x ⬝ᵥ x) := by
  have hx : RCLike.re (star x ⬝ᵥ x) = (fun j ↦ (x j).re) ⬝ᵥ (fun j ↦ (x j).re) +
      (fun j ↦ (x j).im) ⬝ᵥ (fun j ↦ (x j).im) := by
    rw [re_star_dotProduct_self]
    simp only [dotProduct, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply]
  rw [re_star_dotProduct_map_ofReal_mulVec_self, hx, mul_add]
  exact add_le_add (h _) (h _)

end Matrix

/-- info:
'Matrix.re_star_dotProduct_map_ofReal_mulVec_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_map_ofReal_mulVec_self

/-- info:
'Matrix.re_star_dotProduct_map_ofReal_mulVec_self_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_star_dotProduct_map_ofReal_mulVec_self_le
