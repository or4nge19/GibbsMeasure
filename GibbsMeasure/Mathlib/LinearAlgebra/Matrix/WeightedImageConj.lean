/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage

/-!
# Weighted images: a diagonal conjugation changes the weight

If `A` is the `w`-weighted image of `A₁` along `π` (`Matrix.IsWeightedImage`), a conjugation
`diag(a) A diag(b)` by diagonal matrices on the larger index set is again an image of `A₁`, with
the weight `w'` that satisfies `b w' = w` and `a w = w'` pointwise. The typical case is a sign
gauge: `w = 1`, `a = b = w' = σ` with `σ² = 1`, which turns a weight-one image into a
`σ`-weighted one. Compare `Matrix.IsWeightedImage.diagonal_mul_mul_diagonal`
(`Mathlib/Analysis/Matrix/WeightedImageNorm`), where the conjugation is pulled back from the
smaller index set and the weight is kept.

* `Matrix.IsWeightedImage.diagonal_mul_mul_diagonal_of_mul_eq`: the weight change.
-/

@[expose] public section

open Finset

namespace Matrix.IsWeightedImage

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [CommRing R]
  {π : ι' → ι} {w w' : ι' → R} {A : Matrix ι' ι' R} {A₁ : Matrix ι ι R}

omit [Fintype ι] in
/-- **A diagonal conjugation changes the weight**: if `A` is the `w`-weighted image of `A₁` along
`π`, and `b t w'(t) = w(t)`, `a t w(t) = w'(t)` for every `t`, then `diag(a) A diag(b)` is the
`w'`-weighted image of `A₁`. -/
theorem diagonal_mul_mul_diagonal_of_mul_eq (h : IsWeightedImage π w A A₁) {a b : ι' → R}
    (hb : ∀ t, b t * w' t = w t) (ha : ∀ t, a t * w t = w' t) :
    IsWeightedImage π w' (diagonal a * A * diagonal b) A₁ := by
  intro s j
  have hs : ∀ t ∈ (univ.filter fun t ↦ π t = j),
      (diagonal a * A * diagonal b) s t * w' t = a s * (A s t * w t) := by
    intro t _
    rw [mul_diagonal, diagonal_mul, ← hb t]
    ring
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum, h s j, ← ha s]
  ring

end Matrix.IsWeightedImage
