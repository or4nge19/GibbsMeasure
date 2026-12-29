/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage

/-!
# Reweighting a weighted image along the support

If `A` is the `w`-weighted image of `A₁` along `π` and a function `c` takes the same value at the
two ends of every non-zero entry of `A`, then `A` is also the `c · w`-weighted image of `A₁`: on
the fibres of the support of `A` the factor `c` is a constant, which passes through `A`.

* `Matrix.IsWeightedImage.mul_weight`.
-/

@[expose] public section

open Finset

namespace Matrix.IsWeightedImage

variable {ι ι' R : Type*} [Fintype ι'] [DecidableEq ι] [CommRing R]
  {π : ι' → ι} {w : ι' → R} {A : Matrix ι' ι' R} {A₁ : Matrix ι ι R}

/-- **Reweighting along the support**: if `A` is the `w`-weighted image of `A₁` and `c t = c s`
whenever `A s t ≠ 0`, then `A` is the `c · w`-weighted image of `A₁`. -/
theorem mul_weight (h : IsWeightedImage π w A A₁) (c : ι' → R)
    (hc : ∀ s t, A s t ≠ 0 → c t = c s) : IsWeightedImage π (fun t ↦ c t * w t) A A₁ :=
  fun s j ↦ by
    have e : ∀ t, A s t * (c t * w t) = c s * (A s t * w t) := fun t ↦ by
      by_cases h0 : A s t = 0
      · simp only [h0, zero_mul, mul_zero]
      · rw [hc s t h0]
        ring
    calc ∑ t with π t = j, A s t * (c t * w t)
        = c s * ∑ t with π t = j, A s t * w t := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ e t
      _ = c s * w s * A₁ (π s) j := by rw [h s j, mul_assoc]

end Matrix.IsWeightedImage
