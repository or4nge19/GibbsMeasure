/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Row sums of matrix products

A uniform bound for the rows of the right factor controls each row of the product by the
corresponding row of the left factor. No maximum over the left index type is needed.
-/

@[expose] public section

open Finset

namespace Matrix

/-- Right multiplication by a matrix with row sums at most `C` multiplies every row sum by
at most `C`. The left index type need not be finite. -/
theorem sum_norm_mul_apply_le_of_row_sum_le {R l m n : Type*} [NonUnitalSeminormedRing R]
    [Fintype m] [Fintype n] (A : Matrix l m R) (B : Matrix m n R) {C : ℝ}
    (hB : ∀ i, ∑ j, ‖B i j‖ ≤ C) (a : l) :
    ∑ j, ‖(A * B) a j‖ ≤ (∑ i, ‖A a i‖) * C := by
  calc
    _ ≤ ∑ j, ∑ i, ‖A a i‖ * ‖B i j‖ := sum_le_sum fun j _ ↦
      (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ norm_mul_le _ _)
    _ = ∑ i, ‖A a i‖ * ∑ j, ‖B i j‖ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i, ‖A a i‖ * C := sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)
    _ = _ := (sum_mul _ _ _).symm

end Matrix
