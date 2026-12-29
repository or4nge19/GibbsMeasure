/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Entrywise bounds for determinants

The finite Leibniz expansion bounds a determinant by the factorial of the dimension times
an entry bound to that dimension. No operator norm or inner product is needed.
-/

@[expose] public section

open Finset

namespace Matrix

/-- **The determinant is bounded by its entries**: `‖det A‖ ≤ (#n)! Cᴺ`. -/
theorem norm_det_le_of_norm_apply_le {R m : Type*} [NormedCommRing R] [NormOneClass R]
    [Fintype m] [DecidableEq m]
    {A : Matrix m m R} {C : ℝ} (hC : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A.det‖ ≤ (Fintype.card m).factorial * C ^ Fintype.card m := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm m, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖
      ≤ ∑ _σ : Equiv.Perm m, C ^ Fintype.card m := sum_le_sum fun σ _ ↦ by
        rw [Units.smul_def, zsmul_eq_mul]
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : R)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc
          _ ≤ ‖((Equiv.Perm.sign σ : ℤ) : R)‖ * ‖∏ i, A (σ i) i‖ := norm_mul_le _ _
          _ = ‖∏ i, A (σ i) i‖ := by rw [hs, one_mul]
          _ ≤ ∏ i, ‖A (σ i) i‖ := norm_prod_le _ _
          _ ≤ C ^ Fintype.card m := (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hC _ _).trans
              (by rw [prod_const, card_univ])
    _ = (Fintype.card m).factorial * C ^ Fintype.card m := by
        rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

end Matrix
