/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Inner product identities for module-valued cubical cochains

The bilinear summation-by-parts identity specializes to any real inner product space.
The Hodge Laplacian is symmetric and nonnegative for the sum of the cell inner products.
No finite-dimensionality assumption on the coefficient space is needed.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace CubicalCochain

variable {X ι M : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [Fintype X]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] {e : ι → X} {k : ℕ}

/-- The cubical codifferential is the adjoint for the sum of cell inner products. -/
theorem sum_coboundary_inner (u : CubicalCell X ι k → M)
    (v : CubicalCell X ι (k + 1) → M) :
    ∑ c, ⟪coboundary (R := M) e k u c, v c⟫ =
      ∑ c, ⟪u c, codiff (R := M) e k v c⟫ :=
  sum_coboundary_bilinear (innerₗ M) u v

/-- Summation by parts with the codifferential on the left. -/
theorem sum_codiff_inner (u : CubicalCell X ι (k + 1) → M)
    (v : CubicalCell X ι k → M) :
    ∑ c, ⟪codiff (R := M) e k u c, v c⟫ =
      ∑ c, ⟪u c, coboundary (R := M) e k v c⟫ := by
  calc
    _ = ∑ c, ⟪v c, codiff (R := M) e k u c⟫ :=
      sum_congr rfl fun _ _ ↦ real_inner_comm _ _
    _ = ∑ c, ⟪coboundary (R := M) e k v c, u c⟫ := (sum_coboundary_inner v u).symm
    _ = _ := sum_congr rfl fun _ _ ↦ real_inner_comm _ _

/-- In positive degree the Hodge energy is the sum of the two differential energies. -/
theorem sum_hodgeLaplacian_inner_succ (u v : CubicalCell X ι (k + 1) → M) :
    ∑ c, ⟪hodgeLaplacian (R := M) e (k + 1) u c, v c⟫ =
      ∑ c, ⟪coboundary (R := M) e (k + 1) u c,
        coboundary (R := M) e (k + 1) v c⟫ +
      ∑ c, ⟪codiff (R := M) e k u c, codiff (R := M) e k v c⟫ := by
  rw [hodgeLaplacian_succ]
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Pi.add_apply, inner_add_left,
    sum_add_distrib]
  rw [sum_codiff_inner, sum_coboundary_inner (u := codiff (R := M) e k u)]

/-- In degree zero the Hodge energy is the gradient energy. -/
theorem sum_hodgeLaplacian_inner_zero (u v : CubicalCell X ι 0 → M) :
    ∑ c, ⟪hodgeLaplacian (R := M) e 0 u c, v c⟫ =
      ∑ c, ⟪coboundary (R := M) e 0 u c, coboundary (R := M) e 0 v c⟫ := by
  rw [hodgeLaplacian_zero, AddMonoidHom.comp_apply, sum_codiff_inner]

/-- The Hodge Laplacian is symmetric for arbitrary real inner product coefficients. -/
theorem sum_hodgeLaplacian_inner_comm (u v : CubicalCell X ι k → M) :
    ∑ c, ⟪hodgeLaplacian (R := M) e k u c, v c⟫ =
      ∑ c, ⟪u c, hodgeLaplacian (R := M) e k v c⟫ := by
  have h : ∑ c, ⟪hodgeLaplacian (R := M) e k u c, v c⟫ =
      ∑ c, ⟪hodgeLaplacian (R := M) e k v c, u c⟫ := by
    cases k with
    | zero =>
      rw [sum_hodgeLaplacian_inner_zero, sum_hodgeLaplacian_inner_zero]
      exact sum_congr rfl fun _ _ ↦ real_inner_comm _ _
    | succ k =>
      rw [sum_hodgeLaplacian_inner_succ, sum_hodgeLaplacian_inner_succ]
      congr 1 <;> exact sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  rw [h]
  exact sum_congr rfl fun _ _ ↦ real_inner_comm _ _

/-- The Hodge Laplacian is nonnegative for arbitrary real inner product coefficients. -/
theorem sum_hodgeLaplacian_inner_self_nonneg (u : CubicalCell X ι k → M) :
    0 ≤ ∑ c, ⟪hodgeLaplacian (R := M) e k u c, u c⟫ := by
  cases k with
  | zero =>
    rw [sum_hodgeLaplacian_inner_zero]
    exact sum_nonneg fun _ _ ↦ real_inner_self_nonneg
  | succ k =>
    rw [sum_hodgeLaplacian_inner_succ]
    exact add_nonneg (sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
      (sum_nonneg fun _ _ ↦ real_inner_self_nonneg)

end CubicalCochain
