/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincareOneForm
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Box gradients and curls are restricted cubical coboundaries

A box is the product of the finite coordinate intervals. On its interior links and
plaquettes, the coordinate operators agree with the coboundary of the ambient periodic
lattice. The boundary guards in these formulas retain the box operators' zero values.
-/

@[expose] public section

open CubicalCell CubicalCochain Function

variable {ι E : Type*} [LinearOrder ι] [Fintype ι] [AddCommGroup E] {n : ℕ} [NeZero n]

omit [Fintype ι] in
/-- Away from the seam, addition of a unit vector increments the selected box coordinate. -/
theorem add_single_one_eq_update_fin (x : ι → Fin n) (j : ι) (h : (x j : ℕ) + 1 < n) :
    x + Pi.single j 1 = update x j ⟨(x j : ℕ) + 1, h⟩ := by
  funext i
  by_cases hi : i = j
  · subst i
    apply Fin.ext
    have hn : 1 < n := by omega
    simp [Fin.val_add, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hn]
  · simp [hi]

/-- The guarded box gradient is the restriction of the cubical gradient. -/
theorem boxGradient_eq_coboundary (f : (ι → Fin n) → E) (j : ι) (x : ι → Fin n) :
    boxGradient f j x = if (x j : ℕ) + 1 < n then
      coboundary (Pi.single · 1) 0 (fun c ↦ f c.site) (linkEquiv (x, j)) else 0 := by
  by_cases h : (x j : ℕ) + 1 < n
  · rw [ite_eq_left h, coboundary_zero_apply]
    simp [boxGradient, h, add_single_one_eq_update_fin x j h]
  · simp [boxGradient, h]

/-- The guarded box curl is the restriction of the cubical differential on one-cochains. -/
theorem boxCurl_eq_coboundary (A : ι → (ι → Fin n) → E) (x : ι → Fin n)
    {i j : ι} (hij : i < j) :
    boxCurl A i j x = if (x i : ℕ) + 1 < n ∧ (x j : ℕ) + 1 < n then
      coboundary (Pi.single · 1) 1
        (fun c ↦ A (linkEquiv.symm c).2 (linkEquiv.symm c).1)
        (plaquetteEquiv (x, ⟨(i, j), hij⟩)) else 0 := by
  by_cases h : (x i : ℕ) + 1 < n ∧ (x j : ℕ) + 1 < n
  · rw [ite_eq_left h, coboundary_one_apply]
    simp only [Equiv.symm_apply_apply, add_single_one_eq_update_fin x i h.1,
      add_single_one_eq_update_fin x j h.2, boxCurl, dite_eq_left h]
    abel
  · simp [boxCurl, h]
