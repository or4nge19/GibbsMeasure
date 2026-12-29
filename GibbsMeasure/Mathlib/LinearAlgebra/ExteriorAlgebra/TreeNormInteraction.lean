/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNormMap

/-!
# Rooted tree norms under a domination of the coefficients

The rooted tree norm `treeRootNorm b h W y` of `TreeNorm` takes, at each degree `p`, the supremum
over the roots `i` of the rooted sums `∑_{|s| = p, i ∈ s} ‖yₛ‖ W(s)`. If the coefficients of `y` on
the nonempty sets are dominated by those of `z₀` and of a finite family `z X`, the family enters
through its rooted sums, summed over the family inside the supremum.

* `treeRootNorm_le_add_of_norm_repr_le`: `treeRootNorm b h W y ≤ treeRootNorm b h W z₀ + ∑_p B p`
  whenever `h^p ∑_X ∑_{|s| = p, j ∈ s} ‖(z X)_s‖ W(s) ≤ B p` for every degree `p` and root `j`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {R N J : Type*} [SeminormedCommRing R] [AddCommGroup N] [Module R N] [Fintype J]
  [LinearOrder J]

/-- **The rooted tree norm under a domination of the coefficients.** The supremum over the roots
is taken separately at each degree, so a finite family stays inside it: if on every nonempty set
`‖y_s‖ ≤ ‖(z₀)_s‖ + ∑_{X ∈ 𝒳} ‖(z X)_s‖`, `W ≥ 0`, `h ≥ 0`, and for every degree `p` and root `j`
`h^p ∑_X ∑_{|s| = p, j ∈ s} ‖(z X)_s‖ W(s) ≤ B p` with `B ≥ 0`, then
`treeRootNorm b h W y ≤ treeRootNorm b h W z₀ + ∑_p B p`. -/
theorem treeRootNorm_le_add_of_norm_repr_le {P : Type*} (b' : Basis J R N) {h : ℝ} (hh : 0 ≤ h)
    {W : Finset J → ℝ} (hW : 0 ≤ W) (𝒳 : Finset P) (y z₀ : ExteriorAlgebra R N)
    (z : P → ExteriorAlgebra R N)
    (hyz : ∀ s : Finset J, s.Nonempty → ‖b'.ExteriorAlgebra.repr y s‖ ≤
      ‖b'.ExteriorAlgebra.repr z₀ s‖ + ∑ X ∈ 𝒳, ‖b'.ExteriorAlgebra.repr (z X) s‖)
    {B : ℕ → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (p : ℕ) (j : J), h ^ p * ∑ X ∈ 𝒳,
      ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
        ‖b'.ExteriorAlgebra.repr (z X) s‖ * W s ≤ B p) :
    treeRootNorm b' h W y ≤ treeRootNorm b' h W z₀ + ∑ p ∈ range (Fintype.card J + 1), B p := by
  rw [treeRootNorm, treeRootNorm, ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp only [Real.iSup_of_isEmpty, mul_zero, zero_add]
    exact hB0 p
  have hbdd : ∀ F : J → ℝ, BddAbove (Set.range F) := fun F ↦ (Set.finite_range F).bddAbove
  have hpj : ∀ j : J, h ^ p * ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
      ‖b'.ExteriorAlgebra.repr y s‖ * W s ≤
      h ^ p * (⨆ i : J, ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ i ∈ s),
        ‖b'.ExteriorAlgebra.repr z₀ s‖ * W s) + B p := by
    intro j
    have h1 : ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
        ‖b'.ExteriorAlgebra.repr y s‖ * W s ≤
        ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
          ‖b'.ExteriorAlgebra.repr z₀ s‖ * W s +
        ∑ X ∈ 𝒳, ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
          ‖b'.ExteriorAlgebra.repr (z X) s‖ * W s := by
      rw [sum_comm, ← sum_add_distrib]
      refine sum_le_sum fun s hs ↦ ?_
      rw [← sum_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hyz s ⟨j, (mem_filter.1 hs).2.2⟩) (hW s)
    have h2 := le_ciSup (hbdd fun i : J ↦
      ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ i ∈ s),
        ‖b'.ExteriorAlgebra.repr z₀ s‖ * W s) j
    calc h ^ p * ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
          ‖b'.ExteriorAlgebra.repr y s‖ * W s
        ≤ h ^ p * (∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
            ‖b'.ExteriorAlgebra.repr z₀ s‖ * W s +
          ∑ X ∈ 𝒳, ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
            ‖b'.ExteriorAlgebra.repr (z X) s‖ * W s) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hh p)
      _ = h ^ p * ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
            ‖b'.ExteriorAlgebra.repr z₀ s‖ * W s +
          h ^ p * ∑ X ∈ 𝒳, ∑ s ∈ univ.filter (fun s : Finset J ↦ s.card = p ∧ j ∈ s),
            ‖b'.ExteriorAlgebra.repr (z X) s‖ * W s := mul_add _ _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h2 (pow_nonneg hh p)) (hB p j)
  rw [Real.mul_iSup_of_nonneg (pow_nonneg hh p)]
  exact ciSup_le hpj

end ExteriorAlgebra
