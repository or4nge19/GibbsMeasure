/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.TreeNorm

/-!
# Subadditivity of the set-weighted coefficient norm and of the tree norms

For a weight `W ≥ 0` on the sets of generators, the set-weighted coefficient norm
`setWeightedCoeffNorm b W` is subadditive: the coefficients are additive and the norm of the
scalars is subadditive. Hence so is the tree sum norm `treeSumNorm b h W` for `h ≥ 0`; the tree
root norm `treeRootNorm b h W` is subadditive because its supremum over the roots is taken
separately at each degree.

* `ExteriorAlgebra.setWeightedCoeffNorm_add_le`, `ExteriorAlgebra.treeSumNorm_add_le`,
  `ExteriorAlgebra.treeRootNorm_add_le`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {R M I : Type*} [SeminormedCommRing R] [AddCommGroup M] [Module R M]
  [Fintype I] [LinearOrder I]

/-- **The set-weighted coefficient norm is subadditive** for a weight `W ≥ 0`. -/
theorem setWeightedCoeffNorm_add_le (b : Basis I R M) {W : Finset I → ℝ} (hW : 0 ≤ W)
    (x y : ExteriorAlgebra R M) :
    setWeightedCoeffNorm b W (x + y) ≤
      setWeightedCoeffNorm b W x + setWeightedCoeffNorm b W y := by
  rw [setWeightedCoeffNorm, setWeightedCoeffNorm, setWeightedCoeffNorm, ← sum_add_distrib]
  refine sum_le_sum fun s _ ↦ ?_
  rw [map_add, Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hW s)

/-- **The tree sum norm is subadditive** for `h ≥ 0` and a weight `W ≥ 0`. -/
theorem treeSumNorm_add_le (b : Basis I R M) {h : ℝ} (hh : 0 ≤ h) {W : Finset I → ℝ}
    (hW : 0 ≤ W) (x y : ExteriorAlgebra R M) :
    treeSumNorm b h W (x + y) ≤ treeSumNorm b h W x + treeSumNorm b h W y :=
  setWeightedCoeffNorm_add_le b
    (fun s ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh _)) (hW s)) x y

/-- **The tree root norm is subadditive** for `h ≥ 0` and a weight `W ≥ 0`: at each degree the
rooted sum of `x + y` at a root is at most the sum of those of `x` and `y`, each at most its
supremum over the roots. -/
theorem treeRootNorm_add_le (b : Basis I R M) {h : ℝ} (hh : 0 ≤ h) {W : Finset I → ℝ}
    (hW : 0 ≤ W) (x y : ExteriorAlgebra R M) :
    treeRootNorm b h W (x + y) ≤ treeRootNorm b h W x + treeRootNorm b h W y := by
  rw [treeRootNorm, treeRootNorm, treeRootNorm, ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh p)
  rcases isEmpty_or_nonempty I with hI | hI
  · simp only [Real.iSup_of_isEmpty, add_zero, le_refl]
  have hbdd : ∀ F : I → ℝ, BddAbove (Set.range F) := fun F ↦ (Set.finite_range F).bddAbove
  refine ciSup_le fun i ↦ ?_
  calc ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s),
        ‖b.ExteriorAlgebra.repr (x + y) s‖ * W s
      ≤ ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s),
          ‖b.ExteriorAlgebra.repr x s‖ * W s +
        ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s),
          ‖b.ExteriorAlgebra.repr y s‖ * W s := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun s _ ↦ ?_
        rw [map_add, Finsupp.add_apply, ← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hW s)
    _ ≤ _ := add_le_add
        (le_ciSup (hbdd fun i : I ↦ ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s),
          ‖b.ExteriorAlgebra.repr x s‖ * W s) i)
        (le_ciSup (hbdd fun i : I ↦ ∑ s ∈ univ.filter (fun s : Finset I ↦ s.card = p ∧ i ∈ s),
          ‖b.ExteriorAlgebra.repr y s‖ * W s) i)

end ExteriorAlgebra
