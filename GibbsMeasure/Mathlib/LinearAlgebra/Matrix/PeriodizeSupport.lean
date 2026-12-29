/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Periodize
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MulVecFiber

/-!
# Periodic images from the action on pullbacks and from supported rows

For a matrix `A` on a cover with column projection `πc` and a section `σ` of the row projection
`πr`, the periodic image `periodize σ πc w A` (`Matrix.periodize`) is the kernel on the smaller
index sets.

* `Matrix.periodize_eq_of_mulVec_comp`: if `A` acts on pullbacks through `A₁`,
  `A (v ∘ πc) = (A₁ v) ∘ πr` for every `v`, its periodic image with weight one is `A₁`, at every
  section.
* `Matrix.periodize_apply_eq_of_injOn`: if the row of `A` at the lift `σ i` agrees with the row of
  a second matrix `A'`, whose nonzero columns lie in a set `S` on which `πc` is injective, the
  entry of the periodic image at a column `πc t`, `t ∈ S`, is `w t A'(σ i, t)`: the column sum has
  the single surviving term `t` (compare `Matrix.periodize_eq_single_of_support`).
-/

@[expose] public section

open Finset

namespace Matrix

variable {R ι ι' κ κ' : Type*}

/-- **The periodic image of a matrix that acts on pullbacks through `A₁` is `A₁`**: if
`A (v ∘ πc) = (A₁ v) ∘ πr` for every `v` and `σ` is a section of `πr`, then
`periodize σ πc 1 A = A₁`. -/
theorem periodize_eq_of_mulVec_comp [Fintype κ] [Fintype κ'] [DecidableEq κ] [CommSemiring R]
    (σ : ι → ι') (πr : ι' → ι) (hσ : ∀ i, πr (σ i) = i) (πc : κ' → κ) {A : Matrix ι' κ' R}
    {A₁ : Matrix ι κ R}
    (hA : ∀ v : κ → R, A *ᵥ (fun t ↦ v (πc t)) = fun i' ↦ (A₁ *ᵥ v) (πr i')) :
    periodize σ πc 1 A = A₁ := by
  ext i j
  rw [periodize_apply]
  simp only [Pi.one_apply, one_mul]
  rw [sum_filter_eq_of_mulVec_comp πr πc hA (σ i) j, hσ i]

/-- **A supported row of the periodic image is the lifted row**: if the row of `A` at `σ i`
agrees with the row of `A'` there, the nonzero columns of that row of `A'` lie in `S`, and `πc` is
injective on `S`, then for `t ∈ S` the entry of `periodize σ πc w A` at `(i, πc t)` is
`w t A'(σ i, t)`. -/
theorem periodize_apply_eq_of_injOn [Fintype κ'] [DecidableEq κ] [Semiring R] (σ : ι → ι')
    (πc : κ' → κ) (w : κ' → R) {A A' : Matrix ι' κ' R} {i : ι}
    (hrow : ∀ t, A (σ i) t = A' (σ i) t) {S : Set κ'} (hS : ∀ t, A' (σ i) t ≠ 0 → t ∈ S)
    (hinj : Set.InjOn πc S) {t : κ'} (ht : t ∈ S) :
    periodize σ πc w A i (πc t) = w t * A' (σ i) t := by
  have hsupp : ∀ u, πc u = πc t → u ≠ t → A (σ i) u = 0 := fun u hu hut ↦ by
    rw [hrow]
    by_contra h
    exact hut (hinj (hS u h) ht hu)
  rw [periodize_eq_single_of_support σ πc w A i (πc t) t rfl hsupp, hrow]

end Matrix
