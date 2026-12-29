/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Logic.Function.DependsOn

/-!
# Precomposition of `DependsOn`

A composite `f ∘ φ` depends only on the coordinates on which the coordinates of `φ` read by `f`
depend: if `f` depends on `s` and, for `i ∈ s`, the coordinate `i` of `φ` depends on `T i`, then
`f ∘ φ` depends on `⋃ i ∈ s, T i`.

* `DependsOn.precomp`: the statement above.
* `dependsOn_add_sum_mul`: `u ↦ a + ∑ c ∈ t, u c * e c` depends only on the `c ∈ t` with
  `e c ≠ 0`.
* `DependsOn.comp_add_sum_mul`: a function of the affine family
  `i ↦ a i + ∑ c ∈ t, u c * e c i` of the parameters `u` depends only on the parameters `c ∈ t`
  whose direction `e c` does not vanish at some coordinate read by the function.

## Searches

Mathlib `d13f23b7` has `DependsOn.mono` and the dependence of restrictions
(`Mathlib/Logic/Function/DependsOn.lean`); this library has the composition on the left and the
pointwise algebra (`DependsOn.comp`, `DependsOn.comp₂`, `DependsOn.sum`). Neither has the
composition on the right.
-/

@[expose] public section

variable {ι κ : Type*} {α : ι → Type*} {γ : κ → Type*} {β : Type*}

/-- **Precomposition**: if `f` depends only on the coordinates in `s`, and for `i ∈ s` the
coordinate `i` of `φ` depends only on the coordinates in `T i`, then `f ∘ φ` depends only on
the coordinates in `⋃ i ∈ s, T i`. -/
theorem DependsOn.precomp {f : (Π i, α i) → β} {s : Set ι} {φ : (Π j, γ j) → Π i, α i}
    {T : ι → Set κ} (hf : DependsOn f s) (hφ : ∀ i ∈ s, DependsOn (fun y ↦ φ y i) (T i)) :
    DependsOn (fun y ↦ f (φ y)) (⋃ i ∈ s, T i) :=
  fun _ _ h ↦ hf fun i hi ↦ hφ i hi fun j hj ↦ h j (Set.mem_biUnion hi hj)

/-- **An affine function of parameters depends only on its nonzero directions**: the function
`u ↦ a + ∑ c ∈ t, u c * e c` depends only on the parameters `c ∈ t` with `e c ≠ 0`. -/
theorem dependsOn_add_sum_mul {R : Type*} [NonUnitalNonAssocSemiring R] (a : R) (t : Finset κ)
    (e : κ → R) :
    DependsOn (fun u : κ → R ↦ a + ∑ c ∈ t, u c * e c) {c | c ∈ t ∧ e c ≠ 0} := by
  intro u u' h
  change a + ∑ c ∈ t, u c * e c = a + ∑ c ∈ t, u' c * e c
  congr 1
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  by_cases h0 : e c = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h c ⟨hc, h0⟩]

/-- **A function of an affine family of parameters**: if `f` depends only on the coordinates in
`s`, then `u ↦ f (i ↦ a i + ∑ c ∈ t, u c * e c i)` depends only on the parameters `c ∈ t` whose
direction `e c` does not vanish at some coordinate of `s`. -/
theorem DependsOn.comp_add_sum_mul {R : Type*} [NonUnitalNonAssocSemiring R] {f : (ι → R) → β}
    {s : Set ι} (hf : DependsOn f s) (a : ι → R) (t : Finset κ) (e : κ → ι → R) :
    DependsOn (fun u : κ → R ↦ f fun i ↦ a i + ∑ c ∈ t, u c * e c i)
      (⋃ i ∈ s, {c | c ∈ t ∧ e c i ≠ 0}) :=
  hf.precomp (φ := fun (u : κ → R) i ↦ a i + ∑ c ∈ t, u c * e c i)
    (T := fun i ↦ {c | c ∈ t ∧ e c i ≠ 0}) fun i _ ↦
      dependsOn_add_sum_mul (a i) t fun c ↦ e c i
