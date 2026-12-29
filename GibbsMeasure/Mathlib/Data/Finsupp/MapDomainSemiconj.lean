/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# The pushforward of a twisted pullback along a semiconjugate bijection

For `π : X → Y` and bijections `φ` of `X`, `φ'` of `Y` with `π ∘ φ = φ' ∘ π`, the pushforward
`Finsupp.mapDomain π` carries the twisted pullback `x ↦ s (π x) * f (φ x)` (a coefficient `s`
constant on the fibres of `π`) to the twisted pullback `y ↦ s y * (π_* f) (φ' y)`. The
periodization of a lattice cochain on a torus (`π` the quotient map, `φ` a lattice symmetry and
`s` an orientation sign) is the case in view.

* `Finsupp.mapDomain_apply_eq_mul_of_semiconj`.
-/

@[expose] public section

namespace Finsupp

variable {X Y R : Type*} [Semiring R]

/-- **The pushforward along `π` of a twisted pullback along a semiconjugate bijection**: for
`π (φ x) = φ' (π x)` and `f' x = s (π x) * f (φ x)` for every `x`,
`(π_* f') y = s y * (π_* f) (φ' y)` for every `y`. -/
theorem mapDomain_apply_eq_mul_of_semiconj {π : X → Y} (φ : X ≃ X) (φ' : Y ≃ Y)
    (hπ : ∀ x, π (φ x) = φ' (π x)) (s : Y → R) {f f' : X →₀ R}
    (hf : ∀ x, f' x = s (π x) * f (φ x)) (y : Y) :
    f'.mapDomain π y = s y * f.mapDomain π (φ' y) := by
  classical
  have hg : ∀ x, f.mapDomain φ.symm x = f (φ x) := fun x ↦ by
    rw [mapDomain_equiv_apply, Equiv.symm_symm]
  have hsupp : f'.support ⊆ (f.mapDomain φ.symm).support := fun x hx ↦ by
    rw [mem_support_iff] at hx ⊢
    rw [hg]
    intro h0
    exact hx (by rw [hf, h0, mul_zero])
  have h1 : f'.mapDomain π y = s y * (f.mapDomain φ.symm).mapDomain π y := by
    rw [mapDomain_apply, mapDomain_apply, sum_of_support_subset f' hsupp, sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hf, hg]
      simp only [single_apply]
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
    · intro x _
      simp
  have hπ' : ∀ x, π (φ.symm x) = φ'.symm (π x) := fun x ↦ by
    rw [Equiv.eq_symm_apply, ← hπ, Equiv.apply_symm_apply]
  have h2 : (f.mapDomain φ.symm).mapDomain π = (f.mapDomain π).mapDomain φ'.symm := by
    rw [← mapDomain_comp, ← mapDomain_comp]
    congr 1
    funext x
    exact hπ' x
  rw [h1, h2, mapDomain_equiv_apply, Equiv.symm_symm]

end Finsupp
