/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The components of a 2-cochain

A 2-cochain `u` of the cubical complex of `X` is its values on the plaquettes `(x; α β)`, `α < β`.
Extended to all pairs of directions by antisymmetry, these are its components `u_{αβ}(x)`
(`CubicalCochain.plaquetteComponent`). In degree two the coboundary is the cyclic sum of the
forward differences, `(du)(x; α β γ) = Δ_α u_{βγ} − Δ_β u_{αγ} + Δ_γ u_{αβ}` for `α < β < γ`
(`CubicalCochain.coboundary_two_apply`), so the components of a closed 2-cochain satisfy
`Δ_ρ u_{νλ} − Δ_ν u_{ρλ} + Δ_λ u_{ρν} = 0` for all directions
(`CubicalCochain.plaquetteComponent_cyclic`).
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

variable {X ι R : Type*} [LinearOrder ι] [CommRing R]

/-- **The components of a 2-cochain**, extended to all pairs of directions by antisymmetry:
`u_{αβ}(x) = u(x; α β)` for `α < β`, `u_{βα} = −u_{αβ}` and `u_{αα} = 0`. -/
def plaquetteComponent (u : CubicalCell X ι 2 → R) (x : X) (α β : ι) : R :=
  if h : α < β then u (plaquetteEquiv (x, ⟨(α, β), h⟩))
  else if h' : β < α then -u (plaquetteEquiv (x, ⟨(β, α), h'⟩)) else 0

variable {u : CubicalCell X ι 2 → R}

theorem plaquetteComponent_of_lt (x : X) {α β : ι} (h : α < β) :
    plaquetteComponent u x α β = u (plaquetteEquiv (x, ⟨(α, β), h⟩)) :=
  dite_eq_left h

theorem plaquetteComponent_swap (x : X) (α β : ι) :
    plaquetteComponent u x β α = -plaquetteComponent u x α β := by
  unfold plaquetteComponent
  rcases lt_trichotomy α β with h | rfl | h
  · rw [dite_eq_right (lt_asymm h), dite_eq_left h, dite_eq_left h]
  · simp
  · rw [dite_eq_left h, dite_eq_right (lt_asymm h), dite_eq_left h, neg_neg]

@[simp]
theorem plaquetteComponent_self (x : X) (α : ι) : plaquetteComponent u x α α = 0 := by
  simp [plaquetteComponent]

theorem extend_two_pair (x : X) {α β : ι} (h : α < β) :
    extend 2 u x {α, β} = plaquetteComponent u x α β := by
  rw [extend_apply_of_card_eq _ _ (card_pair h.ne), plaquetteComponent_of_lt x h]
  rfl

variable [AddCommGroup X] [Fintype ι]

/-- **The coboundary in degree two** is the cyclic sum of the forward differences of the
components: `(du)(x; α β γ) = Δ_α u_{βγ} − Δ_β u_{αγ} + Δ_γ u_{αβ}` for `α < β < γ`. -/
theorem coboundary_two_apply (e : ι → X) (u : CubicalCell X ι 2 → R) (x : X) {α β γ : ι}
    (h1 : α < β) (h2 : β < γ) :
    coboundary e 2 u ⟨x, Set.powersetCard.ofCard
      (card_eq_three.2 ⟨α, β, γ, h1.ne, (h1.trans h2).ne, h2.ne, rfl⟩)⟩ =
      (plaquetteComponent u (x + e α) β γ - plaquetteComponent u x β γ) -
        (plaquetteComponent u (x + e β) α γ - plaquetteComponent u x α γ) +
        (plaquetteComponent u (x + e γ) α β - plaquetteComponent u x α β) := by
  have h3 := h1.trans h2
  have eα : ({α, β, γ} : Finset ι).erase α = {β, γ} := by
    rw [erase_insert (by simp [h1.ne, h3.ne])]
  have eβ : ({α, β, γ} : Finset ι).erase β = {α, γ} := by
    ext i; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have eγ : ({α, β, γ} : Finset ι).erase γ = {α, β} := by
    ext i; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have cα : #{i ∈ ({α, β, γ} : Finset ι) | i < α} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨lt_irrefl α, lt_asymm h1, lt_asymm h3⟩
  have cβ : #{i ∈ ({α, β, γ} : Finset ι) | i < β} = 1 := by
    rw [card_eq_one]
    exact ⟨α, by ext i; simp only [mem_filter, mem_insert, mem_singleton]; grind⟩
  have cγ : #{i ∈ ({α, β, γ} : Finset ι) | i < γ} = 2 := by
    rw [card_eq_two]
    exact ⟨α, β, h1.ne, by ext i; simp only [mem_filter, mem_insert, mem_singleton]; grind⟩
  rw [coboundary_apply]
  simp only [Set.powersetCard.val_ofCard]
  rw [sum_insert (by simp [h1.ne, h3.ne]), sum_insert (by simp [h2.ne]), sum_singleton, eα, eβ,
    eγ, cα, cβ, cγ, extend_two_pair _ h2, extend_two_pair _ h2, extend_two_pair _ h3,
    extend_two_pair _ h3, extend_two_pair _ h1, extend_two_pair _ h1]
  ring

/-- **The components of a closed 2-cochain satisfy the cyclic identity**
`Δ_ρ u_{νλ} − Δ_ν u_{ρλ} + Δ_λ u_{ρν} = 0` for all directions `ρ, ν, λ`. -/
theorem plaquetteComponent_cyclic {e : ι → X} (hu : coboundary e 2 u = 0) (x : X)
    (ρ ν l : ι) :
    (plaquetteComponent u (x + e ρ) ν l - plaquetteComponent u x ν l) -
        (plaquetteComponent u (x + e ν) ρ l - plaquetteComponent u x ρ l) +
        (plaquetteComponent u (x + e l) ρ ν - plaquetteComponent u x ρ ν) = 0 := by
  set C : ι → ι → ι → R := fun ρ ν l ↦
    (plaquetteComponent u (x + e ρ) ν l - plaquetteComponent u x ν l) -
      (plaquetteComponent u (x + e ν) ρ l - plaquetteComponent u x ρ l) +
      (plaquetteComponent u (x + e l) ρ ν - plaquetteComponent u x ρ ν) with hC
  change C ρ ν l = 0
  have s1 : ∀ a b c, C a b c = -C b a c := fun a b c ↦ by
    simp only [hC, plaquetteComponent_swap (u := u) _ a b]; ring
  have s2 : ∀ a b c, C a b c = -C a c b := fun a b c ↦ by
    simp only [hC, plaquetteComponent_swap (u := u) _ b c]; ring
  have key : ∀ a b c, a < b → b < c → C a b c = 0 := fun a b c h1 h2 ↦ by
    simp only [hC]
    rw [← coboundary_two_apply e u x h1 h2, hu, Pi.zero_apply]
  have d1 : ∀ a c, C a a c = 0 := fun a c ↦ by simp [hC]
  have d2 : ∀ a b, C a b b = 0 := fun a b ↦ by simp [hC]
  rcases eq_or_ne ρ ν with h | hρν
  · rw [h]; exact d1 _ _
  rcases eq_or_ne ν l with h | hνl
  · rw [h]; exact d2 _ _
  rcases eq_or_ne ρ l with h | hρl
  · rw [h, s2, d1, neg_zero]
  rcases hρν.lt_or_gt with h1 | h1 <;> rcases hνl.lt_or_gt with h2 | h2 <;>
    rcases hρl.lt_or_gt with h3 | h3
  · exact key ρ ν l h1 h2
  · exact key ρ ν l h1 h2
  · linear_combination s2 ρ ν l - key ρ l ν h3 h2
  · linear_combination s2 ρ ν l - s1 ρ l ν + key l ρ ν h3 h1
  · linear_combination s1 ρ ν l - key ν ρ l h1 h3
  · linear_combination s1 ρ ν l - s2 ν ρ l + key ν l ρ h2 h3
  · linear_combination s1 ρ ν l - s2 ν ρ l + s1 ν l ρ - key l ν ρ h2 h1
  · linear_combination s1 ρ ν l - s2 ν ρ l + s1 ν l ρ - key l ν ρ h2 h1

end CubicalCochain
