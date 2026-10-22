/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Tactic.Order

/-!
# Two open intervals neither of which contains an endpoint of the other

`disjoint_Ioo_or_eq`: they are disjoint or have the same endpoints.
-/

@[expose] public section

open Set

variable {α : Type*} [LinearOrder α]

/-- Two open intervals, neither containing an endpoint of the other, are disjoint or have the
same endpoints. -/
theorem disjoint_Ioo_or_eq {s₁ t₁ s₂ t₂ : α} (h₁ : s₁ ≠ t₁) (h₂ : s₂ ≠ t₂)
    (hs₂ : s₂ ∉ Ioo (min s₁ t₁) (max s₁ t₁)) (ht₂ : t₂ ∉ Ioo (min s₁ t₁) (max s₁ t₁))
    (hs₁ : s₁ ∉ Ioo (min s₂ t₂) (max s₂ t₂)) (ht₁ : t₁ ∉ Ioo (min s₂ t₂) (max s₂ t₂)) :
    Disjoint (Ioo (min s₁ t₁) (max s₁ t₁)) (Ioo (min s₂ t₂) (max s₂ t₂)) ∨
      (s₁ = s₂ ∧ t₁ = t₂) ∨ (s₁ = t₂ ∧ t₁ = s₂) := by
  by_cases hd : Disjoint (Ioo (min s₁ t₁) (max s₁ t₁)) (Ioo (min s₂ t₂) (max s₂ t₂))
  · exact .inl hd
  right
  obtain ⟨x, ⟨hx₁, hx₂⟩, hx₃, hx₄⟩ := Set.not_disjoint_iff.1 hd
  simp only [mem_Ioo, not_and_or, not_lt] at hs₂ ht₂ hs₁ ht₁
  rcases lt_or_gt_of_ne h₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne h₂ with h₂ | h₂
  · rw [min_eq_left h₁.le, max_eq_right h₁.le] at *
    rw [min_eq_left h₂.le, max_eq_right h₂.le] at *
    left; constructor
    · rcases hs₂ with h | h <;> rcases hs₁ with h' | h' <;> order
    · rcases ht₂ with h | h <;> rcases ht₁ with h' | h' <;> order
  · rw [min_eq_left h₁.le, max_eq_right h₁.le] at *
    rw [min_eq_right h₂.le, max_eq_left h₂.le] at *
    right; constructor
    · rcases ht₂ with h | h <;> rcases hs₁ with h' | h' <;> order
    · rcases hs₂ with h | h <;> rcases ht₁ with h' | h' <;> order
  · rw [min_eq_right h₁.le, max_eq_left h₁.le] at *
    rw [min_eq_left h₂.le, max_eq_right h₂.le] at *
    right; constructor
    · rcases ht₂ with h | h <;> rcases hs₁ with h' | h' <;> order
    · rcases hs₂ with h | h <;> rcases ht₁ with h' | h' <;> order
  · rw [min_eq_right h₁.le, max_eq_left h₁.le] at *
    rw [min_eq_right h₂.le, max_eq_left h₂.le] at *
    left; constructor
    · rcases hs₂ with h | h <;> rcases hs₁ with h' | h' <;> order
    · rcases ht₂ with h | h <;> rcases ht₁ with h' | h' <;> order
