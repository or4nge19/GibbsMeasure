/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Set

/-!
# The discrete intermediate value theorem for integer sequences with unit up-steps

An integer sequence `n : ℕ → ℤ` that increases by at most one at each step takes every value
between two of its values (`Int.exists_eq_of_map_succ_le_add_one`). If it is moreover monotone,
starts at or below `c` and exceeds `c` somewhere, the set of indices where it equals `c` has a
greatest element `s₀`; the sequence is `≤ c` up to `s₀` and `≥ c + 1` after
(`Monotone.exists_isGreatest_eq_of_map_succ_le_add_one`). This is the arithmetic of a stopping
level: the first scale at which an integer-valued size condition is met.
-/

@[expose] public section

namespace Int

/-- **Discrete intermediate value theorem**: a sequence with up-steps at most one takes every
value between `n a` and `n b`, `a ≤ b`, at some index in `[a, b]`. -/
theorem exists_eq_of_map_succ_le_add_one {n : ℕ → ℤ} (h : ∀ s, n (s + 1) ≤ n s + 1) {a b : ℕ}
    (hab : a ≤ b) {c : ℤ} (ha : n a ≤ c) (hb : c ≤ n b) : ∃ s, a ≤ s ∧ s ≤ b ∧ n s = c := by
  classical
  have hex : ∃ s, a ≤ s ∧ c ≤ n s := ⟨b, hab, hb⟩
  obtain ⟨s, ⟨has, hcs⟩, hmin⟩ : ∃ s, (a ≤ s ∧ c ≤ n s) ∧ ∀ t < s, ¬(a ≤ t ∧ c ≤ n t) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht ↦ Nat.find_min hex ht⟩
  have hsb : s ≤ b := not_lt.1 fun hbs ↦ hmin b hbs ⟨hab, hb⟩
  refine ⟨s, has, hsb, le_antisymm ?_ hcs⟩
  rcases eq_or_lt_of_le has with h' | h'
  · rw [← h']; exact ha
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have : n t < c := by
      by_contra hct
      exact hmin t (by omega) ⟨by omega, not_lt.1 hct⟩
    linarith [h t]

end Int

/-- **The stopping level**: if `n : ℕ → ℤ` is monotone with up-steps at most one,
`n 0 ≤ c` and `c < n S` for some `S`, then `{s | n s = c}` has a greatest element `s₀`, with
`n s ≤ c` for `s ≤ s₀` and `c + 1 ≤ n s` for `s > s₀`. -/
theorem Monotone.exists_isGreatest_eq_of_map_succ_le_add_one {n : ℕ → ℤ} (hn : Monotone n)
    (h : ∀ s, n (s + 1) ≤ n s + 1) {c : ℤ} (h0 : n 0 ≤ c) (htop : ∃ S, c < n S) :
    ∃ s₀, IsGreatest {s | n s = c} s₀ ∧ (∀ s ≤ s₀, n s ≤ c) ∧ ∀ s, s₀ < s → c + 1 ≤ n s := by
  classical
  set S := Nat.find htop
  have hS : c < n S := Nat.find_spec htop
  have hS0 : S ≠ 0 := fun h' ↦ by rw [h'] at hS; omega
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, S = s₀ + 1 := ⟨S - 1, by omega⟩
  have hle : n s₀ ≤ c := not_lt.1 (Nat.find_min htop (by omega))
  have heq : n s₀ = c := le_antisymm hle (by have := h s₀; rw [← hs₀] at this; omega)
  refine ⟨s₀, ⟨heq, fun s hs ↦ ?_⟩, fun s hs ↦ (hn hs).trans hle, fun s hs ↦ ?_⟩
  · by_contra hlt
    have := hn (show S ≤ s by omega)
    simp only [Set.mem_ofPred_eq] at hs
    omega
  · have := hn (show S ≤ s by omega)
    omega
