/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Periodisation over a lattice of translations

`periodise P F x = ∑' n : ι → ℤ, F (x + P n)` is invariant under the translations by `Pℤ^ι`
(`periodise_add`), commutes with translations (`periodise_comp_add`), and agrees on the closed box
`[0, P]^ι` with a function vanishing off the open box (`periodise_eq_of_mem`).
-/

@[expose] public section

noncomputable section

variable {ι : Type*}

/-- **The periodisation** `∑_{n ∈ ℤ^ι} F(x + P n)` of a function on `ℝ^ι`, of period `P` in
every coordinate. -/
def periodise (P : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑' n : ι → ℤ, F fun μ ↦ x μ + P * n μ

theorem periodise_add (P : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ)
    (m : ι → ℤ) : periodise P F (fun μ ↦ x μ + P * m μ) = periodise P F x := by
  unfold periodise
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  congr 1
  funext n
  congr 1
  funext μ
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

/-- On the closed fundamental domain the periodisation of a source of the open box is the
source. -/
theorem periodise_eq_of_mem (P : ℝ) {F : (ι → ℝ) → ℝ}
    (hF : ∀ y, F y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < P) {x : ι → ℝ}
    (hx : ∀ μ, 0 ≤ x μ ∧ x μ ≤ P) : periodise P F x = F x := by
  unfold periodise
  rw [tsum_eq_single 0 fun n hn ↦ ?_]
  · simp
  · by_contra h
    obtain ⟨μ, hμ⟩ : ∃ μ, n μ ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hn (funext h')
    have hFy := hF _ h μ
    rcases lt_or_gt_of_ne hμ with h₁ | h₁
    · have hn₁ : (n μ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h₁
      have hP : 0 < P := by linarith [hFy.1, hFy.2]
      nlinarith [(hx μ).2, hFy.1]
    · have hn₁ : (1 : ℝ) ≤ n μ := by exact_mod_cast h₁
      have hP : 0 < P := by linarith [hFy.1, hFy.2]
      nlinarith [(hx μ).1, hFy.2]

theorem periodise_comp_add (P : ℝ) (F : (ι → ℝ) → ℝ) (c : ι → ℝ)
    (x : ι → ℝ) :
    periodise P (fun y ↦ F fun μ ↦ y μ + c μ) x = periodise P F (fun μ ↦ x μ + c μ) := by
  unfold periodise
  congr 1
  funext n
  dsimp only
  congr 1
  funext μ
  ring
