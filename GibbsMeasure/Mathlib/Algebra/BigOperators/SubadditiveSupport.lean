/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

/-!
# Convolutions against an even subadditive weight select a band of modes

Let `s : G → ℝ` be an even subadditive weight on an additive group (`s (x + y) ≤ s x + s y`,
`s (-x) = s x`), for instance the lattice symbol `s(p) = (∑ᵢ 4 sin² (pᵢ / 2))^{1/2}` on the
frequencies of a discrete torus. The mode of a multiplier `u` that carries a frequency `p` to a
frequency `P` is `P - p`, and `|s p - s P| ≤ s (P - p) ≤ s p + s P`
(`abs_sub_le_and_le_add_of_subadditive`). Consequently, in the convolution
`∑ p, u (P - p) * g p`:

* if `g` is carried by `s ≤ a` and `b₁ < s P ≤ b₂`, only the modes of `u` with
  `b₁ - a < s ≤ b₂ + a` contribute (`Finset.sum_mul_eq_sum_ite_mul_of_subadditive`);
* if `g` is carried by `a₁ ≤ s ≤ a₂` and `s P ≤ b`, only the modes with `a₁ - b ≤ s ≤ a₂ + b`
  contribute (`Finset.sum_mul_eq_sum_ite_mul_of_subadditive'`).

These are the two assertions of the QED3 supplement, Theorem 5.14 Step 6 ("frequencies add",
`QED3/QED3_supplement.tex` L3902–3913), for an arbitrary even subadditive weight; the identities
are exact (no aliasing).
-/

@[expose] public section

variable {G : Type*} [AddCommGroup G]

/-- **The mode between two frequencies** (QED3 supplement, Theorem 5.14 Step 6, L3906–3909): for an
even subadditive weight, `|s p - s P| ≤ s (P - p) ≤ s p + s P`. -/
theorem abs_sub_le_and_le_add_of_subadditive {s : G → ℝ} (hs : ∀ x y, s (x + y) ≤ s x + s y)
    (hneg : ∀ x, s (-x) = s x) (p P : G) :
    |s p - s P| ≤ s (P - p) ∧ s (P - p) ≤ s p + s P := by
  have h1 : s P ≤ s (P - p) + s p := by
    have h := hs (P - p) p
    rwa [sub_add_cancel] at h
  have h2 : s p ≤ s P + s (P - p) := by
    have h := hs P (p - P)
    have e1 : P + (p - P) = p := by abel
    have e2 : p - P = -(P - p) := by abel
    rwa [e1, e2, hneg] at h
  have h3 : s (P - p) ≤ s P + s p := by
    have h := hs P (-p)
    rwa [← sub_eq_add_neg, hneg] at h
  exact ⟨abs_sub_le_iff.2 ⟨by linarith, by linarith⟩, by linarith⟩

namespace Finset

variable [Fintype G] {R : Type*} [NonUnitalNonAssocSemiring R]

/-- **Frequencies add: an output band** (QED3 supplement, Theorem 5.14 Step 6, L3903–3905): if
`g` is carried by `s ≤ a` and `b₁ < s P ≤ b₂`, then in `∑ p, u (P - p) * g p` only the modes `P - p`
of `u` with `b₁ - a < s (P - p) ≤ b₂ + a` contribute. -/
theorem sum_mul_eq_sum_ite_mul_of_subadditive {s : G → ℝ} (hs : ∀ x y, s (x + y) ≤ s x + s y)
    (hneg : ∀ x, s (-x) = s x) {u g : G → R} {a b₁ b₂ : ℝ} (hg : ∀ p, g p ≠ 0 → s p ≤ a)
    {P : G} (hP₁ : b₁ < s P) (hP₂ : s P ≤ b₂) :
    ∑ p, u (P - p) * g p =
      ∑ p, (if b₁ - a < s (P - p) ∧ s (P - p) ≤ b₂ + a then u (P - p) else 0) * g p := by
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hgp : g p = 0
  · rw [hgp, mul_zero, mul_zero]
  · have hp := hg p hgp
    have h := abs_sub_le_and_le_add_of_subadditive hs hneg p P
    have hc : b₁ - a < s (P - p) ∧ s (P - p) ≤ b₂ + a :=
      ⟨by linarith [(abs_sub_le_iff.1 h.1).2], by linarith [h.2]⟩
    simp only [hc, and_self, ↓reduceIte]

/-- **Frequencies add: an input band** (QED3 supplement, Theorem 5.14 Step 6, L3910–3911): if `g`
is carried by `a₁ ≤ s ≤ a₂` and `s P ≤ b`, then in `∑ p, u (P - p) * g p` only the modes `P - p` of
`u` with `a₁ - b ≤ s (P - p) ≤ a₂ + b` contribute. -/
theorem sum_mul_eq_sum_ite_mul_of_subadditive' {s : G → ℝ} (hs : ∀ x y, s (x + y) ≤ s x + s y)
    (hneg : ∀ x, s (-x) = s x) {u g : G → R} {a₁ a₂ b : ℝ}
    (hg : ∀ p, g p ≠ 0 → a₁ ≤ s p ∧ s p ≤ a₂) {P : G} (hP : s P ≤ b) :
    ∑ p, u (P - p) * g p =
      ∑ p, (if a₁ - b ≤ s (P - p) ∧ s (P - p) ≤ a₂ + b then u (P - p) else 0) * g p := by
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hgp : g p = 0
  · rw [hgp, mul_zero, mul_zero]
  · have hp := hg p hgp
    have h := abs_sub_le_and_le_add_of_subadditive hs hneg p P
    have hc : a₁ - b ≤ s (P - p) ∧ s (P - p) ≤ a₂ + b :=
      ⟨by linarith [(abs_sub_le_iff.1 h.1).1, hp.1], by linarith [h.2, hp.2]⟩
    simp only [hc, and_self, ↓reduceIte]

end Finset
