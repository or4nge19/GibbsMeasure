/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.RowSumHolomorphic

/-!
# Row bounds of Hölder quotients on short and long pairs, and the Cauchy step

* `Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul`: if the rows of two matrices `H`, `H̄`
  are at most `C`, and on every pair either the Hölder rows are at most `C` (short pairs) or
  `1 ≤ D q` with phases at most `3` (long pairs,
  `Matrix.sum_norm_holderQuotient_mul_apply_le_of_one_le`), then the rows of `H`, `H̄` and of
  both Hölder quotients are at most `4 C`.
* `Matrix.sum_norm_sub_apply_one_zero_le`: a holomorphic matrix family on the disc `|t| < r`,
  `1 < r`, with rows at most `S` changes between `0` and `1` by rows at most `2 S / r`
  (`Matrix.sum_norm_sub_apply_le_div_mul_of_differentiableOn`).
-/

@[expose] public section

noncomputable section

open Finset Metric

namespace Matrix

section Sharp

variable {V K Q s : Type*} [Fintype V] [DecidableEq V] [Fintype K] [Fintype s] [DecidableEq s]

/-- **Rows of two matrices and of their Hölder quotients**: let the rows of `H` and `H̄` have
sums at most `C`, and let every pair be short, with the rows of `δ_U H` and `δ_{U'} H̄` at most
`C`, or long, with `1 ≤ D q` and phases `|U q|, |U' q| ≤ 3`. Then the rows of `H`, `δ_U H`, `H̄`
and `δ_{U'} H̄` have sums at most `4 C`. -/
theorem sum_norm_holderQuotient_mul_rows_le_four_mul (H Hb : Matrix (V × s) K ℂ) (fst snd : Q → V)
    (D : Q → ℝ) (U U' : Q → ℂ) (short : Q → Prop) {C : ℝ} (hH : ∀ a, ∑ j, ‖H a j‖ ≤ C)
    (hHb : ∀ a, ∑ j, ‖Hb a j‖ ≤ C)
    (hshort : ∀ q : Q × s, short q.1 →
      ∑ j, ‖(holderQuotient (s := s) fst snd D U * H) q j‖ ≤ C ∧
        ∑ j, ‖(holderQuotient (s := s) fst snd D U' * Hb) q j‖ ≤ C)
    (hlong : ∀ q, ¬ short q → 1 ≤ D q ∧ ‖U q‖ ≤ 3 ∧ ‖U' q‖ ≤ 3) :
    (∀ a, ∑ j, ‖H a j‖ ≤ 4 * C) ∧
      (∀ q, ∑ j, ‖(holderQuotient (s := s) fst snd D U * H) q j‖ ≤ 4 * C) ∧
      (∀ a, ∑ j, ‖Hb a j‖ ≤ 4 * C) ∧
      (∀ q, ∑ j, ‖(holderQuotient (s := s) fst snd D U' * Hb) q j‖ ≤ 4 * C) := by
  have hC (a : V × s) : 0 ≤ C := (sum_nonneg fun j _ ↦ norm_nonneg _).trans (hH a)
  have h4 (a : V × s) {x : ℝ} (hx : x ≤ C) : x ≤ 4 * C := hx.trans (by linarith [hC a])
  refine ⟨fun a ↦ h4 a (hH a), fun q ↦ ?_, fun a ↦ h4 a (hHb a), fun q ↦ ?_⟩
  · by_cases hq : short q.1
    · exact h4 (fst q.1, q.2) (hshort q hq).1
    · obtain ⟨hD, hU, -⟩ := hlong q.1 hq
      have h := sum_norm_holderQuotient_mul_apply_le_of_one_le fst snd D U H q hD hU hH
      linarith
  · by_cases hq : short q.1
    · exact h4 (fst q.1, q.2) (hshort q hq).2
    · obtain ⟨hD, -, hU'⟩ := hlong q.1 hq
      have h := sum_norm_holderQuotient_mul_apply_le_of_one_le fst snd D U' Hb q hD hU' hHb
      linarith

end Sharp

section Difference

variable {m n : Type*} [Fintype n]

/-- **The Cauchy step between `0` and `1`**: if every entry of `t ↦ O t` is holomorphic on the
disc `|t| < r`, `1 < r`, with rows at most `S` there, then `O 1 - O 0` has rows at most
`2 S / r`. -/
theorem sum_norm_sub_apply_one_zero_le {O : ℂ → Matrix m n ℂ} {r S : ℝ} (hr : 1 < r)
    (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ O t i j) (ball 0 r))
    (hS : ∀ t ∈ ball (0 : ℂ) r, ∀ i, ∑ j, ‖O t i j‖ ≤ S) (i : m) :
    ∑ j, ‖(O 1 - O 0) i j‖ ≤ 2 * S / r := by
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) r := by simpa using hr
  simpa using sum_norm_sub_apply_le_div_mul_of_differentiableOn hd hS h1 i

end Difference

end Matrix
