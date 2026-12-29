/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Differences of cut-off vector-valued functions

Multiplication by a scalar cutoff preserves a local difference bound up to the
cutoff's own difference times the local size bound. Only values where the cutoff
is nonzero are controlled, so the estimate includes zero-extension boundaries.
-/

@[expose] public section

/-- A cutoff needs bounds on the vectors only where its coefficient is nonzero,
and a difference bound only when both coefficients are nonzero. -/
theorem norm_smul_sub_smul_le_of_nonzero
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s t B G δ : ℝ} {u v : E}
    (hB : 0 ≤ B) (hG : 0 ≤ G) (ht : |t| ≤ 1) (hd : |s - t| ≤ δ)
    (hu : s ≠ 0 → ‖u‖ ≤ B) (hv : t ≠ 0 → ‖v‖ ≤ B)
    (huv : s ≠ 0 → t ≠ 0 → ‖u - v‖ ≤ G) :
    ‖s • u - t • v‖ ≤ G + δ * B := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hd
  by_cases hs0 : s = 0
  · subst s
    by_cases ht0 : t = 0
    · subst t
      simpa only [zero_smul, sub_self, norm_zero] using
        add_nonneg hG (mul_nonneg hδ hB)
    · simp only [zero_smul, zero_sub, norm_neg, norm_smul,
        Real.norm_eq_abs]
      have htd : |t| ≤ δ := by simpa only [zero_sub, abs_neg] using hd
      exact (mul_le_mul htd (hv ht0) (norm_nonneg _) hδ).trans
        (le_add_of_nonneg_left hG)
  · by_cases ht0 : t = 0
    · subst t
      simp only [zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
      have hsd : |s| ≤ δ := by simpa only [sub_zero] using hd
      exact (mul_le_mul hsd (hu hs0) (norm_nonneg _) hδ).trans
        (le_add_of_nonneg_left hG)
    · have he : s • u - t • v = (s - t) • u + t • (u - v) := by
        rw [sub_smul, smul_sub]
        abel
      rw [he]
      calc
        _ ≤ ‖(s - t) • u‖ + ‖t • (u - v)‖ := norm_add_le _ _
        _ = |s - t| * ‖u‖ + |t| * ‖u - v‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ δ * B + 1 * G := add_le_add
          (mul_le_mul hd (hu hs0) (norm_nonneg _) hδ)
          (mul_le_mul ht (huv hs0 ht0) (norm_nonneg _) zero_le_one)
        _ = G + δ * B := by ring
