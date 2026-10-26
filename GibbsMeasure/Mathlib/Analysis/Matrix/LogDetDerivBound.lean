/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetIterated
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormChain

/-!
# Bounds for the fourth logarithmic determinant derivative

The five cyclic traces have coefficients with absolute sum `26`. A common bound for resolvent
chains of total derivative order four therefore bounds the fourth logarithmic derivative.
-/

@[expose] public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- A common bound on chains of total derivative order four bounds the fourth logarithmic
determinant trace expression. -/
theorem norm_trace_fourth_le (G : Matrix n n 𝕜) (T : ℕ → Matrix n n 𝕜) {K : ℝ}
    (h : ∀ (k : ℕ), k < 4 → ∀ (j : Fin (k + 1) → ℕ),
      (∀ i, 0 < j i) → (∑ i, j i) = 4 →
      ‖(List.ofFn fun i ↦ G * T (j i)).prod.trace‖ ≤ K) :
    ‖(G * T 4).trace - 4 • (G * T 1 * G * T 3).trace -
      3 • (G * T 2 * G * T 2).trace + 12 • (G * T 1 * G * T 1 * G * T 2).trace -
      6 • ((G * T 1) ^ 4).trace‖ ≤ 26 * K := by
  have h4 : ‖(G * T 4).trace‖ ≤ K := by
    simpa [List.ofFn_succ] using h 0 (by omega) ![4] (by decide) (by decide)
  have h13 : ‖(G * T 1 * G * T 3).trace‖ ≤ K := by
    simpa [List.ofFn_succ, mul_assoc] using h 1 (by omega) ![1, 3] (by decide) (by decide)
  have h22 : ‖(G * T 2 * G * T 2).trace‖ ≤ K := by
    simpa [List.ofFn_succ, mul_assoc] using h 1 (by omega) ![2, 2] (by decide) (by decide)
  have h112 : ‖(G * T 1 * G * T 1 * G * T 2).trace‖ ≤ K := by
    simpa [List.ofFn_succ, mul_assoc] using h 2 (by omega) ![1, 1, 2] (by decide) (by decide)
  have h1111 : ‖((G * T 1) ^ 4).trace‖ ≤ K := by
    simpa [List.ofFn_succ, pow_succ, mul_assoc] using
      h 3 (by omega) ![1, 1, 1, 1] (by decide) (by decide)
  calc _ ≤ ‖(G * T 4).trace‖ + ‖4 • (G * T 1 * G * T 3).trace‖ +
        ‖3 • (G * T 2 * G * T 2).trace‖ + ‖12 • (G * T 1 * G * T 1 * G * T 2).trace‖ +
        ‖6 • ((G * T 1) ^ 4).trace‖ := by
          calc _ ≤ ‖(G * T 4).trace - 4 • (G * T 1 * G * T 3).trace -
                3 • (G * T 2 * G * T 2).trace + 12 • (G * T 1 * G * T 1 * G * T 2).trace‖ +
              ‖6 • ((G * T 1) ^ 4).trace‖ := norm_sub_le _ _
            _ ≤ _ := by
              gcongr
              exact (norm_add_le _ _).trans (add_le_add
                ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ 26 * K := by
      simp only [nsmul_eq_mul, norm_mul, RCLike.norm_natCast]
      norm_num only [Nat.cast_ofNat]
      linarith

end Matrix
