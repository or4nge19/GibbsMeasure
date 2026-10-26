/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.CexpCurve
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormChain

/-!
# Trace norms of exponential conjugation derivatives

Multiplication by the diagonal rates gives the same derivative estimate in trace norm as in
operator norm. Purely imaginary rates cost only an exponential in the imaginary displacement.
The bound retains the trace norm of the initial matrix and never uses the ambient dimension.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `j`-th exponential conjugation derivative in trace norm. -/
theorem traceNorm_cexpCurve_le (a b : n → ℂ) (C : Matrix n n ℂ) (j : ℕ) (z : ℂ) :
    traceNorm (cexpCurve a b C j z) ≤
      (‖a‖ + ‖b‖) ^ j * traceNorm (cexpCurve a b C 0 z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cexpCurve_succ]
    calc traceNorm (diagonal a * cexpCurve a b C j z + cexpCurve a b C j z * diagonal b)
        ≤ ‖diagonal a‖ * traceNorm (cexpCurve a b C j z) +
            traceNorm (cexpCurve a b C j z) * ‖diagonal b‖ :=
          (traceNorm_add_le _ _).trans
            (add_le_add (traceNorm_mul_le_norm_mul _ _) (traceNorm_mul_le_mul_norm _ _))
      _ = (‖a‖ + ‖b‖) * traceNorm (cexpCurve a b C j z) := by
          rw [l2_opNorm_diagonal, l2_opNorm_diagonal]
          ring
      _ ≤ (‖a‖ + ‖b‖) * ((‖a‖ + ‖b‖) ^ j * traceNorm (cexpCurve a b C 0 z)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Purely imaginary exponential rates preserve the initial trace norm up to strip growth. -/
theorem traceNorm_cexpCurve_zero_le (a b : n → ℂ) (ha : ∀ i, (a i).re = 0)
    (hb : ∀ i, (b i).re = 0) (C : Matrix n n ℂ) (z : ℂ) :
    traceNorm (cexpCurve a b C 0 z) ≤
      Real.exp ((‖a‖ + ‖b‖) * |z.im|) * traceNorm C := by
  rw [cexpCurve_zero, add_mul, Real.exp_add]
  refine (traceNorm_mul_le_mul_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (traceNorm_mul_le_norm_mul _ _) (norm_nonneg _)).trans ?_
  have ha' := l2_opNorm_diagonal_cexp_le a ha z
  have hb' := l2_opNorm_diagonal_cexp_le b hb z
  have hC := traceNorm_nonneg C
  calc ‖diagonal (fun i ↦ Complex.exp (a i * z))‖ * traceNorm C *
        ‖diagonal (fun i ↦ Complex.exp (b i * z))‖
      ≤ Real.exp (‖a‖ * |z.im|) * traceNorm C * Real.exp (‖b‖ * |z.im|) := by gcongr
    _ = _ := by ring

/-- Derivatives on a complex strip retain the initial matrix's trace norm. -/
theorem traceNorm_cexpCurve_le_of_re_eq_zero (a b : n → ℂ) (ha : ∀ i, (a i).re = 0)
    (hb : ∀ i, (b i).re = 0) (C : Matrix n n ℂ) (j : ℕ) (z : ℂ) :
    traceNorm (cexpCurve a b C j z) ≤
      (‖a‖ + ‖b‖) ^ j * Real.exp ((‖a‖ + ‖b‖) * |z.im|) * traceNorm C := by
  exact (traceNorm_cexpCurve_le a b C j z).trans
    ((mul_le_mul_of_nonneg_left (traceNorm_cexpCurve_zero_le a b ha hb C z)
      (by positivity)).trans_eq (mul_assoc _ _ _).symm)

end Matrix
