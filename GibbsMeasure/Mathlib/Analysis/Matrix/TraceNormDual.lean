/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormSeminorm

/-!
# The operator norm as the trace-norm dual on complex matrices

`Matrix.norm_le_of_forall_norm_trace_mul_le`: a complex matrix `M` with
`‖tr (z M)‖ ≤ C ‖z‖₁` for every complex matrix `z` has operator norm `‖M‖ ≤ C` (test on the rank-one
`z = x (M x)*`, whose trace norm is at most `‖x‖ ‖M x‖`, `Matrix.norm_vecMulVec_star_le_mul`).
This is the complex form of the Hermitian duality
`Matrix.IsHermitian.norm_le_of_abs_re_trace_mul_le` (`Matrix.TraceNormSeminorm`), with no
Hermiticity of `M` and no factor two: the dual bound of a complex trace-dual force (research note
rs103 §8.3 at complex fields).

Searched (pin `d13f23b7`): Mathlib has no trace-norm duality for matrices; the carrier has the
Hermitian form and the rank-one bound `Matrix.norm_vecMulVec_star_le_mul`
(`Matrix.TraceNormSeminorm`).
-/

@[expose] public section

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The operator norm is the trace-norm dual**: if `‖tr (z M)‖ ≤ C ‖z‖₁` for every complex
matrix `z`, then `‖M‖ ≤ C` (at `z = x (M x)*`, `tr (z M) = ‖M x‖²` and `‖z‖₁ ≤ ‖x‖ ‖M x‖`). -/
theorem norm_le_of_forall_norm_trace_mul_le {M : Matrix n n ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z : Matrix n n ℂ, ‖(z * M).trace‖ ≤ C * traceNorm z) : ‖M‖ ≤ C := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x ↦ ?_
  set T := toEuclideanCLM (n := n) (𝕜 := ℂ) M
  set w := T x
  set z := vecMulVec (WithLp.ofLp x) (star (WithLp.ofLp w))
  have htr : (z * M).trace = ⟪w, w⟫_ℂ := by
    rw [vecMulVec_mul, trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct,
      ofLp_toEuclideanCLM, dotProduct_comm (WithLp.ofLp x), ← dotProduct_mulVec, dotProduct_comm]
  have hN : traceNorm z ≤ ‖x‖ * ‖w‖ := by
    refine (traceNorm_le_rank_mul_norm _).trans ?_
    have hr : (z.rank : ℝ) ≤ 1 := by exact_mod_cast rank_vecMulVec_le _ _
    calc (z.rank : ℝ) * ‖z‖ ≤ 1 * (‖x‖ * ‖w‖) :=
          mul_le_mul hr (norm_vecMulVec_star_le_mul x w) (norm_nonneg _) zero_le_one
      _ = ‖x‖ * ‖w‖ := one_mul _
  have h := (hC z).trans (mul_le_mul_of_nonneg_left hN hC0)
  rw [htr, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h
  rcases (norm_nonneg w).eq_or_lt with hw | hw
  · rw [← hw]
    positivity
  · nlinarith

end Matrix
