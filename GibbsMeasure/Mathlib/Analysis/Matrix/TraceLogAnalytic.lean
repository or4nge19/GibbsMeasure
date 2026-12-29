/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLog

/-!
# Analyticity of the trace of the logarithmic series of `1 + X`

The sum `X ↦ ∑_k (-1)^{k+1} tr (X^k) / k` of `GibbsMeasure.Mathlib.Analysis.Matrix.TraceLog` is a
continuous logarithm of the polynomial `X ↦ det (1 + X)` on the open unit ball of the `L²`
operator norm (`Matrix.exp_tsum_trace_log`, `Matrix.continuousOn_tsum_trace_log`), hence analytic
there (`Complex.analyticOnNhd_of_exp_comp_eqOn`).

## Main results

* `Matrix.analyticAt_det_one_add`: `X ↦ det (1 + X)` is analytic.
* `Matrix.analyticOnNhd_tsum_trace_log`: the sum of the logarithmic series of the traces is
  analytic on the open unit ball.

Searched (pin d13f23b7): no analyticity of `Matrix.det` in Mathlib (`rg "analytic" | rg det`
under `Mathlib`: only `UpperHalfPlane.analyticAt_smul`); the carrier proves it only for its
torus operator (`LinkFamily.analyticAt_det_add_torusOp`,
`GibbsMeasure/Model/LatticeGauge/TorusPolarization.lean`), by the same Leibniz expansion.

## References

* [RR1] *Reference response*, Prop. 7.1 (`prop:interacting-one-cell`), proof: the series
  `g_D` "converges, is analytic, vanishes at zero".
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `X ↦ det (1 + X)` is analytic (Leibniz expansion of the determinant). -/
theorem analyticAt_det_one_add (X₀ : Matrix n n ℂ) :
    AnalyticAt ℂ (fun X : Matrix n n ℂ ↦ (1 + X).det) X₀ := by
  have he (i j : n) : AnalyticAt ℂ (fun X : Matrix n n ℂ ↦ (1 + X) i j) X₀ := by
    have hl : AnalyticAt ℂ (fun X : Matrix n n ℂ ↦ X i j) X₀ :=
      (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).analyticAt X₀
    simp only [Matrix.add_apply]
    exact analyticAt_const.add hl
  simp_rw [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ he _ _)

/-- **The trace of the logarithmic series is analytic** on the open unit ball of the `L²`
operator norm. -/
theorem analyticOnNhd_tsum_trace_log :
    AnalyticOnNhd ℂ (fun X : Matrix n n ℂ ↦ ∑' k : ℕ, (-1) ^ (k + 1) * (X ^ k).trace / k)
      (Metric.ball 0 1) :=
  analyticOnNhd_of_exp_comp_eqOn Metric.isOpen_ball (fun X _ ↦ analyticAt_det_one_add X)
    continuousOn_tsum_trace_log fun _ hX ↦
      exp_tsum_trace_log (spectralRadius_lt_one_of_norm_lt_one (mem_ball_zero_iff.1 hX))

end Matrix
