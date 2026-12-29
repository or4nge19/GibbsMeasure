/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Term-by-term derivatives of a dominated series of analytic functions

Let the functions `f n` on a complex normed space be analytic on an open set `U`, with
`‖f n u‖ ≤ b n` on `U` and `∑ b n < ∞`. At every `x ∈ U` and for every order `k`, the `k`-th
derivatives `D^k (f n) x` are summable with sum `D^k (∑' n, f n) x`
(`hasSum_iteratedFDeriv_of_analyticOnNhd`, `iteratedFDeriv_tsum_apply_of_analyticOnNhd`). The
proof is by induction on `k`: on a ball `B(x, R) ⊆ U` the Cauchy estimates bound the
`(k + 1)`-st derivatives of the terms on `B(x, R / 2)` by `b n / a^{k+1}` with
`a = R / (2 (k + 1))`, and the series of the `k`-th derivatives is differentiated term by term on
that ball.

## Searches

Weierstrass' theorem for such series, the analyticity of the sum, is
`analyticOnNhd_tsum_of_summable`. Mathlib's `iteratedFDeriv_tsum_apply` asks for summable bounds
of the derivatives of the terms on the whole space; no declaration differentiates a series of
analytic functions term by term on an open set from bounds of the terms (search `tsum` with
`iteratedFDeriv`, `fderiv`, `deriv`).
-/

@[expose] public section

open Metric Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F]

/-- **Term-by-term derivatives of a dominated series of analytic functions**: if every `f n` is
analytic on the open set `U`, `‖f n u‖ ≤ b n` on `U` and `b` is summable, then at every `x ∈ U`
the `k`-th derivatives `D^k (f n) x` are summable with sum `D^k (∑' n, f n) x`. -/
theorem hasSum_iteratedFDeriv_of_analyticOnNhd {f : ℕ → E → F} {b : ℕ → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (hb : Summable b)
    (hfb : ∀ n, ∀ u ∈ U, ‖f n u‖ ≤ b n) (k : ℕ) {x : E} (hx : x ∈ U) :
    HasSum (fun n ↦ iteratedFDeriv ℂ k (f n) x)
      (iteratedFDeriv ℂ k (fun u ↦ ∑' n, f n u) x) := by
  induction k generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((Summable.of_norm_bounded hb fun n ↦ hfb n x hx).hasSum).mapL
      (continuousMultilinearCurryFin0 ℂ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ k ih =>
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
    have hball : ∀ n, AnalyticOnNhd ℂ (f n) (ball x R) := fun n ↦ (hf n).mono hRU
    have hbd : ∀ n, ∀ z ∈ ball x R, ‖f n z‖ ≤ b n := fun n z hz ↦ hfb n z (hRU hz)
    obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = R / (2 * ((k : ℝ) + 1)) := ⟨_, rfl⟩
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk' : (k : ℝ) + 1 ≠ 0 := hk.ne'
    have ha : 0 < a := by
      rw [ha_def]
      positivity
    have hka : ((k + 1 : ℕ) : ℝ) * a = R / 2 := by
      rw [ha_def]
      push_cast
      rw [mul_div_assoc', mul_comm 2 ((k : ℝ) + 1), ← div_div, mul_div_cancel_left₀ _ hk']
    have hk1 : ((k + 1 : ℕ) : ℝ) * a < R := by linarith
    have hk0 : (k : ℝ) * a < R := by
      have h1 : ((k + 1 : ℕ) : ℝ) * a = (k : ℝ) * a + a := by
        push_cast
        ring
      linarith
    have hD : ∀ n, ∀ y ∈ ball x (R / 2),
        ‖iteratedFDeriv ℂ (k + 1) (f n) y‖ ≤ b n / a ^ (k + 1) := fun n y hy ↦
      norm_iteratedFDeriv_le_of_forall_mem_ball ha (hball n) (hbd n) (k + 1) hk1
        (by rw [mem_ball] at hy ⊢; linarith)
    have hD0 : ∀ n, ‖iteratedFDeriv ℂ k (f n) x‖ ≤ b n / a ^ k := fun n ↦
      norm_iteratedFDeriv_le_of_forall_mem_ball ha (hball n) (hbd n) k hk0
        (mem_ball_self (by linarith))
    have hx2 : x ∈ ball x (R / 2) := mem_ball_self (half_pos hR)
    have hT := hasFDerivAt_tsum_of_isPreconnected (f := fun n ↦ iteratedFDeriv ℂ k (f n))
      (f' := fun n y ↦ fderiv ℂ (iteratedFDeriv ℂ k (f n)) y) (hb.div_const (a ^ (k + 1)))
      isOpen_ball (convex_ball x (R / 2)).isPreconnected
      (fun n y hy ↦ (((hball n).iteratedFDeriv k) y
        (ball_subset_ball (half_le_self hR.le) hy)).differentiableAt.hasFDerivAt)
      (fun n y hy ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hD n y hy) hx2
      ((hb.div_const (a ^ k)).of_norm_bounded hD0) hx2
    have hloc : iteratedFDeriv ℂ k (fun u ↦ ∑' n, f n u) =ᶠ[𝓝 x]
        fun y ↦ ∑' n, iteratedFDeriv ℂ k (f n) y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (ih hy).tsum_eq.symm
    have hsum : Summable fun n ↦ iteratedFDeriv ℂ (k + 1) (f n) x :=
      (hb.div_const (a ^ (k + 1))).of_norm_bounded fun n ↦ hD n x hx2
    convert hsum.hasSum using 1
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hloc.fderiv_eq, hT.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k + 1) ↦ E)
      F).symm.toContinuousLinearEquiv.map_tsum

/-- **Term-by-term derivatives of a dominated series of analytic functions**:
`D^k (∑' n, f n) x = ∑' n, D^k (f n) x` at every `x ∈ U`, under the hypotheses of
`hasSum_iteratedFDeriv_of_analyticOnNhd`. -/
theorem iteratedFDeriv_tsum_apply_of_analyticOnNhd {f : ℕ → E → F} {b : ℕ → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (hb : Summable b)
    (hfb : ∀ n, ∀ u ∈ U, ‖f n u‖ ≤ b n) (k : ℕ) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℂ k (fun u ↦ ∑' n, f n u) x = ∑' n, iteratedFDeriv ℂ k (f n) x :=
  (hasSum_iteratedFDeriv_of_analyticOnNhd hU hf hb hfb k hx).tsum_eq.symm
