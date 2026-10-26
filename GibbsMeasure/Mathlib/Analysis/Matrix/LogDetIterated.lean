/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Iterated logarithmic derivatives of matrix determinants

The third derivative of `logDeriv (det ∘ T)` is the fourth cyclic resolvent trace expression.
This identity holds over real or complex scalars. For a complex matrix curve, it recovers the
fourth derivative of any locally valid logarithm, with a constant factor selecting the branch.

The operator-norm matrix instances needed here are kept separate from the general cyclic-trace
calculus in `LogDetDeriv` and its consumers using other matrix norms.
-/

@[expose] public section

open Filter Topology

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- The third derivative of the logarithmic derivative of a determinant is the fourth cyclic
resolvent trace expression. This formulation is independent of logarithm branches. -/
theorem iteratedDeriv_three_logDeriv_det {𝕜 : Type*} [RCLike 𝕜]
    {n : Type*} [Fintype n] [DecidableEq n] {T : ℕ → 𝕜 → Matrix n n 𝕜} {z : 𝕜}
    (hT : ∀ j < 4, ∀ᶠ w in 𝓝 z, HasDerivAt (T j) (T (j + 1) w) w)
    (hz : IsUnit (T 0 z)) :
    iteratedDeriv 3 (logDeriv fun w ↦ (T 0 w).det) z =
      ((T 0 z)⁻¹ * T 4 z).trace - 4 • ((T 0 z)⁻¹ * T 1 z * (T 0 z)⁻¹ * T 3 z).trace -
      3 • ((T 0 z)⁻¹ * T 2 z * (T 0 z)⁻¹ * T 2 z).trace +
      12 • ((T 0 z)⁻¹ * T 1 z * (T 0 z)⁻¹ * T 1 z * (T 0 z)⁻¹ * T 2 z).trace -
      6 • (((T 0 z)⁻¹ * T 1 z) ^ 4).trace := by
  let τ := (traceLinearMap n 𝕜 𝕜).toContinuousLinearMap
  have hτ : ∀ A B, τ (A * B) = τ (B * A) := trace_mul_comm
  have h0 := hT 0 (by omega)
  have h1 := hT 1 (by omega)
  have h2 := hT 2 (by omega)
  have h3 := hT 3 (by omega)
  have hne : ∀ᶠ w in 𝓝 z, (T 0 w).det ≠ 0 :=
    h0.self_of_nhds.matrix_det.continuousAt.eventually_ne
      (isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1 hz))
  have hu : ∀ᶠ w in 𝓝 z, IsUnit (T 0 w) := hne.mono fun w hw ↦
    (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hw)
  let f1 := fun w ↦ ((T 0 w)⁻¹ * T 1 w).trace
  let f2 := fun w ↦ ((T 0 w)⁻¹ * T 2 w - (T 0 w)⁻¹ * T 1 w * (T 0 w)⁻¹ * T 1 w).trace
  let f3 := fun w ↦ ((T 0 w)⁻¹ * T 3 w).trace -
    3 • ((T 0 w)⁻¹ * T 1 w * (T 0 w)⁻¹ * T 2 w).trace +
    2 • ((T 0 w)⁻¹ * T 1 w * (T 0 w)⁻¹ * T 1 w * (T 0 w)⁻¹ * T 1 w).trace
  have hd1 : logDeriv (fun w ↦ (T 0 w).det) =ᶠ[𝓝 z] f1 := by
    filter_upwards [h0, hne] with w hw hn
    rw [logDeriv_apply, (hw.matrix_det_of_isUnit (isUnit_iff_ne_zero.2 hn)).deriv]
    dsimp [f1]
    field_simp
  have hd2 : deriv f1 =ᶠ[𝓝 z] f2 := by
    filter_upwards [h0, h1, hu] with w hw0 hw1 hwu
    have h := τ.hasFDerivAt.comp_hasDerivAt w (hw0.ringInverse_mul hw1 hwu)
    simpa [τ, f1, f2, Function.comp_def, nonsing_inv_eq_ringInverse] using h.deriv
  have hd3 : deriv f2 =ᶠ[𝓝 z] f3 := by
    filter_upwards [h0, h1, h2, hu] with w hw0 hw1 hw2 hwu
    have h := HasDerivAt.map_ringInverse_mul_sub τ hτ hw0 hw1 hw2 hwu
    simpa [τ, f2, f3, nonsing_inv_eq_ringInverse] using h.deriv
  have hd4 := HasDerivAt.map_ringInverse_mul_third τ hτ h0.self_of_nhds h1.self_of_nhds
    h2.self_of_nhds h3.self_of_nhds hu.self_of_nhds
  calc iteratedDeriv 3 (logDeriv fun w ↦ (T 0 w).det) z
      = iteratedDeriv 3 f1 z := hd1.iteratedDeriv_eq 3
    _ = iteratedDeriv 2 f2 z := by
        rw [show 3 = 2 + 1 by rfl, iteratedDeriv_succ']
        exact hd2.iteratedDeriv_eq 2
    _ = iteratedDeriv 1 f3 z := by
        rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ']
        exact hd3.iteratedDeriv_eq 1
    _ = _ := by simpa [τ, f3, iteratedDeriv_one, nonsing_inv_eq_ringInverse] using hd4.deriv

/-- A constant factor selects a local logarithm branch without changing fourth derivatives.
At an invertible evaluation point take `c = (det (T 0 z))⁻¹`. -/
theorem iteratedDeriv_four_log_mul_det {n : Type*} [Fintype n] [DecidableEq n]
    {T : ℕ → ℂ → Matrix n n ℂ} {z c : ℂ}
    (hT : ∀ j < 4, ∀ᶠ w in 𝓝 z, HasDerivAt (T j) (T (j + 1) w) w)
    (hz : c * (T 0 z).det ∈ Complex.slitPlane) :
    iteratedDeriv 4 (fun w ↦ Complex.log (c * (T 0 w).det)) z =
      ((T 0 z)⁻¹ * T 4 z).trace - 4 • ((T 0 z)⁻¹ * T 1 z * (T 0 z)⁻¹ * T 3 z).trace -
      3 • ((T 0 z)⁻¹ * T 2 z * (T 0 z)⁻¹ * T 2 z).trace +
      12 • ((T 0 z)⁻¹ * T 1 z * (T 0 z)⁻¹ * T 1 z * (T 0 z)⁻¹ * T 2 z).trace -
      6 • (((T 0 z)⁻¹ * T 1 z) ^ 4).trace := by
  obtain ⟨hc, hd⟩ := mul_ne_zero_iff.1 (Complex.slitPlane_ne_zero hz)
  have h0 := hT 0 (by omega)
  have hs : ∀ᶠ w in 𝓝 z, c * (T 0 w).det ∈ Complex.slitPlane :=
    ((h0.self_of_nhds.matrix_det.const_mul c).continuousAt).eventually
      (Complex.isOpen_slitPlane.mem_nhds hz)
  have hderiv : deriv (fun w ↦ Complex.log (c * (T 0 w).det)) =ᶠ[𝓝 z]
      logDeriv (fun w ↦ (T 0 w).det) := by
    filter_upwards [h0, hs] with w hw hsw
    have h := Complex.deriv_log_comp_eq_logDeriv
      ((hw.matrix_det.const_mul c).differentiableAt) hsw
    simpa only [Function.comp_def, logDeriv_const_mul w c hc] using h
  rw [show 4 = 3 + 1 by rfl, iteratedDeriv_succ', hderiv.iteratedDeriv_eq 3]
  exact iteratedDeriv_three_logDeriv_det hT
    ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))

end Matrix
