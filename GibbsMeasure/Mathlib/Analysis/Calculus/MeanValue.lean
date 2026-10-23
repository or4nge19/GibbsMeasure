/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Support

/-!
# Vanishing of compactly supported functions with a vanishing directional derivative

`HasCompactSupport.eq_zero_of_fderiv_apply_eq_zero`: a compactly supported differentiable `f`
with `fderiv f x v = 0` for all `x` and some `v ≠ 0` is zero (constant along the lines
`x + t v`, which leave the support).

## Searches

Mathlib `d13f23b7`: `is_const_of_fderiv_eq_zero`, `is_const_of_deriv_eq_zero`,
`HasCompactSupport.fderiv_apply`; no vanishing statement from a single directional derivative.
-/

@[expose] public section

open Set

/-- A compactly supported differentiable function whose derivative along some `v ≠ 0` vanishes
identically is zero. -/
theorem HasCompactSupport.eq_zero_of_fderiv_apply_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : HasCompactSupport f) (hd : Differentiable ℝ f) {v : E} (hv : v ≠ 0)
    (h : ∀ x, fderiv ℝ f x v = 0) : f = 0 := by
  funext x
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  set g : ℝ → F := fun t ↦ f (x + t • v)
  have hg : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have := (hd (x + t • v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x)
    simpa [g, h, Function.comp_def] using this
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) fun t ↦ (hg t).deriv
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set T := (|R| + ‖x‖ + 1) / ‖v‖
  have hT : x + T • v ∉ tsupport f := fun hx ↦ by
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := norm_sub_le (x + T • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv'.ne'] at h2
    linarith [le_abs_self R]
  have := hc 0 T
  simp only [g, zero_smul, add_zero] at this
  rw [this, image_eq_zero_of_notMem_tsupport hT, Pi.zero_apply]
