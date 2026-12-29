/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Vanishing of functions with a vanishing directional derivative

`eq_zero_of_tendsto_cobounded_of_fderiv_apply_eq_zero`: a differentiable `f` with `f x → 0` as
`x` leaves every bounded set and `fderiv ℝ f x v = 0` for all `x` and some `v ≠ 0` is zero. It is
constant along each line `t ↦ x + t v` (`is_const_of_deriv_eq_zero`), and the line leaves every
bounded set. A compactly supported `f` tends to `0` along the cocompact filter, which is finer
than the cobounded one (`Metric.cobounded_le_cocompact`), so
`HasCompactSupport.eq_zero_of_fderiv_apply_eq_zero` is an instance.

## Searches

Mathlib `d13f23b7` and master `2e9cd836`: `is_const_of_fderiv_eq_zero`,
`is_const_of_deriv_eq_zero`, `HasCompactSupport.fderiv_apply`, `HasCompactSupport.is_zero_at_infty`;
no vanishing statement from a single directional derivative (declaration grep of
`eq_zero_of_tendsto_cobounded`, `eq_zero_of_fderiv_apply_eq_zero`; open Mathlib PRs searched by
`gh pr list --search`: none).
-/

@[expose] public section

open Filter Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A function vanishing at infinity with a vanishing directional derivative is zero**: if `f`
is differentiable, `f x → 0` as `x` leaves every bounded set, and `fderiv ℝ f x v = 0` for all `x`
and some `v ≠ 0`, then `f = 0`. Along each line `t ↦ x + t v` it is constant
(`is_const_of_deriv_eq_zero`), and the line leaves every bounded set. -/
theorem eq_zero_of_tendsto_cobounded_of_fderiv_apply_eq_zero {f : E → F}
    (hf : Tendsto f (Bornology.cobounded E) (𝓝 0)) (hd : Differentiable ℝ f) {v : E} (hv : v ≠ 0)
    (h : ∀ x, fderiv ℝ f x v = 0) : f = 0 := by
  funext x
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) 0 t := fun t ↦ by
    have := (hd (x + t • v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x)
    simpa [h, Function.comp_def] using this
  have hc : ∀ t : ℝ, f (x + t • v) = f x := fun t ↦ by
    simpa using is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
      (fun t ↦ (hg t).deriv) t 0
  have hcurve : Tendsto (fun t : ℝ ↦ x + t • v) atTop (Bornology.cobounded E) :=
    (Metric.tendsto_dist_right_atTop_iff x).1 (by
      simpa [dist_eq_norm, norm_smul] using
        tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hv))
  have hlim := hf.comp hcurve
  rw [show f ∘ (fun t : ℝ ↦ x + t • v) = fun _ ↦ f x from funext hc] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- A compactly supported differentiable function whose derivative along some `v ≠ 0` vanishes
identically is zero: the instance of `eq_zero_of_tendsto_cobounded_of_fderiv_apply_eq_zero` at
`HasCompactSupport.is_zero_at_infty`. -/
theorem HasCompactSupport.eq_zero_of_fderiv_apply_eq_zero {f : E → F}
    (hf : HasCompactSupport f) (hd : Differentiable ℝ f) {v : E} (hv : v ≠ 0)
    (h : ∀ x, fderiv ℝ f x v = 0) : f = 0 :=
  eq_zero_of_tendsto_cobounded_of_fderiv_apply_eq_zero
    (hf.is_zero_at_infty.mono_left Metric.cobounded_le_cocompact) hd hv h
