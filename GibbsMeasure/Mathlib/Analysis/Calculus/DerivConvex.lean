/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Algebra.Group.Order

/-!
# Inward derivatives give forward curves in the interior of a convex set
-/

@[expose] public section

open Filter Topology Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {x : ℝ} {v : E}

/-- A positive step along the right derivative suffices. -/
theorem HasDerivWithinAt.eventually_mem_interior_of_add_mem
    (hf : HasDerivWithinAt f v (Ioi x) x) {s : Set E} (hs : Convex ℝ s)
    (hx : f x ∈ closure s) {r : ℝ} (hr : 0 < r)
    (hv : f x + r • v ∈ interior s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x + t) ∈ interior s := by
  have H := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hf
  have ha : Tendsto (x + ·) (𝓝[>] 0) (𝓝[>] x) := by
    rw [Tendsto, map_add_left_nhdsGT, add_zero]
  have ht := (((H.comp ha).const_smul r).const_add (f x)).eventually
    (isOpen_interior.eventually_mem hv)
  filter_upwards [ht, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr)]
    with t h (ht₀ : 0 < t) (ht₁ : t < r)
  have he := hs.add_smul_mem_interior' hx h (t := t / r)
    ⟨div_pos ht₀ hr, (div_le_one hr).mpr ht₁.le⟩
  simpa only [smul_smul, ← mul_assoc, div_mul_cancel₀ _ hr.ne', Function.comp_apply,
    slope_def_module, add_sub_cancel_left, mul_inv_cancel₀ ht₀.ne', one_smul,
    add_sub_cancel] using he

/-- The norm itself need not be differentiable, even at an active constraint. -/
theorem HasDerivWithinAt.eventually_norm_lt_of_norm_add_lt
    (hf : HasDerivWithinAt f v (Ioi x) x)
    {r : ℝ} (hx : ‖f x‖ ≤ r) {a : ℝ} (ha : 0 < a) (hv : ‖f x + a • v‖ < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f (x + t)‖ < r := by
  have hr := (norm_nonneg _).trans_lt hv
  have h := hf.eventually_mem_interior_of_add_mem (convex_ball (0 : E) r)
    (by rwa [closure_ball (0 : E) hr.ne', mem_closedBall_zero_iff]) ha
    (by rwa [isOpen_ball.interior_eq, mem_ball_zero_iff])
  simpa only [isOpen_ball.interior_eq, mem_ball_zero_iff] using h
