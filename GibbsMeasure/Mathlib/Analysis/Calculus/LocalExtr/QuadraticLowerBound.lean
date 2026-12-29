/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A local minimum from a quadratic lower bound with a cubic error

The second-order test in a normed group, without differentiability.
-/

@[expose] public section

open Filter Topology

/-- If `f x₀ + c ‖x - x₀‖² - C ‖x - x₀‖³ ≤ f x` on `s` near `x₀` with `c > 0`, then `f` has a
local minimum on `s` at `x₀`. -/
theorem IsLocalMinOn.of_add_sq_sub_mul_pow_three_le {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {s : Set E} {x₀ : E} {c C r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : ∀ x ∈ s, ‖x - x₀‖ < r → f x₀ + c * ‖x - x₀‖ ^ 2 - C * ‖x - x₀‖ ^ 3 ≤ f x) :
    IsLocalMinOn f s x₀ := by
  have hC : 0 < |C| + 1 := by positivity
  have hρ : 0 < Min.min r (c / (|C| + 1)) := lt_min hr (div_pos hc hC)
  refine Filter.eventually_of_mem (inter_mem_nhdsWithin s (Metric.ball_mem_nhds x₀ hρ))
    fun x hx ↦ ?_
  obtain ⟨hxs, hxb⟩ := hx
  rw [Metric.mem_ball, dist_eq_norm] at hxb
  have hn := norm_nonneg (x - x₀)
  have h1 : ‖x - x₀‖ < r := hxb.trans_le (_root_.min_le_left _ _)
  have h2 : ‖x - x₀‖ * (|C| + 1) ≤ c :=
    (le_div_iff₀ hC).1 (hxb.le.trans (_root_.min_le_right _ _))
  have h3 : C * ‖x - x₀‖ ^ 3 ≤ |C| * ‖x - x₀‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hn 3)
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖x - x₀‖)
  have h5 := h x hxs h1
  change f x₀ ≤ f x
  linarith [pow_nonneg hn 3]

/-- info:
'IsLocalMinOn.of_add_sq_sub_mul_pow_three_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsLocalMinOn.of_add_sq_sub_mul_pow_three_le
