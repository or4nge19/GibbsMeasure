/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Asymptotics.Arith

/-!
# A Schwarz lemma of order three along complex lines

A function vanishing to third order at `0`, complex differentiable on the ball of radius `R` and
bounded by `‖z‖² w` on the complex line of `x`, is bounded by `‖x‖ w / R` at `x`
(`norm_le_norm_mul_div_of_isLittleO_sq`).
-/

@[expose] public section

open Filter Metric Topology

/-- **A Schwarz lemma of order three along complex lines**: for `V` complex differentiable on the
ball of radius `R` about `0` with `V y = o(‖y‖²)` at `0`, and `‖V (z • x)‖ ≤ ‖z‖² w` on the part
of the complex line of `x` inside the ball, `‖V x‖ ≤ ‖x‖ w / R` whenever `‖x‖ < R`. -/
theorem norm_le_norm_mul_div_of_isLittleO_sq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {V : E → F} {R w : ℝ}
    (hd : DifferentiableOn ℂ V (ball 0 R)) (hV : V =o[𝓝 0] fun y ↦ ‖y‖ ^ 2) {x : E}
    (hx : ‖x‖ < R) (hw : ∀ z : ℂ, ‖z • x‖ < R → ‖V (z • x)‖ ≤ ‖z‖ ^ 2 * w) :
    ‖V x‖ ≤ ‖x‖ * w / R := by
  have hR : 0 < R := (norm_nonneg x).trans_lt hx
  have h0 : V 0 = 0 := hV.isBigO.eq_zero_imp.self_of_nhds (by simp)
  have hw0 : 0 ≤ w := by
    have h1 := hw 1 (by rwa [one_smul])
    rw [norm_one, one_pow, one_mul] at h1
    exact (norm_nonneg _).trans h1
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [h0, norm_zero, norm_zero, zero_mul, zero_div]
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨g, hg⟩ : ∃ g : ℂ → F, g = fun t ↦ V (t • x) := ⟨_, rfl⟩
  have hg0 : g 0 = 0 := by simp only [hg, zero_smul, h0]
  have hg1 : g 1 = V x := by simp only [hg, one_smul]
  have hmem : ∀ t ∈ ball (0 : ℂ) (R / ‖x‖), ‖t • x‖ < R := fun t ht ↦ by
    rw [mem_ball_zero_iff] at ht
    rw [norm_smul, ← lt_div_iff₀ hxn]
    exact ht
  have hgd : DifferentiableOn ℂ g (ball 0 (R / ‖x‖)) := by
    rw [hg]
    exact hd.comp (differentiableOn_id.smul_const x) fun t ht ↦ mem_ball_zero_iff.2 (hmem t ht)
  have hmaps : Set.MapsTo g (ball 0 (R / ‖x‖)) (closedBall (g 0) ((R / ‖x‖) ^ 2 * w)) := by
    intro t ht
    have hgt : ‖g t‖ ≤ ‖t‖ ^ 2 * w := by rw [hg]; exact hw t (hmem t ht)
    have ht' : ‖t‖ ≤ R / ‖x‖ := (mem_ball_zero_iff.1 ht).le
    rw [mem_closedBall, hg0, dist_zero_right]
    exact hgt.trans (by gcongr)
  have hl : Tendsto (fun t : ℂ ↦ t • x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun t : ℂ ↦ t • x := continuous_id.smul continuous_const
    simpa using hc.tendsto 0
  have h2 : (fun t : ℂ ↦ ‖t • x‖ ^ 2) =O[𝓝 (0 : ℂ)] fun t ↦ ‖t - 0‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound (‖x‖ ^ 2) (Eventually.of_forall fun t ↦ by
      rw [norm_pow, norm_pow, norm_norm, norm_norm, norm_smul, sub_zero, mul_pow, mul_comm])
  have hn : (fun t ↦ g t - g 0) =o[𝓝 (0 : ℂ)] fun t ↦ ‖t - 0‖ ^ 2 :=
    ((hV.comp_tendsto hl).trans_isBigO h2).congr_left fun t ↦ by
      rw [hg0, sub_zero, hg, Function.comp_apply]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (R / ‖x‖) := by
    rw [mem_ball_zero_iff, norm_one, one_lt_div hxn]
    exact hx
  have key := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hgd hmaps hn h1
  rw [hg0, dist_zero_right, dist_zero_right, norm_one, hg1] at key
  have hR0 : R ≠ 0 := hR.ne'
  have hx0' : ‖x‖ ≠ 0 := hxn.ne'
  have hu : R / ‖x‖ ≠ 0 := div_ne_zero hR0 hx0'
  calc ‖V x‖ ≤ (R / ‖x‖) ^ 2 * w * (1 / (R / ‖x‖)) ^ (2 + 1) := key
    _ = (R / ‖x‖ * (1 / (R / ‖x‖))) ^ 2 * w * (1 / (R / ‖x‖)) := by ring
    _ = w / (R / ‖x‖) := by rw [mul_one_div_cancel hu, one_pow, one_mul, mul_one_div]
    _ = ‖x‖ * w / R := by rw [div_div_eq_mul_div]; ring

/-- info:
'norm_le_norm_mul_div_of_isLittleO_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_norm_mul_div_of_isLittleO_sq
