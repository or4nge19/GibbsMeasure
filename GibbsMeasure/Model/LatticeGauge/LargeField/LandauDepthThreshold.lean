/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeThreshold

/-!
# Uniform smallness in the Landau depth induction

The incoming jet costs two powers of the scale ratio. The normaliser target and the
divergence then give a common ball radius for every step. The absorbed estimate closes
at the same jet bound, without a factor depending on the number of steps.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge.Multiscale

/-- A single positive threshold for the base chart, the step ball and the two
absorptions. Here `q` controls the target, `P` analysis and `B` synthesis. -/
theorem exists_threshold_landauDepth {d L B₀ C₂ q P B η δ τ : ℝ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hB₀ : 1 ≤ B₀) (hC₂ : 0 ≤ C₂) (hq : 0 ≤ q) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hη : 0 < η) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ γ > 0, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ γ →
      let t := 5 * d * L * (2 * B₀) * (α + β)
      let x := L ^ 2 * t
      let r := q * x
      let s := (d * x + 2 * P * r) / η
      let S := L * (2 * (d * x + B * s))
      β < 2 ∧ x ≤ τ ∧ r < δ ∧ s ≤ η ∧ 36 * (d * L ^ 3) * B₀ * S ≤ 1 / 2 ∧
        50 * (d * L ^ 3) * S ≤ 1 ∧
        B₀ * (4 * α + 2 * (2 * d * L * β) + 2 * (1 + C₂) * S ^ 2 +
          20 * (d * L ^ 3) * α * S) ≤ t := by
  let T := 5 * d * L * (2 * B₀)
  let X := L ^ 2 * T
  let C := L * (2 * (d * X + B * ((d * X + 2 * P * (q * X)) / η)))
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hb : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀
  have hX : 0 ≤ X := by unfold X T; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  let D := 2 * (1 + C₂) * C ^ 2 + 20 * (d * L ^ 3) * C
  have hD : 0 ≤ D := by unfold D; positivity
  have small (a b : ℝ) (hb : 0 < b) : ∀ᶠ z in 𝓝[>] (0 : ℝ), a * z < b :=
    ((continuous_const.mul continuous_id).continuousWithinAt :
      ContinuousWithinAt (fun z : ℝ ↦ a * z) (Set.Ioi 0) 0).eventually
        (gt_mem_nhds (by simpa using hb))
  obtain ⟨γ, hg, hg₂, hx, hr, hs, h36, h50, hrest⟩ :
      ∃ γ > 0, 1 * γ < 2 ∧ X * γ < τ ∧ q * X * γ < δ ∧
        (d * X + 2 * P * (q * X)) * γ < η ^ 2 ∧
        36 * (d * L ^ 3) * B₀ * C * γ < 1 / 2 ∧
        50 * (d * L ^ 3) * C * γ < 1 ∧ D * γ < 1 := by
    refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin, small 1 2 zero_lt_two, small X τ hτ,
      small (q * X) δ hδ, small (d * X + 2 * P * (q * X)) _ (pow_pos hη 2),
      small (36 * (d * L ^ 3) * B₀ * C) _ (half_pos one_pos),
      small (50 * (d * L ^ 3) * C) 1 one_pos, small D 1 one_pos] with z hz h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨hz, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  refine ⟨γ, hg, ?_⟩
  intro α β hα hβ hsmall t x r s S
  have ex : x = X * (α + β) := by unfold x X; rw [mul_assoc]
  have es : S = C * (α + β) := by unfold S C s r; rw [ex]; ring
  refine ⟨by linarith only [hα, hsmall, hg₂], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex]
    exact (mul_le_mul_of_nonneg_left hsmall hX).trans hx.le
  · unfold r
    rw [ex, ← mul_assoc]
    exact lt_of_le_of_lt (by gcongr) hr
  · unfold s r
    rw [div_le_iff₀ hη, ex, ← mul_assoc q, ← mul_assoc d, ← mul_assoc (2 * P),
      ← add_mul, ← sq]
    exact le_trans (by gcongr) hs.le
  · rw [es, ← mul_assoc]
    exact le_trans (by gcongr) h36.le
  · rw [es, ← mul_assoc]
    exact le_trans (by gcongr) h50.le
  · have hq' := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsmall hD).trans hrest.le) (add_nonneg hα hβ)
    have hdl := one_le_mul_of_one_le_of_one_le hd hL
    have hu := mul_le_mul_of_nonneg_right hdl hα
    have hv := mul_le_mul_of_nonneg_right hdl hβ
    have hcross : 0 ≤ d * L ^ 3 * C * β * (α + β) := by positivity
    rw [es]
    unfold t
    rw [show 5 * d * L * (2 * B₀) * (α + β) = B₀ * (10 * d * L * (α + β)) by ring]
    apply mul_le_mul_of_nonneg_left _ hb.le
    unfold D at hq'
    linarith only [hq', hu, hv, hcross, hα, hβ]

end LatticeGauge.Multiscale
