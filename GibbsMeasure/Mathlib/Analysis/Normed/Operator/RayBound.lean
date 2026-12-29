/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# A linear map bounded along a ray by a map it approximates to second order

* `ContinuousLinearMap.norm_apply_le_of_norm_le_of_norm_sub_le_sq`.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- If `‖f (t x)‖ ≤ C (t s)` and `‖f (t x) − T (t x)‖ ≤ K (t s)²` for `0 < t ≤ t₀`, then
`‖T x‖ ≤ C s`. -/
theorem norm_apply_le_of_norm_le_of_norm_sub_le_sq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (f : E → F) (x : E) {C K s t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖f ((t : 𝕜) • x)‖ ≤ C * (t * s) ∧
      ‖f ((t : 𝕜) • x) - T ((t : 𝕜) • x)‖ ≤ K * (t * s) ^ 2) :
    ‖T x‖ ≤ C * s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hden : 0 < |K| * s ^ 2 + 1 := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min t₀ (ε / (|K| * s ^ 2 + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ lt_min ht₀ (div_pos hε hden)
  have htt₀ : t ≤ t₀ := ht ▸ min_le_left _ _
  have htε : t ≤ ε / (|K| * s ^ 2 + 1) := ht ▸ min_le_right _ _
  have hT : ‖T ((t : 𝕜) • x)‖ = t * ‖T x‖ := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos ht0]
  have hle : t * ‖T x‖ ≤ t * (C * s + K * t * s ^ 2) := by
    rw [← hT]
    refine (norm_le_norm_add_norm_sub (f ((t : 𝕜) • x)) _).trans ?_
    refine (add_le_add (h t ht0 htt₀).1 (h t ht0 htt₀).2).trans_eq ?_
    ring
  have hle' := le_of_mul_le_mul_left hle ht0
  have h1 : K * t * s ^ 2 ≤ |K| * s ^ 2 * t := by
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self K)) (mul_nonneg ht0.le (sq_nonneg s))]
  have h2 : |K| * s ^ 2 * t ≤ |K| * s ^ 2 * (ε / (|K| * s ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left htε (by positivity)
  have h3 : |K| * s ^ 2 * (ε / (|K| * s ^ 2 + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  linarith

end ContinuousLinearMap

/-- info:
'ContinuousLinearMap.norm_apply_le_of_norm_le_of_norm_sub_le_sq' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.norm_apply_le_of_norm_le_of_norm_sub_le_sq
