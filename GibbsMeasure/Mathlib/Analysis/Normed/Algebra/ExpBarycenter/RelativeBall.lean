/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Relative

/-!
# The two-background mean-log equation on balls

The local solution of `∑ j, log (exp (X j) * exp ζ * exp (-Y j)) = 0` for a fixed nonempty
finite family (`NormedSpace.exists_analyticAt_sum_localLog_exp_mul_exp_neg_eq_zero`), read on
balls: a radius `ρ` below which two solutions coincide and, for every tolerance `r`, a radius
`δ ≤ ρ` of the data below which a solution `ζ` exists, with `‖ζ‖ < r` and logarithms below `r`.

* `NormedSpace.exists_ball_sum_localLog_exp_mul_exp_neg_eq_zero`.
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {𝕂 A κ : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [Fintype κ] [Nonempty κ]

variable (𝕂 A κ) in
/-- **The two-background mean-log equation on balls.** There is `ρ > 0` such that for every
`r > 0` there is `δ ∈ (0, ρ]`: for data `X`, `Y` below `δ` the equation
`∑ j, log (exp (X j) * exp ζ * exp (-Y j)) = 0` has a solution `ζ` below `r` whose logarithms are
below `r` and inverse to `exp`, and two solutions below `ρ` are equal. -/
theorem exists_ball_sum_localLog_exp_mul_exp_neg_eq_zero :
    ∃ ρ > 0, ∀ r > 0, ∃ δ > 0, δ ≤ ρ ∧ ∀ X Y : κ → A, (∀ j, ‖X j‖ < δ) → (∀ j, ‖Y j‖ < δ) →
      (∃ ζ : A, ‖ζ‖ < r ∧ ∑ j, localLog 𝕂 A (exp (X j) * exp ζ * exp (-Y j)) = 0 ∧
        ∀ j, ‖localLog 𝕂 A (exp (X j) * exp ζ * exp (-Y j))‖ < r ∧
          exp (localLog 𝕂 A (exp (X j) * exp ζ * exp (-Y j))) =
            exp (X j) * exp ζ * exp (-Y j)) ∧
      ∀ ζ₁ ζ₂ : A, ‖ζ₁‖ < ρ → ‖ζ₂‖ < ρ →
        ∑ j, localLog 𝕂 A (exp (X j) * exp ζ₁ * exp (-Y j)) = 0 →
        ∑ j, localLog 𝕂 A (exp (X j) * exp ζ₂ * exp (-Y j)) = 0 → ζ₁ = ζ₂ := by
  obtain ⟨ψ, hψ0, hψa, hsol, huniq⟩ :=
    exists_analyticAt_sum_localLog_exp_mul_exp_neg_eq_zero (𝕂 := 𝕂) (A := A) (κ := κ)
  obtain ⟨han, h0, -, -, hright⟩ := localLog_spec 𝕂 A
  have hc : (Fintype.card κ : 𝕂)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  obtain ⟨ρ, hρ, hρu⟩ := Metric.eventually_nhds_iff.1 huniq
  have hball : ∀ {δ : ℝ}, 0 < δ → ∀ X Y : κ → A, (∀ j, ‖X j‖ < δ) → (∀ j, ‖Y j‖ < δ) →
      ‖((X, Y) : (κ → A) × (κ → A))‖ < δ := fun hδ X Y hX hY ↦ by
    rw [Prod.norm_mk]
    exact max_lt ((pi_norm_lt_iff hδ).2 hX) ((pi_norm_lt_iff hδ).2 hY)
  have huq : ∀ p : (κ → A) × (κ → A), ‖p‖ < ρ → ∀ ζ : A, ‖ζ‖ < ρ →
      ∑ j, localLog 𝕂 A (exp (p.1 j) * exp ζ * exp (-p.2 j)) = 0 → ψ p = ζ := by
    intro p hp ζ hζ h
    have hd : dist (p, ζ) ((0 : (κ → A) × (κ → A)), (0 : A)) < ρ := by
      rw [Prod.mk_zero_zero, dist_zero_right, Prod.norm_mk]
      exact max_lt hp hζ
    have key := hρu hd
    dsimp only at key
    exact key.1 (by rw [h, smul_zero])
  have hψc : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ0] using hψa.continuousAt.tendsto
  have he : ∀ {f : (κ → A) × (κ → A) → A}, Tendsto f (𝓝 0) (𝓝 0) →
      Tendsto (fun p ↦ exp (f p)) (𝓝 0) (𝓝 1) := fun hf ↦ by
    simpa only [Function.comp_def, exp_zero] using
      (exp_analytic (𝕂 := 𝕂) (0 : A)).continuousAt.tendsto.comp hf
  have hG (j : κ) : Tendsto (fun p : (κ → A) × (κ → A) ↦
      exp (p.1 j) * exp (ψ p) * exp (-p.2 j)) (𝓝 0) (𝓝 1) := by
    have h₁ : Tendsto (fun p : (κ → A) × (κ → A) ↦ p.1 j) (𝓝 0) (𝓝 0) :=
      ((continuous_apply j).comp continuous_fst).tendsto' 0 0 rfl
    have h₂ : Tendsto (fun p : (κ → A) × (κ → A) ↦ -p.2 j) (𝓝 0) (𝓝 0) :=
      ((continuous_apply j).comp continuous_snd).neg.tendsto' 0 0 (by simp)
    simpa only [mul_one] using ((he h₁).mul (he hψc)).mul (he h₂)
  refine ⟨ρ, hρ, fun r hr ↦ ?_⟩
  have hW (j : κ) : Tendsto (fun p : (κ → A) × (κ → A) ↦
      localLog 𝕂 A (exp (p.1 j) * exp (ψ p) * exp (-p.2 j))) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, h0] using han.continuousAt.tendsto.comp (hG j)
  have hr0 : ‖(0 : A)‖ < r := by rw [norm_zero]; exact hr
  have ev : ∀ᶠ p : (κ → A) × (κ → A) in 𝓝 0, ‖ψ p‖ < r ∧
      (∀ j, ‖localLog 𝕂 A (exp (p.1 j) * exp (ψ p) * exp (-p.2 j))‖ < r) ∧
      (∀ j, exp (localLog 𝕂 A (exp (p.1 j) * exp (ψ p) * exp (-p.2 j))) =
        exp (p.1 j) * exp (ψ p) * exp (-p.2 j)) ∧
      (Fintype.card κ : 𝕂)⁻¹ • ∑ j, localLog 𝕂 A (exp (p.1 j) * exp (ψ p) * exp (-p.2 j)) =
        0 :=
    (hψc.norm.eventually (gt_mem_nhds hr0)).and
      ((eventually_all.2 fun j ↦ (hW j).norm.eventually (gt_mem_nhds hr0)).and
        ((eventually_all.2 fun j ↦ (hG j).eventually hright).and hsol))
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨min ε ρ, lt_min hε hρ, min_le_right _ _, fun X Y hX hY ↦ ?_⟩
  have hp := hball (lt_min hε hρ) X Y hX hY
  have hd : dist ((X, Y) : (κ → A) × (κ → A)) 0 < ε := by
    rw [dist_zero_right]
    exact hp.trans_le (min_le_left _ _)
  have hpρ : ‖((X, Y) : (κ → A) × (κ → A))‖ < ρ := hp.trans_le (min_le_right _ _)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hεP hd
  refine ⟨⟨ψ (X, Y), h₁, (smul_eq_zero.1 h₄).resolve_left hc, fun j ↦ ⟨h₂ j, h₃ j⟩⟩,
    fun ζ₁ ζ₂ hζ₁ hζ₂ e₁ e₂ ↦ ?_⟩
  exact (huq (X, Y) hpρ ζ₁ hζ₁ e₁).symm.trans (huq (X, Y) hpρ ζ₂ hζ₂ e₂)

end NormedSpace

/-- info:
'NormedSpace.exists_ball_sum_localLog_exp_mul_exp_neg_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_ball_sum_localLog_exp_mul_exp_neg_eq_zero
