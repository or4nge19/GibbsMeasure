/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# Lipschitz bounds of analytic maps that vanish to second order

Let `Φ : S × V → G` be complex analytic for `‖s‖, ‖v‖ < ρ`, with
`‖Φ (s, v)‖ ≤ C (b + ‖v‖) ‖v‖` there. The Cauchy estimate `norm_sub_le_of_ball_zero` on the ball
rescaled by `ρ / 2` in `s` and by `2 τ`, `τ = b + ‖v‖ + ‖v'‖`, in `v` gives

  `‖Φ (s, v) - Φ (s', v')‖ ≤ 6 C (4 τ² / ρ ‖s - s'‖ + τ ‖v - v'‖)`

(`norm_sub_le_of_norm_le_add_mul_norm`): the Lipschitz constant is quadratic in the size of the
data in the `s`-direction and linear in the `v`-direction. No dimension enters.
-/

@[expose] public section

open Metric

variable {S V G : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **Lipschitz bound of a map vanishing to second order**: if `Φ` is analytic and
`‖Φ (s, v)‖ ≤ C (b + ‖v‖) ‖v‖` for `‖s‖, ‖v‖ < ρ`, then for `‖s‖, ‖s'‖ ≤ ρ / 4` and
`τ = b + ‖v‖ + ‖v'‖ ≤ ρ / 2`, `‖Φ (s, v) - Φ (s', v')‖ ≤ 6 C (4 τ² / ρ ‖s - s'‖ + τ ‖v - v'‖)`. -/
theorem norm_sub_le_of_norm_le_add_mul_norm {Φ : S × V → G} {ρ C b : ℝ} (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hΦ : ∀ (s : S) (v : V), ‖s‖ < ρ → ‖v‖ < ρ → AnalyticAt ℂ Φ (s, v))
    (hM : ∀ (s : S) (v : V), ‖s‖ < ρ → ‖v‖ < ρ → ‖Φ (s, v)‖ ≤ C * ((b + ‖v‖) * ‖v‖))
    {s s' : S} {v v' : V} (hs : ‖s‖ ≤ ρ / 4) (hs' : ‖s'‖ ≤ ρ / 4)
    (hτ : b + ‖v‖ + ‖v'‖ ≤ ρ / 2) :
    ‖Φ (s, v) - Φ (s', v')‖ ≤
      6 * C * (4 * (b + ‖v‖ + ‖v'‖) ^ 2 / ρ * ‖s - s'‖ + (b + ‖v‖ + ‖v'‖) * ‖v - v'‖) := by
  have hnS (r : ℝ) (x : S) (hr : 0 ≤ r) : ‖(r : ℂ) • x‖ = r * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hnV (r : ℝ) (x : V) (hr : 0 ≤ r) : ‖(r : ℂ) • x‖ = r * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hv0 := norm_nonneg v
  have hv0' := norm_nonneg v'
  obtain ⟨τ, hτe⟩ : ∃ τ, b + ‖v‖ + ‖v'‖ = τ := ⟨_, rfl⟩
  rw [hτe] at hτ ⊢
  rcases (show (0 : ℝ) ≤ τ by rw [← hτe]; positivity).eq_or_lt with h0 | hτ0
  · have hv : v = 0 := norm_eq_zero.1 (by linarith)
    have hv' : v' = 0 := norm_eq_zero.1 (by linarith)
    have hz (x : S) (hx : ‖x‖ ≤ ρ / 4) : Φ (x, 0) = 0 := by
      refine norm_le_zero_iff.1 ((hM x 0 (by linarith) (by rw [norm_zero]; exact hρ)).trans ?_)
      rw [norm_zero, mul_zero, mul_zero]
    rw [hv, hv', hz s hs, hz s' hs', sub_zero, norm_zero, ← h0]
    simp
  · have hball (z : S × V) (hz : ‖z‖ < 1) : ‖((ρ / 2 : ℝ) : ℂ) • z.1‖ < ρ ∧
        ‖((2 * τ : ℝ) : ℂ) • z.2‖ ≤ 2 * τ ∧ ‖((2 * τ : ℝ) : ℂ) • z.2‖ < ρ := by
      have h1 : ‖z.1‖ < 1 := (norm_fst_le z).trans_lt hz
      have h2 : ‖z.2‖ < 1 := (norm_snd_le z).trans_lt hz
      rw [hnS _ _ (by positivity), hnV _ _ (by positivity)]
      have h3 : 2 * τ * ‖z.2‖ < 2 * τ := mul_lt_of_lt_one_right (by positivity) h2
      refine ⟨?_, h3.le, by linarith⟩
      calc ρ / 2 * ‖z.1‖ ≤ ρ / 2 * 1 := mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ < ρ := by linarith
    have hF : AnalyticOnNhd ℂ (fun z : S × V ↦ Φ (((ρ / 2 : ℝ) : ℂ) • z.1,
        ((2 * τ : ℝ) : ℂ) • z.2)) (ball 0 1) := fun z hz ↦ by
      obtain ⟨h1, -, h3⟩ := hball z (mem_ball_zero_iff.1 hz)
      have hlin : AnalyticAt ℂ (fun z : S × V ↦ (((ρ / 2 : ℝ) : ℂ) • z.1,
          ((2 * τ : ℝ) : ℂ) • z.2)) z :=
        ((((ρ / 2 : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ S V).prod
          (((2 * τ : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ S V)).analyticAt z
      exact (hΦ _ _ h1 h3).comp_of_eq hlin rfl
    have hbτ : b ≤ τ := by rw [← hτe]; linarith
    have hFM : ∀ z ∈ ball (0 : S × V) 1, ‖Φ (((ρ / 2 : ℝ) : ℂ) • z.1,
        ((2 * τ : ℝ) : ℂ) • z.2)‖ ≤ 6 * C * τ ^ 2 := fun z hz ↦ by
      obtain ⟨h1, h2, h3⟩ := hball z (mem_ball_zero_iff.1 hz)
      have hp := mul_le_mul (add_le_add hbτ h2) h2 (norm_nonneg _) (by positivity)
      exact (hM _ _ h1 h3).trans ((mul_le_mul_of_nonneg_left hp hC).trans (le_of_eq (by ring)))
    have hr₁ : (ρ / 2 : ℝ) ≠ 0 := by positivity
    have hr₂ : (2 * τ : ℝ) ≠ 0 := by positivity
    have e₁ (x : S) : ((ρ / 2 : ℝ) : ℂ) • (((ρ / 2)⁻¹ : ℝ) : ℂ) • x = x := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr₁, Complex.ofReal_one, one_smul]
    have e₂ (x : V) : ((2 * τ : ℝ) : ℂ) • (((2 * τ)⁻¹ : ℝ) : ℂ) • x = x := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr₂, Complex.ofReal_one, one_smul]
    have hnx (x : S) (y : V) (hx : ‖x‖ ≤ ρ / 4) (hy : ‖y‖ ≤ τ) :
        ‖((((ρ / 2)⁻¹ : ℝ) : ℂ) • x, (((2 * τ)⁻¹ : ℝ) : ℂ) • y)‖ ≤ 1 / 2 := by
      rw [Prod.norm_mk, hnS _ _ (by positivity), hnV _ _ (by positivity)]
      refine max_le ?_ ?_
      · calc (ρ / 2)⁻¹ * ‖x‖ ≤ (ρ / 2)⁻¹ * (ρ / 4) := by gcongr
          _ = 1 / 2 := by field_simp; ring
      · calc (2 * τ)⁻¹ * ‖y‖ ≤ (2 * τ)⁻¹ * τ := by gcongr
          _ = 1 / 2 := by field_simp
    have key := norm_sub_le_of_ball_zero one_pos hF hFM
      (hnx s v hs (by rw [← hτe]; linarith)) (hnx s' v' hs' (by rw [← hτe]; linarith))
    dsimp only at key
    rw [e₁, e₂, e₁, e₂, Prod.mk_sub_mk, ← smul_sub, ← smul_sub] at key
    have hxy : ‖((((ρ / 2)⁻¹ : ℝ) : ℂ) • (s - s'), (((2 * τ)⁻¹ : ℝ) : ℂ) • (v - v'))‖ ≤
        (ρ / 2)⁻¹ * ‖s - s'‖ + (2 * τ)⁻¹ * ‖v - v'‖ := by
      rw [Prod.norm_mk, hnS _ _ (by positivity), hnV _ _ (by positivity)]
      exact max_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (by positivity))
    have hK : 0 ≤ 2 * (6 * C * τ ^ 2) / 1 :=
      div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by norm_num) hC)
        (sq_nonneg τ))) zero_le_one
    have hρ0 := hρ.ne'
    have hτ0' := hτ0.ne'
    refine key.trans ((mul_le_mul_of_nonneg_left hxy hK).trans (le_of_eq ?_))
    field_simp
    ring

/-- info:
'norm_sub_le_of_norm_le_add_mul_norm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_of_norm_le_add_mul_norm
