/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Contraction

/-!
# A quantitative implicit function theorem

Let `K : X →L[ℂ] Y` be invertible with `‖K⁻¹‖ ≤ C_K`, and let `N : X → Y` be analytic on the ball
of radius `r₀` with `N 0 = 0` and the quadratic Lipschitz bound
`‖N x - N x'‖ ≤ C_N max ‖x‖ ‖x'‖ ‖x - x'‖` there. Then for every `v` with `‖v‖ < ε`,
`ε = min (r₀ / (4 C_K)) (1 / (4 C_K² (C_N + 1)))`, the equation `K x + N x = v` has a unique
solution `ξ v` in the closed ball of radius `2 C_K ε`; `ξ` is analytic on the ball of radius `ε`,
`‖ξ v‖ ≤ 2 C_K ‖v‖` and `‖ξ v - K⁻¹ v‖ ≤ 4 C_K³ C_N ‖v‖²`
(`exists_analyticOnNhd_solution_add`).

All constants are explicit in `C_K`, `C_N` and `r₀`: when these do not depend on a parameter
(the volume of a lattice), neither do the radius, the uniqueness ball and the bounds. The proof
is the contraction `x ↦ K⁻¹ (v - N x)` (`exists_analyticOnNhd_fixedPoint`).

**Stability in other norms** (`norm_sub_le_of_eq_inv_sub`): for solutions
`x_i = K⁻¹ (v_i - N x_i)` and additive maps `Φ`, `Ψ` (weights) with `‖Φ K⁻¹ z‖ ≤ C ‖Ψ z‖` and
`‖Ψ (N x₁ - N x₂)‖ ≤ s ‖Φ (x₁ - x₂)‖`, `C s ≤ 1 / 2`, one has
`‖Φ (x₁ - x₂)‖ ≤ 2 C ‖Ψ (v₁ - v₂)‖`: with exponential weights this is the decay of the solution
map.
-/

@[expose] public section

open Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- **The quantitative implicit function theorem.** -/
theorem exists_analyticOnNhd_solution_add (K : X →L[ℂ] Y) (Kinv : Y →L[ℂ] X)
    (hKK : ∀ y, K (Kinv y) = y) (hKK' : ∀ x, Kinv (K x) = x) {CK CN r₀ : ℝ} (hCK : 0 < CK)
    (hCN : 0 ≤ CN) (hr₀ : 0 < r₀) (hK : ‖Kinv‖ ≤ CK) {N : X → Y} (hN0 : N 0 = 0)
    (hNan : AnalyticOnNhd ℂ N (ball 0 r₀))
    (hNlip : ∀ x ∈ closedBall (0 : X) (r₀ / 2), ∀ x' ∈ closedBall (0 : X) (r₀ / 2),
      ‖N x - N x'‖ ≤ CN * max ‖x‖ ‖x'‖ * ‖x - x'‖) :
    ∃ ξ : Y → X, AnalyticOnNhd ℂ ξ (ball 0 (min (r₀ / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1))))) ∧
      ∀ v ∈ ball (0 : Y) (min (r₀ / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1)))),
        K (ξ v) + N (ξ v) = v ∧ ‖ξ v‖ ≤ 2 * CK * ‖v‖ ∧
        ‖ξ v - Kinv v‖ ≤ 4 * CK ^ 3 * CN * ‖v‖ ^ 2 ∧
        ∀ x ∈ closedBall (0 : X) (2 * CK * min (r₀ / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1)))),
          K x + N x = v → x = ξ v := by
  set ε := min (r₀ / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  set r := 2 * CK * ε with hr
  have hr0 : 0 ≤ r := by positivity
  have hrr₀ : r ≤ r₀ / 2 := by
    have : ε ≤ r₀ / (4 * CK) := min_le_left _ _
    calc r = 2 * CK * ε := rfl
      _ ≤ 2 * CK * (r₀ / (4 * CK)) := by gcongr
      _ = r₀ / 2 := by field_simp; ring
  have hCNr : CK * CN * r ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (4 * CK ^ 2 * (CN + 1)) := min_le_right _ _
    have h2 : CK * CN * r ≤ CK * (CN + 1) * r := by gcongr; linarith
    calc CK * CN * r ≤ CK * (CN + 1) * (2 * CK * ε) := h2
      _ ≤ CK * (CN + 1) * (2 * CK * (1 / (4 * CK ^ 2 * (CN + 1)))) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  set T : X × Y → X := fun p ↦ Kinv (p.2 - N p.1) with hT
  have hball : closedBall (0 : X) r ⊆ ball 0 r₀ :=
    closedBall_subset_ball (by linarith)
  have hTan : AnalyticOnNhd ℂ T (closedBall (0 : X) r ×ˢ ball (0 : Y) ε) := fun p hp ↦ by
    have hN : AnalyticAt ℂ (fun q : X × Y ↦ N q.1) p :=
      AnalyticAt.comp (g := N) (f := Prod.fst) (hNan _ (hball hp.1)) analyticAt_fst
    exact Kinv.analyticAt _ |>.comp (analyticAt_snd.sub hN)
  have hNb : ∀ x ∈ closedBall (0 : X) r, ‖N x‖ ≤ CN * r * ‖x‖ := fun x hx ↦ by
    have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 hx
    have h := hNlip x (closedBall_subset_closedBall hrr₀ hx) 0
      (mem_closedBall_self (by linarith))
    rw [hN0, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg _)] at h
    calc ‖N x‖ ≤ CN * ‖x‖ * ‖x‖ := h
      _ ≤ CN * r * ‖x‖ := by gcongr
  have hmaps : ∀ v ∈ ball (0 : Y) ε, ∀ x ∈ closedBall (0 : X) r, T (x, v) ∈ closedBall (0 : X) r :=
    fun v hv x hx ↦ by
      have hv' : ‖v‖ < ε := mem_ball_zero_iff.1 hv
      have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 hx
      rw [mem_closedBall_zero_iff]
      calc ‖T (x, v)‖ ≤ CK * ‖v - N x‖ := (Kinv.le_opNorm _).trans (by gcongr)
        _ ≤ CK * (‖v‖ + CN * r * ‖x‖) := by
            gcongr
            exact (norm_sub_le _ _).trans (by gcongr; exact hNb x hx)
        _ ≤ CK * ε + CK * CN * r * r := by
            have : CK * (CN * r * ‖x‖) ≤ CK * CN * r * r := by
              calc CK * (CN * r * ‖x‖) = CK * CN * r * ‖x‖ := by ring
                _ ≤ CK * CN * r * r := by gcongr
            nlinarith
        _ ≤ r / 2 + r / 2 := by
            gcongr
            · rw [hr]; linarith
            · calc CK * CN * r * r ≤ 1 / 2 * r := by gcongr
                _ = r / 2 := by ring
        _ = r := by ring
  have hlip : ∀ v ∈ ball (0 : Y) ε, ∀ x ∈ closedBall (0 : X) r, ∀ x' ∈ closedBall (0 : X) r,
      ‖T (x, v) - T (x', v)‖ ≤ 1 / 2 * ‖x - x'‖ := fun v _ x hx x' hx' ↦ by
    have hx₁ : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 hx
    have hx₂ : ‖x'‖ ≤ r := mem_closedBall_zero_iff.1 hx'
    have hN := hNlip x (closedBall_subset_closedBall hrr₀ hx) x'
      (closedBall_subset_closedBall hrr₀ hx')
    have hd : T (x, v) - T (x', v) = Kinv (N x' - N x) := by
      simp only [hT, ← map_sub]
      congr 1
      abel
    rw [hd]
    calc ‖Kinv (N x' - N x)‖ ≤ CK * ‖N x - N x'‖ := by
          rw [norm_sub_rev]
          exact (Kinv.le_opNorm _).trans (by gcongr)
      _ ≤ CK * (CN * r * ‖x - x'‖) := by
          gcongr
          refine hN.trans ?_
          gcongr
          exact max_le hx₁ hx₂
      _ = CK * CN * r * ‖x - x'‖ := by ring
      _ ≤ 1 / 2 * ‖x - x'‖ := by gcongr
  obtain ⟨ξ, hξ, hξan, hξb⟩ := exists_analyticOnNhd_fixedPoint isOpen_ball hr0 (by norm_num)
    (by norm_num) hTan hmaps hlip
  have hfix_iff (v x : _) : T (x, v) = x ↔ K x + N x = v := by
    constructor
    · intro h
      have hk := congrArg K h
      simp only [hT, hKK] at hk
      rw [← hk, sub_add_cancel]
    · intro h
      simp only [hT]
      rw [← h, add_sub_cancel_right, hKK']
  have hbound (v) (hv : v ∈ ball (0 : Y) ε) : ‖ξ v‖ ≤ 2 * CK * ‖v‖ := by
    have hT0 : ‖T (0, v)‖ ≤ CK * ‖v‖ := by
      simp only [hT, hN0, sub_zero]
      exact (Kinv.le_opNorm _).trans (by gcongr)
    calc ‖ξ v‖ ≤ ‖T (0, v)‖ / (1 - 1 / 2) := (hξb v hv).2
      _ ≤ CK * ‖v‖ / (1 - 1 / 2) := by gcongr
      _ = 2 * CK * ‖v‖ := by ring
  refine ⟨ξ, hξan, fun v hv ↦ ⟨(hfix_iff v (ξ v)).1 (hξ v hv).2.1, hbound v hv, ?_,
    fun x hx hxv ↦ (hξ v hv).2.2 x hx ((hfix_iff v x).2 hxv)⟩⟩
  have hfix : Kinv (v - N (ξ v)) = ξ v := (hξ v hv).2.1
  have hd : ξ v - Kinv v = -Kinv (N (ξ v)) := by
    conv_lhs => rw [← hfix]
    rw [map_sub]
    abel
  have hN := hNlip (ξ v) (closedBall_subset_closedBall hrr₀ (hξ v hv).1) 0
    (mem_closedBall_self (by linarith))
  rw [hN0, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg _)] at hN
  have hb := hbound v hv
  rw [hd, norm_neg]
  calc ‖Kinv (N (ξ v))‖ ≤ CK * ‖N (ξ v)‖ := (Kinv.le_opNorm _).trans (by gcongr)
    _ ≤ CK * (CN * ‖ξ v‖ * ‖ξ v‖) := by gcongr
    _ ≤ CK * (CN * (2 * CK * ‖v‖) * (2 * CK * ‖v‖)) := by gcongr
    _ = 4 * CK ^ 3 * CN * ‖v‖ ^ 2 := by ring

/-- **Stability of the solutions in weighted norms**: if `x₁ = K⁻¹ (v₁ - N x₁)`,
`x₂ = K⁻¹ (v₂ - N x₂)`, `‖Φ (K⁻¹ z)‖ ≤ C ‖Ψ z‖` and `‖Ψ (N x₁ - N x₂)‖ ≤ s ‖Φ (x₁ - x₂)‖` with
`C s ≤ 1 / 2`, then `‖Φ (x₁ - x₂)‖ ≤ 2 C ‖Ψ (v₁ - v₂)‖`. -/
theorem norm_sub_le_of_eq_inv_sub {X Y X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y]
    [SeminormedAddCommGroup X'] [SeminormedAddCommGroup Y'] {Kinv : Y →+ X} {N : X → Y}
    {Φ : X →+ X'} {Ψ : Y →+ Y'} {x₁ x₂ : X} {v₁ v₂ : Y} (h₁ : x₁ = Kinv (v₁ - N x₁))
    (h₂ : x₂ = Kinv (v₂ - N x₂)) {C s : ℝ} (hC : 0 ≤ C) (hK : ∀ z, ‖Φ (Kinv z)‖ ≤ C * ‖Ψ z‖)
    (hN : ‖Ψ (N x₁ - N x₂)‖ ≤ s * ‖Φ (x₁ - x₂)‖) (hs : C * s ≤ 1 / 2) :
    ‖Φ (x₁ - x₂)‖ ≤ 2 * C * ‖Ψ (v₁ - v₂)‖ := by
  have hd : x₁ - x₂ = Kinv ((v₁ - v₂) - (N x₁ - N x₂)) := by
    calc x₁ - x₂ = Kinv (v₁ - N x₁) - Kinv (v₂ - N x₂) := by rw [← h₁, ← h₂]
      _ = _ := by
        rw [← map_sub]
        congr 1
        abel
  have h₃ : ‖Φ (x₁ - x₂)‖ ≤ C * ‖Ψ (v₁ - v₂) - Ψ (N x₁ - N x₂)‖ := by
    calc ‖Φ (x₁ - x₂)‖ = ‖Φ (Kinv ((v₁ - v₂) - (N x₁ - N x₂)))‖ := by rw [hd]
      _ ≤ C * ‖Ψ ((v₁ - v₂) - (N x₁ - N x₂))‖ := hK _
      _ = _ := by rw [map_sub]
  have h₄ := mul_le_mul_of_nonneg_left (norm_sub_le (Ψ (v₁ - v₂)) (Ψ (N x₁ - N x₂))) hC
  have h₅ := mul_le_mul_of_nonneg_left hN hC
  have hm := norm_nonneg (Φ (x₁ - x₂))
  nlinarith [mul_le_mul_of_nonneg_right hs hm]
