/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapMem

/-!
# The linearising map in a closed invariant set, in the regime of its construction

In the regime of `linearizingMap_spec`, `linearizingMap C h B` lies in every closed set `S ∋ 0`
that `X ↦ C (B - h X)` maps into itself on the closed ball of the contraction
(`linearizingMap_mem_of_spec`), and likewise for `C = F - F′(0)`
(`linearizingMap_mem_of_spec_of_fderiv`).
-/

@[expose] public section

open Metric Filter Topology

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **The linearising map stays in a closed set invariant on the contraction ball**, in the regime
of `linearizingMap_spec` (`K = 8 M / ρ²`, `b = min (ρ / 8) (1 / (4 K η + 1))`, `‖B‖ < b`): if
`S ∋ 0` is closed and `C (B - h X) ∈ S` for `X ∈ S` with `‖X‖ ≤ 4 K b²` (then `‖B - h X‖ ≤ ρ / 4`),
then `linearizingMap C h B ∈ S`. -/
theorem linearizingMap_mem_of_spec (Q : E →L[ℂ] Y) (h : Y →L[ℂ] E) (hQh : ∀ w, Q (h w) = w)
    {C : E → Y} {ρ M η : ℝ} (hρ : 0 < ρ) (hC : AnalyticOnNhd ℂ C (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : E) ρ, ‖C z‖ ≤ M) (hC0 : C 0 = 0) (hC1 : fderiv ℂ C 0 = 0)
    (hη : ‖h‖ ≤ η) {B : E}
    (hB : B ∈ ball (0 : E) (min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1))))
    {S : Set Y} (hS : IsClosed S) (h0 : (0 : Y) ∈ S)
    (hinv : ∀ X ∈ S, ‖X‖ ≤ 4 * (8 * M / ρ ^ 2) *
        min (ρ / 8) (1 / (4 * (8 * M / ρ ^ 2) * η + 1)) ^ 2 → ‖B - h X‖ ≤ ρ / 4 →
      C (B - h X) ∈ S) :
    linearizingMap C h B ∈ S := by
  obtain ⟨-, hspec⟩ := linearizingMap_spec Q h hQh hρ hC hM hC0 hC1 hη
  obtain ⟨hfix, -, hDn, -, -⟩ := hspec B hB
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * M / ρ ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min (ρ / 8) (1 / (4 * K * η + 1)) := ⟨_, rfl⟩
  rw [← hK, ← hb] at hB hinv
  rw [← hK] at hDn
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hb0 : 0 < b := by rw [hb]; exact lt_min (by positivity) (by positivity)
  have hbρ : b ≤ ρ / 8 := by rw [hb]; exact min_le_left _ _
  have hbη : 4 * K * η * b ≤ 1 := by
    have h1 : b ≤ 1 / (4 * K * η + 1) := by rw [hb]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg (mul_nonneg hK0 hη0) hb0.le]
  have h2b : 2 * b ≤ ρ / 4 := by linarith
  have hrem : ∀ x y : E, ‖x‖ ≤ 2 * b → ‖y‖ ≤ 2 * b →
      ‖C x - C y‖ ≤ K * (2 * b) * ‖x - y‖ := fun x y hx hy ↦ by
    have := norm_sub_sub_fderiv_zero_le hρ hC hM h2b hx hy
    rwa [hC1, _root_.zero_apply, sub_zero, ← hK] at this
  have hCb : ∀ z : E, ‖z‖ ≤ 2 * b → ‖C z‖ ≤ 4 * K * b ^ 2 := fun z hz ↦ by
    have h1 := hrem z 0 hz (by rw [norm_zero]; positivity)
    rw [hC0, sub_zero, sub_zero] at h1
    calc ‖C z‖ ≤ K * (2 * b) * ‖z‖ := h1
      _ ≤ K * (2 * b) * (2 * b) := by gcongr
      _ = 4 * K * b ^ 2 := by ring
  have hκη : K * (2 * b) * η < 1 := by nlinarith
  have hβ : b + η * (4 * K * b ^ 2) ≤ 2 * b := by nlinarith
  have hBb : ‖B‖ < b := mem_ball_zero_iff.1 hB
  have hsub : ∀ X ∈ closedBall (0 : Y) (4 * K * b ^ 2), ‖B - h X‖ ≤ 2 * b := fun X hX ↦ by
    have hXn := mem_closedBall_zero_iff.1 hX
    have : ‖h X‖ ≤ η * (4 * K * b ^ 2) :=
      (h.le_opNorm X).trans (mul_le_mul hη hXn (norm_nonneg _) hη0)
    calc ‖B - h X‖ ≤ ‖B‖ + ‖h X‖ := norm_sub_le _ _
      _ ≤ 2 * b := by linarith
  have hDr : linearizingMap C h B ∈ closedBall (0 : Y) (4 * K * b ^ 2) := by
    rw [mem_closedBall_zero_iff]
    have hB2 : ‖B‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg B) hBb.le 2
    calc ‖linearizingMap C h B‖ ≤ 2 * K * ‖B‖ ^ 2 := hDn
      _ ≤ 2 * K * b ^ 2 := mul_le_mul_of_nonneg_left hB2 (by linarith)
      _ ≤ 4 * K * b ^ 2 := by nlinarith [sq_nonneg b]
  have hκ2 : 0 ≤ K * (2 * b) := mul_nonneg hK0 (by linarith)
  refine (linearizingMap_mem_of_contraction (C := C) (h := h) (B := B) (r := 4 * K * b ^ 2)
    (θ := K * (2 * b) * η) (by positivity) (mul_nonneg hκ2 hη0) hκη
    (fun X hX ↦ mem_closedBall_zero_iff.2 (hCb _ (hsub X hX))) (fun X hX X' hX' ↦ ?_)
    hDr hfix (hS.inter isClosed_closedBall) ⟨h0, mem_closedBall_self (by positivity)⟩
    (fun X hX ↦ ⟨hinv X hX.1 (mem_closedBall_zero_iff.1 hX.2) ((hsub X hX.2).trans h2b),
      mem_closedBall_zero_iff.2 (hCb _ (hsub X hX.2))⟩)).1
  have h1 := hrem _ _ (hsub X hX) (hsub X' hX')
  have e : B - h X - (B - h X') = h (X' - X) := by rw [map_sub]; abel
  rw [e] at h1
  have h2 : ‖h (X' - X)‖ ≤ η * ‖X - X'‖ := by
    rw [← norm_neg, ← map_neg, neg_sub]
    exact (h.le_opNorm _).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  calc ‖C (B - h X) - C (B - h X')‖ ≤ K * (2 * b) * ‖h (X' - X)‖ := h1
    _ ≤ K * (2 * b) * (η * ‖X - X'‖) := mul_le_mul_of_nonneg_left h2 hκ2
    _ = K * (2 * b) * η * ‖X - X'‖ := by ring

/-- **The linearising map of a constraint stays in a closed invariant set** (the regime of
`linearizingMap_spec_of_fderiv`, `C = F - F′(0)`, `K = 24 M / ρ²`): if `S ∋ 0` is closed and
`C (B - h X) ∈ S` for `X ∈ S` with `‖X‖ ≤ 4 K b²` and `‖B - h X‖ ≤ ρ / 4`, then
`linearizingMap C h B ∈ S` for `‖B‖ < b`. -/
theorem linearizingMap_mem_of_spec_of_fderiv (h : Y →L[ℂ] E) {F : E → Y} {ρ M η : ℝ}
    (hρ : 0 < ρ) (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M)
    (hF0 : F 0 = 0) (hFh : ∀ w, fderiv ℂ F 0 (h w) = w) (hη : ‖h‖ ≤ η) {B : E}
    (hB : B ∈ ball (0 : E) (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))))
    {S : Set Y} (hS : IsClosed S) (h0 : (0 : Y) ∈ S)
    (hinv : ∀ X ∈ S, ‖X‖ ≤ 4 * (24 * M / ρ ^ 2) *
        min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)) ^ 2 → ‖B - h X‖ ≤ ρ / 4 →
      F (B - h X) - fderiv ℂ F 0 (B - h X) ∈ S) :
    linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B ∈ S := by
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hPn : ‖fderiv ℂ F 0‖ ≤ 2 * M / ρ :=
    norm_fderiv_le_of_ball_zero hρ hF.differentiableOn hM (by rw [norm_zero]; positivity)
  have hCan : AnalyticOnNhd ℂ (fun z ↦ F z - fderiv ℂ F 0 z) (ball 0 ρ) := fun z hz ↦
    (hF z hz).sub ((fderiv ℂ F 0).analyticAt z)
  have hCM : ∀ z ∈ ball (0 : E) ρ, ‖F z - fderiv ℂ F 0 z‖ ≤ 3 * M := fun z hz ↦ by
    have h₁ : ‖fderiv ℂ F 0 z‖ ≤ 2 * M := by
      calc ‖fderiv ℂ F 0 z‖ ≤ ‖fderiv ℂ F 0‖ * ‖z‖ := (fderiv ℂ F 0).le_opNorm z
        _ ≤ 2 * M / ρ * ρ := mul_le_mul hPn (mem_ball_zero_iff.1 hz).le (norm_nonneg _)
            (by positivity)
        _ = 2 * M := by field_simp
    calc ‖F z - fderiv ℂ F 0 z‖ ≤ ‖F z‖ + ‖fderiv ℂ F 0 z‖ := norm_sub_le _ _
      _ ≤ 3 * M := by linarith [hM z hz]
  have hC0 : (fun z ↦ F z - fderiv ℂ F 0 z) 0 = 0 := by simp [hF0]
  have hC1 : fderiv ℂ (fun z ↦ F z - fderiv ℂ F 0 z) 0 = 0 := by
    rw [fderiv_fun_sub (hF 0 (mem_ball_self hρ)).differentiableAt
      (fderiv ℂ F 0).differentiableAt, (fderiv ℂ F 0).fderiv, sub_self]
  have e : 8 * (3 * M) / ρ ^ 2 = 24 * M / ρ ^ 2 := by ring
  refine linearizingMap_mem_of_spec (fderiv ℂ F 0) h hFh hρ hCan hCM hC0 hC1 hη
    (by rw [e]; exact hB) hS h0 fun X hX hXn hXB ↦ hinv X hX (by rw [← e]; exact hXn) hXB

/-- info:
'linearizingMap_mem_of_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearizingMap_mem_of_spec

/-- info:
'linearizingMap_mem_of_spec_of_fderiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearizingMap_mem_of_spec_of_fderiv
