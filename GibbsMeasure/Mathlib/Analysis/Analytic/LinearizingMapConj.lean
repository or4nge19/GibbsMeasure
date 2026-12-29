/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMap
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# The linearising map of an equivariant constraint is equivariant

T. Bałaban, CMP 102 (1985) 277, (49)–(55) (C.md:23–75) on `𝔤^c`: when the constraint `F` and the
right inverse `h` commute with real structures `σ_E`, `σ_Y` (real-linear isometries: the adjoint
of complex fields, whose fixed points are the configurations with values in `𝔤`), so does the
linearising map `D = linearizingMap (F - F′(0)) h`: `D(σ_E B) = σ_Y D(B)` on the ball of
`linearizingMap_spec_of_fderiv`. `σ_Y D(B)` solves the equation of `σ_E B` in the uniqueness
ball, `F′(0)` commuting with the real structures (the real derivatives of `F ∘ σ_E` and
`σ_Y ∘ F` at `0` agree). For the adjoint of fields this is "`D(A′)` takes values in `𝔤` on
configurations with values in `𝔤`".

## Main statements

* `fderiv_apply_conj_of_eventually`: `F′(0) (σ_E v) = σ_Y (F′(0) v)` when `F ∘ σ_E = σ_Y ∘ F`
  near `0`.
* `linearizingMap_conj_of_fderiv`: `D(σ_E B) = σ_Y D(B)` for `‖B‖ < b`.
-/

@[expose] public section

open Filter Topology Metric

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- **The derivative at `0` of an equivariant map is equivariant**: if `F (σ_E z) = σ_Y (F z)`
near `0` for real-linear `σ_E`, `σ_Y` and `F` is differentiable at `0`, then
`F′(0) (σ_E v) = σ_Y (F′(0) v)`. -/
theorem fderiv_apply_conj_of_eventually {F : E → Y} (σE : E →L[ℝ] E) (σY : Y →L[ℝ] Y)
    (hF : DifferentiableAt ℂ F 0) (hloc : ∀ᶠ z in 𝓝 (0 : E), F (σE z) = σY (F z)) (v : E) :
    fderiv ℂ F 0 (σE v) = σY (fderiv ℂ F 0 v) := by
  have hF₁ : HasFDerivAt (𝕜 := ℝ) F ((fderiv ℂ F 0).restrictScalars ℝ) (σE 0) := by
    rw [map_zero]
    exact hF.hasFDerivAt.restrictScalars ℝ
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun z ↦ F (σE z))
      (((fderiv ℂ F 0).restrictScalars ℝ).comp σE) 0 :=
    hF₁.comp 0 σE.hasFDerivAt
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun z ↦ σY (F z))
      (σY.comp ((fderiv ℂ F 0).restrictScalars ℝ)) 0 :=
    σY.hasFDerivAt.comp 0 (hF.hasFDerivAt.restrictScalars ℝ)
  have h := congrArg (fun T : E →L[ℝ] Y ↦ T v) (h1.unique (h2.congr_of_eventuallyEq hloc))
  simpa using h

variable [CompleteSpace Y]

/-- **The linearising map commutes with real structures** (CMP 102b (49)–(55) on `𝔤^c`): under
the hypotheses of `linearizingMap_spec_of_fderiv` (`F` analytic and bounded by `M` on the ball of
radius `ρ`, `F 0 = 0`, `F′(0) h = 1`, `‖h‖ ≤ η`), if real-linear isometries `σ_E`, `σ_Y` satisfy
`F (σ_E z) = σ_Y (F z)` on the ball and `h (σ_Y w) = σ_E (h w)`, then
`D(σ_E B) = σ_Y D(B)` for `D = linearizingMap (F - F′(0)) h` and every `‖B‖ < b`,
`b = min (ρ / 8) (1 / (4 K η + 1))`, `K = 24 M / ρ²`. -/
theorem linearizingMap_conj_of_fderiv (h : Y →L[ℂ] E) {F : E → Y} {ρ M η : ℝ}
    (hρ : 0 < ρ) (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M)
    (hF0 : F 0 = 0) (hFh : ∀ w, fderiv ℂ F 0 (h w) = w) (hη : ‖h‖ ≤ η)
    (σE : E →L[ℝ] E) (σY : Y →L[ℝ] Y) (hσE : ∀ x, ‖σE x‖ = ‖x‖) (hσY : ∀ y, ‖σY y‖ = ‖y‖)
    (hFσ : ∀ z ∈ ball (0 : E) ρ, F (σE z) = σY (F z)) (hhσ : ∀ w, h (σY w) = σE (h w))
    {B : E} (hB : B ∈ ball (0 : E) (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))) :
    linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h (σE B) =
      σY (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B) := by
  obtain ⟨-, hD⟩ := linearizingMap_spec_of_fderiv h hρ hF hM hF0 hFh hη
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  set K := 24 * M / ρ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set b := min (ρ / 8) (1 / (4 * K * η + 1)) with hb
  have hbρ : b ≤ ρ / 8 := min_le_left _ _
  have hBb : ‖B‖ < b := mem_ball_zero_iff.1 hB
  have hbη : 4 * K * η * b ≤ 1 := by
    have h1 : b ≤ 1 / (4 * K * η + 1) := min_le_right _ _
    have hb0 : 0 ≤ b := (norm_nonneg B).trans hBb.le
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg (mul_nonneg hK0 hη0) hb0]
  have hσB : σE B ∈ ball (0 : E) b := by rw [mem_ball_zero_iff, hσE]; exact hBb
  obtain ⟨heq, hbd, -⟩ := hD B hB
  obtain ⟨-, -, huniq⟩ := hD (σE B) hσB
  set X := linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B with hX
  -- the equivariance of `F′(0)`
  have hP (v : E) : fderiv ℂ F 0 (σE v) = σY (fderiv ℂ F 0 v) :=
    fderiv_apply_conj_of_eventually σE σY (hF 0 (mem_ball_self hρ)).differentiableAt
      (Filter.mem_of_superset (ball_mem_nhds 0 hρ) fun z hz ↦ hFσ z hz) v
  -- `B - h X` stays in the ball of `F`
  have hBX : B - h X ∈ ball (0 : E) ρ := by
    rw [mem_ball_zero_iff]
    have h1 : ‖h X‖ ≤ η * ‖X‖ := h.le_of_opNorm_le hη X
    have h2 : η * ‖X‖ ≤ η * (2 * K * ‖B‖ ^ 2) := mul_le_mul_of_nonneg_left hbd hη0
    have h3 : η * (2 * K * ‖B‖ ^ 2) ≤ ‖B‖ / 2 := by
      have hB0 := norm_nonneg B
      have h4 : ‖B‖ ^ 2 ≤ b * ‖B‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hBb.le hB0
      nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hη0 hK0)]
    calc ‖B - h X‖ ≤ ‖B‖ + ‖h X‖ := norm_sub_le _ _
      _ < ρ := by linarith
  refine (huniq (σY X) ?_ ?_).symm
  · rw [mem_closedBall_zero_iff, hσY]
    have hB0 := norm_nonneg B
    calc ‖X‖ ≤ 2 * K * ‖B‖ ^ 2 := hbd
      _ ≤ 2 * K * b ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hBb.le 2) (by positivity)
      _ ≤ 4 * K * b ^ 2 := by nlinarith [sq_nonneg b]
  · rw [hhσ, ← map_sub, hFσ _ hBX, heq, hP]
