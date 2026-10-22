/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange

/-!
# The linearising change of variables for a perturbed linear part

The linearising change of variables (`exists_linearizingChange`) needs a right inverse of the
linear part. At a nonzero base point the linear part `P = F′(0)` of a constraint `F` is a
perturbation of a linear map `Q` with a known right inverse `h` (`Q h = 1`); if
`‖P - Q‖ ‖h‖ ≤ 1/2`, then `h′ = h (P h)⁻¹` is a right inverse of `P` with `‖h′‖ ≤ 2 ‖h‖`, the
inverse being the Neumann series of `1 - P h = (Q - P) h`
(`exists_rightInverse_of_norm_sub_mul_le`).

**Theorem** (`exists_linearizingChange_of_near`). For `F` analytic on the ball of radius `ρ`,
`‖F‖ ≤ M` there, `F 0 = 0`, and `‖F′(0) - Q‖ η ≤ 1/2` with `‖h‖ ≤ η`, there are a right inverse
`h′` of `P = F′(0)` with `‖h′‖ ≤ 2 η` and `D` analytic on the ball of radius
`min (ρ / 8) (1 / (8 K η + 1))`, `K = 24 M / ρ²`, with `F (B - h′ D(B)) = P B` and
`‖D(B)‖ ≤ 2 K ‖B‖²`: the remainder `C = F - P` has `C 0 = 0`, `C′(0) = 0` and `‖C‖ ≤ 3 M` (Cauchy:
`‖P‖ ≤ 2 M / ρ`), and `exists_linearizingChange` applies. The constants do not depend on the
dimension.
-/

@[expose] public section

open Metric

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **A right inverse survives a small perturbation**: if `Q h = 1`, `‖h‖ ≤ η` and
`‖P - Q‖ η ≤ 1/2`, then `P` has a right inverse `h′ = h (P h)⁻¹` with `‖h′‖ ≤ 2 η`. -/
theorem exists_rightInverse_of_norm_sub_mul_le (Q P : E →L[ℂ] Y) (h : Y →L[ℂ] E)
    (hQh : ∀ w, Q (h w) = w) {η : ℝ} (hη : ‖h‖ ≤ η) (hP : ‖P - Q‖ * η ≤ 1 / 2) :
    ∃ h' : Y →L[ℂ] E, (∀ w, P (h' w) = w) ∧ ‖h'‖ ≤ 2 * η := by
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  set T : Y →L[ℂ] Y := (Q - P).comp h with hT
  have hTn : ‖T‖ ≤ 1 / 2 := by
    calc ‖T‖ ≤ ‖Q - P‖ * ‖h‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖P - Q‖ * η := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left hη (norm_nonneg _)
      _ ≤ 1 / 2 := hP
  have hT1 : ‖T‖ < 1 := hTn.trans_lt (by norm_num)
  set u := Units.oneSub T hT1
  have hPh : P.comp h = (u : Y →L[ℂ] Y) := by
    ext1 w
    simp only [ContinuousLinearMap.comp_apply, u, Units.val_oneSub, hT,
      _root_.sub_apply, one_apply_eq_self, hQh]
    abel
  refine ⟨h.comp (↑u⁻¹ : Y →L[ℂ] Y), fun w ↦ ?_, ?_⟩
  · have := congrArg (fun φ : Y →L[ℂ] Y ↦ φ ((↑u⁻¹ : Y →L[ℂ] Y) w)) hPh
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [ContinuousLinearMap.comp_apply, this, ← mul_apply_eq_comp, Units.mul_inv,
      one_apply_eq_self]
  · have hu : ‖(↑u⁻¹ : Y →L[ℂ] Y)‖ ≤ 2 := by
      have h₁ := tsum_geometric_le_of_norm_lt_one T hT1
      have h₂ : ‖(1 : Y →L[ℂ] Y)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have h₃ : (1 - ‖T‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc ‖(↑u⁻¹ : Y →L[ℂ] Y)‖ = ‖∑' n : ℕ, T ^ n‖ := rfl
        _ ≤ _ := h₁
        _ ≤ 2 := by linarith
    calc ‖h.comp (↑u⁻¹ : Y →L[ℂ] Y)‖ ≤ ‖h‖ * ‖(↑u⁻¹ : Y →L[ℂ] Y)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ η * 2 := mul_le_mul hη hu (norm_nonneg _) hη0
      _ = 2 * η := mul_comm _ _

/-- **The linearising change of variables for a perturbed linear part**: see the module
documentation. -/
theorem exists_linearizingChange_of_near (Q : E →L[ℂ] Y) (h : Y →L[ℂ] E)
    (hQh : ∀ w, Q (h w) = w) {F : E → Y} {ρ M η : ℝ} (hρ : 0 < ρ)
    (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M) (hF0 : F 0 = 0)
    (hη : ‖h‖ ≤ η) (hP : ‖fderiv ℂ F 0 - Q‖ * η ≤ 1 / 2) :
    ∃ (h' : Y →L[ℂ] E) (D : E → Y), (∀ w, fderiv ℂ F 0 (h' w) = w) ∧ ‖h'‖ ≤ 2 * η ∧
      AnalyticOnNhd ℂ D (ball 0 (min (ρ / 8) (1 / (8 * (24 * M / ρ ^ 2) * η + 1)))) ∧
      ∀ B ∈ ball (0 : E) (min (ρ / 8) (1 / (8 * (24 * M / ρ ^ 2) * η + 1))),
        F (B - h' (D B)) = fderiv ℂ F 0 B ∧ ‖D B‖ ≤ 2 * (24 * M / ρ ^ 2) * ‖B‖ ^ 2 := by
  set P := fderiv ℂ F 0 with hPdef
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  obtain ⟨h', hPh', hh'⟩ := exists_rightInverse_of_norm_sub_mul_le Q P h hQh hη hP
  have hPn : ‖P‖ ≤ 2 * M / ρ :=
    norm_fderiv_le_of_ball_zero hρ hF.differentiableOn hM (by rw [norm_zero]; positivity)
  have hCan : AnalyticOnNhd ℂ (fun z ↦ F z - P z) (ball 0 ρ) := fun z hz ↦
    (hF z hz).sub (P.analyticAt z)
  have hCM : ∀ z ∈ ball (0 : E) ρ, ‖F z - P z‖ ≤ 3 * M := fun z hz ↦ by
    have h₁ : ‖P z‖ ≤ 2 * M := by
      calc ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
        _ ≤ 2 * M / ρ * ρ := mul_le_mul hPn (mem_ball_zero_iff.1 hz).le (norm_nonneg _)
            (by positivity)
        _ = 2 * M := by field_simp
    calc ‖F z - P z‖ ≤ ‖F z‖ + ‖P z‖ := norm_sub_le _ _
      _ ≤ 3 * M := by linarith [hM z hz]
  have hC0 : (fun z ↦ F z - P z) 0 = 0 := by simp [hF0]
  have hC1 : fderiv ℂ (fun z ↦ F z - P z) 0 = 0 := by
    rw [fderiv_fun_sub (hF 0 (mem_ball_self hρ)).differentiableAt P.differentiableAt, P.fderiv,
      sub_self]
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange P h' hPh' hρ hCan hCM hC0 hC1 hh'
  have e : 8 * (3 * M) / ρ ^ 2 = 24 * M / ρ ^ 2 := by ring
  have e' : 4 * (24 * M / ρ ^ 2) * (2 * η) = 8 * (24 * M / ρ ^ 2) * η := by ring
  rw [e, e'] at hDan hD
  refine ⟨h', D, hPh', hh', hDan, fun B hB ↦ ?_⟩
  obtain ⟨-, h₂, h₃, -⟩ := hD B hB
  exact ⟨by rw [← h₂]; abel, h₃⟩
