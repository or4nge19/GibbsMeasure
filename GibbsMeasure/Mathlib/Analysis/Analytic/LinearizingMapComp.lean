/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMap
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The image of the linearising change, and its premises after a change of norm

T. Bałaban, CMP 102 (1985) 277, Proposition 3 (PDF p. 289), in the abstract setting of
`linearizingMap_spec_of_fderiv`: a constraint `F` analytic and bounded by `M` on the ball of
radius `ρ`, `F 0 = 0`, a right inverse `h` of `F′(0)` with `‖h‖ ≤ η`, and
`D = linearizingMap (F - F′(0)) h`.

* `norm_sub_linearizingMap_le_of_fderiv`: the range "is contained in the corresponding set with
  `2 ε₃` instead of `ε₂`": `‖B − h D(B)‖ ≤ 2 ‖B‖` on the ball of `linearizingMap_spec_of_fderiv`
  when `2 K η ‖B‖ ≤ 1`, `K = 24 M / ρ²`.
* `analyticOnNhd_and_fderiv_apply_eq_of_comp_rightInverse`: no printed counterpart. The premises
  hold again for `F ∘ f` and `g ∘ h` when `f : E′ → E` and `g : E → E′` are continuous linear,
  `f ∘ g = 1`, `‖f z‖ ≤ k ‖z‖` and `‖g‖ ≤ k′`, with the radius `ρ / k` and the bound `k′ η`. For
  two norms on the same fields, each bounded by a multiple of the other, `f` and `g` are the
  identity of the fields: the premises move from one norm to the other.
-/

@[expose] public section

open Metric

variable {E E' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- **The image of the linearising change lies in the doubled ball** (CMP 102b Proposition 3,
PDF p. 289: the range "is contained in the corresponding set with `2 ε₃` instead of `ε₂`"):
under the hypotheses of `linearizingMap_spec_of_fderiv`, with `K = 24 M / ρ²` and
`b = min (ρ / 8) (1 / (4 K η + 1))`, for `‖B‖ < b` and `2 K η ‖B‖ ≤ 1`,
`‖B − h D(B)‖ ≤ 2 ‖B‖`, `D = linearizingMap (F - F′(0)) h` (from (55) and `‖h‖ ≤ η`). -/
theorem norm_sub_linearizingMap_le_of_fderiv [CompleteSpace Y] (h : Y →L[ℂ] E) {F : E → Y}
    {ρ M η : ℝ} (hρ : 0 < ρ) (hF : AnalyticOnNhd ℂ F (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M) (hF0 : F 0 = 0) (hFh : ∀ w, fderiv ℂ F 0 (h w) = w)
    (hη : ‖h‖ ≤ η) {B : E}
    (hB : B ∈ ball (0 : E) (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))))
    (hBη : 2 * (24 * M / ρ ^ 2) * η * ‖B‖ ≤ 1) :
    ‖B - h (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B)‖ ≤ 2 * ‖B‖ := by
  have hD := ((linearizingMap_spec_of_fderiv h hρ hF hM hF0 hFh hη).2 B hB).2.1
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hK0 : 0 ≤ 24 * M / ρ ^ 2 := by positivity
  have h1 := norm_sub_le B (h (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B))
  have h2 := h.le_opNorm (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B)
  have h3 : ‖h‖ * ‖linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h B‖ ≤
      η * (2 * (24 * M / ρ ^ 2) * ‖B‖ ^ 2) :=
    mul_le_mul hη hD (norm_nonneg _) hη0
  have hB0 := norm_nonneg B
  have h5 : η * (2 * (24 * M / ρ ^ 2) * ‖B‖ ^ 2) ≤ ‖B‖ := by
    nlinarith [mul_nonneg (sub_nonneg.2 hBη) hB0]
  linarith

/-- No printed counterpart. **The premises of the linearising map after a change of norm**: if
`F` is analytic and bounded by `M` on the ball of radius `ρ` of `E`, `F 0 = 0`, `F′(0) h = 1` and
`‖h‖ ≤ η`, and `f : E′ → E`, `g : E → E′` are continuous linear maps with `f (g x) = x`,
`‖f z‖ ≤ k ‖z‖` (`k > 0`) and `‖g‖ ≤ k′`, then every `F′` with `F′ z = F (f z)` is analytic and
bounded by `M` on the ball of radius `ρ / k` of `E′`, `F′ 0 = 0`, the derivative of `F′` at `0`
maps `g (h w)` to `w` for every `w`, and `‖g h‖ ≤ k′ η`. -/
theorem analyticOnNhd_and_fderiv_apply_eq_of_comp_rightInverse (h : Y →L[ℂ] E) {F : E → Y}
    {ρ M η : ℝ} (hρ : 0 < ρ) (hF : AnalyticOnNhd ℂ F (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M) (hF0 : F 0 = 0) (hFh : ∀ w, fderiv ℂ F 0 (h w) = w)
    (hη : ‖h‖ ≤ η) (f : E' →L[ℂ] E) (g : E →L[ℂ] E') (hfg : ∀ x, f (g x) = x) {k k' : ℝ}
    (hk : 0 < k) (hf : ∀ z, ‖f z‖ ≤ k * ‖z‖) (hg : ‖g‖ ≤ k') {F' : E' → Y}
    (hF' : ∀ z, F' z = F (f z)) :
    0 < ρ / k ∧ AnalyticOnNhd ℂ F' (ball 0 (ρ / k)) ∧
      (∀ z ∈ ball (0 : E') (ρ / k), ‖F' z‖ ≤ M) ∧ F' 0 = 0 ∧
      (∀ w, fderiv ℂ F' 0 ((g ∘L h) w) = w) ∧ ‖g ∘L h‖ ≤ k' * η := by
  obtain rfl : F' = F ∘ f := funext hF'
  have hball : ∀ z ∈ ball (0 : E') (ρ / k), f z ∈ ball (0 : E) ρ := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖f z‖ ≤ k * ‖z‖ := hf z
      _ < k * (ρ / k) := mul_lt_mul_of_pos_left hz hk
      _ = ρ := mul_div_cancel₀ ρ hk.ne'
  have hd : DifferentiableAt ℂ F (f 0) := by
    rw [map_zero]
    exact (hF 0 (mem_ball_self hρ)).differentiableAt
  have hder : fderiv ℂ (F ∘ f) 0 = (fderiv ℂ F 0).comp f := by
    rw [fderiv_comp (0 : E') hd f.differentiableAt, ContinuousLinearMap.fderiv, map_zero]
  refine ⟨div_pos hρ hk, fun z hz ↦ (hF (f z) (hball z hz)).comp (f.analyticAt z),
    fun z hz ↦ hM (f z) (hball z hz), ?_, fun w ↦ ?_,
    (ContinuousLinearMap.opNorm_comp_le g h).trans
      (mul_le_mul hg hη (norm_nonneg _) ((norm_nonneg _).trans hg))⟩
  · change F (f 0) = 0
    rw [map_zero, hF0]
  · rw [hder]
    simp only [ContinuousLinearMap.comp_apply, hfg, hFh]
