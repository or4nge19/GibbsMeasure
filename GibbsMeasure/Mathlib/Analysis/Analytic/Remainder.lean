/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# First- and second-order remainders of bounded analytic maps

Let `f` be complex analytic on the ball of radius `R` about `0` of a complex normed space, with
`‖f‖ ≤ M` there. By the Cauchy estimates (`norm_fderiv_le_of_forall_mem_ball`) and the mean
value inequality, with constants depending only on `M` and `R` (not on the dimension):

* `norm_fderiv_le_of_ball_zero`: `‖f′(w)‖ ≤ 2 M / R` for `‖w‖ ≤ R / 2`;
* `norm_fderiv_fderiv_le_of_ball_zero`: `‖f″(w)‖ ≤ 8 M / R²` for `‖w‖ ≤ R / 4`, and at the
  centre `norm_fderiv_fderiv_zero_apply_apply_le`: `‖f″(0) u v‖ ≤ 4 M / R²` for `‖u‖, ‖v‖ ≤ 1`;
* `norm_fderiv_sub_fderiv_le_of_ball_zero`: `‖f′(x) - f′(y)‖ ≤ 8 M / R² ‖x - y‖` for
  `‖x‖, ‖y‖ ≤ R / 4`;
* `norm_sub_sub_fderiv_zero_le`: `‖f x - f y - f′(0) (x - y)‖ ≤ 8 M / R² ρ ‖x - y‖` for
  `‖x‖, ‖y‖ ≤ ρ ≤ R / 4`;
* `norm_sub_le_of_ball_zero`: `‖f x - f y‖ ≤ 2 M / R ‖x - y‖` for `‖x‖, ‖y‖ ≤ R / 2`;
* `norm_fderiv_fderiv_sub_fderiv_fderiv_zero_le`: `‖f″(x) - f″(0)‖ ≤ 64 M / R³ ‖x‖` for
  `‖x‖ ≤ R / 8` (the Hessian of the cubic Taylor remainder is linear).

These are the dimension-free remainder estimates of a quantitative implicit function theorem: on
a lattice, applied to the components of a local map in the supremum norm, they give constants
independent of the volume.
-/

@[expose] public section

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {R M : ℝ}

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
theorem nonneg_of_forall_mem_ball_zero (hR : 0 < R) (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) :
    0 ≤ M :=
  (norm_nonneg _).trans (hM 0 (mem_ball_self hR))

/-- **Cauchy estimate at half radius**: `‖f′(w)‖ ≤ 2 M / R` for `‖w‖ ≤ R / 2`. -/
theorem norm_fderiv_le_of_ball_zero (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) {w : E} (hw : ‖w‖ ≤ R / 2) :
    ‖fderiv ℂ f w‖ ≤ 2 * M / R := by
  have hM0 := nonneg_of_forall_mem_ball_zero hR hM
  have hwb : w ∈ ball (0 : E) R := mem_ball_zero_iff.2 (by linarith)
  refine (norm_fderiv_le_of_forall_mem_ball hf hM hwb).trans ?_
  rw [dist_zero_right, div_le_div_iff₀ (by linarith) hR]
  nlinarith

variable [CompleteSpace F]

/-- **Second-order Cauchy estimate**: `‖f″(w)‖ ≤ 8 M / R²` for `‖w‖ ≤ R / 4`. -/
theorem norm_fderiv_fderiv_le_of_ball_zero (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) {w : E} (hw : ‖w‖ ≤ R / 4) :
    ‖fderiv ℂ (fderiv ℂ f) w‖ ≤ 8 * M / R ^ 2 := by
  have hM0 := nonneg_of_forall_mem_ball_zero hR hM
  have hf' : DifferentiableOn ℂ (fderiv ℂ f) (ball 0 (R / 2)) := fun z hz ↦
    ((hf z (ball_subset_ball (by linarith) hz)).fderiv).differentiableAt.differentiableWithinAt
  have hM' : ∀ z ∈ ball (0 : E) (R / 2), ‖fderiv ℂ f z‖ ≤ 2 * M / R := fun z hz ↦
    norm_fderiv_le_of_ball_zero hR hf.differentiableOn hM (mem_ball_zero_iff.1 hz).le
  have hwb : w ∈ ball (0 : E) (R / 2) := mem_ball_zero_iff.2 (by linarith)
  refine (norm_fderiv_le_of_forall_mem_ball hf' hM' hwb).trans ?_
  rw [dist_zero_right, div_le_div_iff₀ (by linarith) (by positivity)]
  have h2 : 0 ≤ 2 * M / R := by positivity
  have hRw : R / 4 ≤ R / 2 - ‖w‖ := by linarith
  calc 2 * M / R * R ^ 2 = 2 * M * R := by field_simp
    _ = 8 * M * (R / 4) := by ring
    _ ≤ 8 * M * (R / 2 - ‖w‖) := by gcongr

/-- **The sharp second-order Cauchy estimate at the centre**: `‖f″(0) u v‖ ≤ 4 M / R²` for
`‖u‖, ‖v‖ ≤ 1` (two circles of radius `R / 2`, one in each direction). -/
theorem norm_fderiv_fderiv_zero_apply_apply_le (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℂ (fderiv ℂ f) 0 u v‖ ≤ 4 * M / R ^ 2 := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hline : ∀ (y w : E), ‖w‖ ≤ 1 → ‖y‖ < R / 2 → ∀ l : ℂ, ‖l‖ < R / 2 →
      y + l • w ∈ ball (0 : E) R := fun y w hw hy l hl ↦ by
    rw [mem_ball_zero_iff]
    calc ‖y + l • w‖ ≤ ‖y‖ + ‖l‖ * ‖w‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < R / 2 + R / 2 * 1 := by
          have := mul_le_mul_of_nonneg_left hw (norm_nonneg l)
          nlinarith [norm_nonneg w]
      _ = R := by ring
  set G : E → F := fun y ↦ fderiv ℂ f y v
  have hGd : ∀ y ∈ ball (0 : E) R, DifferentiableAt ℂ G y := fun y hy ↦
    (ContinuousLinearMap.apply ℂ F v).differentiableAt.comp y (hf y hy).fderiv.differentiableAt
  have hGb : ∀ y : E, ‖y‖ < R / 2 → ‖G y‖ ≤ M / (R / 2) := fun y hy ↦
    norm_fderiv_apply_le_of_line hR2
      (fun l hl ↦ (hf _ (hline y v hv hy l hl)).differentiableAt)
      (fun l hl ↦ hM _ (hline y v hv hy l hl))
  have h0 : ‖(0 : E)‖ < R / 2 := by simpa using hR2
  have hG := norm_fderiv_apply_le_of_line (f := G) (w := 0) (v := u) hR2
    (fun l hl ↦ hGd _ (hline 0 u hu h0 l hl))
    (fun l hl ↦ hGb _ (by
      have := hline 0 u hu h0 l hl
      rw [zero_add, norm_smul]
      calc ‖l‖ * ‖u‖ ≤ ‖l‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < R / 2 := by simpa using hl))
  have he : fderiv ℂ G 0 u = fderiv ℂ (fderiv ℂ f) 0 u v := by
    have hd := ((hf 0 (mem_ball_self hR)).fderiv).differentiableAt
    have := fderiv_clm_apply (c := fderiv ℂ f) (u := fun _ : E ↦ v) hd
      (differentiableAt_const v)
    simp only [G]
    rw [this]
    simp
  rw [← he]
  refine hG.trans (le_of_eq ?_)
  field_simp
  ring

/-- **The derivative is Lipschitz on the quarter ball**:
`‖f′(x) - f′(y)‖ ≤ 8 M / R² ‖x - y‖` for `‖x‖, ‖y‖ ≤ R / 4`. -/
theorem norm_fderiv_sub_fderiv_le_of_ball_zero (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) {x y : E} (hx : ‖x‖ ≤ R / 4) (hy : ‖y‖ ≤ R / 4) :
    ‖fderiv ℂ f x - fderiv ℂ f y‖ ≤ 8 * M / R ^ 2 * ‖x - y‖ := by
  have hdiff : ∀ z ∈ closedBall (0 : E) (R / 4), DifferentiableAt ℂ (fderiv ℂ f) z := fun z hz ↦
    (hf z (closedBall_subset_ball (by linarith) hz)).fderiv.differentiableAt
  have hbound : ∀ z ∈ closedBall (0 : E) (R / 4), ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ 8 * M / R ^ 2 :=
    fun z hz ↦ norm_fderiv_fderiv_le_of_ball_zero hR hf hM (mem_closedBall_zero_iff.1 hz)
  exact (convex_closedBall (0 : E) (R / 4)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hx)

/-- **The second-order remainder**: `‖f x - f y - f′(0) (x - y)‖ ≤ 8 M / R² ρ ‖x - y‖` for
`‖x‖, ‖y‖ ≤ ρ ≤ R / 4`. -/
theorem norm_sub_sub_fderiv_zero_le (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) {ρ : ℝ} (hρ : ρ ≤ R / 4) {x y : E} (hx : ‖x‖ ≤ ρ)
    (hy : ‖y‖ ≤ ρ) :
    ‖f x - f y - fderiv ℂ f 0 (x - y)‖ ≤ 8 * M / R ^ 2 * ρ * ‖x - y‖ := by
  have hM0 := nonneg_of_forall_mem_ball_zero hR hM
  set g : E → F := fun z ↦ f z - fderiv ℂ f 0 z
  have hg : ∀ z ∈ closedBall (0 : E) ρ, HasFDerivAt g (fderiv ℂ f z - fderiv ℂ f 0) z :=
    fun z hz ↦ ((hf z (closedBall_subset_ball (by linarith [mem_closedBall_zero_iff.1 hz]) hz)
      ).differentiableAt.hasFDerivAt).sub (fderiv ℂ f 0).hasFDerivAt
  have hbound : ∀ z ∈ closedBall (0 : E) ρ, ‖fderiv ℂ f z - fderiv ℂ f 0‖ ≤
      8 * M / R ^ 2 * ρ := fun z hz ↦ by
    have hz' := mem_closedBall_zero_iff.1 hz
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz'
    have h := norm_fderiv_sub_fderiv_le_of_ball_zero hR hf hM (hz'.trans hρ)
      (by simp; linarith : ‖(0 : E)‖ ≤ R / 4)
    rw [sub_zero] at h
    exact h.trans (by gcongr)
  have h := (convex_closedBall (0 : E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ (hg z hz).hasFDerivWithinAt) hbound (mem_closedBall_zero_iff.2 hy)
    (mem_closedBall_zero_iff.2 hx)
  simp only [g] at h
  calc ‖f x - f y - fderiv ℂ f 0 (x - y)‖
      = ‖f x - fderiv ℂ f 0 x - (f y - fderiv ℂ f 0 y)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ 8 * M / R ^ 2 * ρ * ‖x - y‖ := h

omit [CompleteSpace F] in
/-- **Lipschitz bound on the half ball**: `‖f x - f y‖ ≤ 2 M / R ‖x - y‖` for
`‖x‖, ‖y‖ ≤ R / 2`. -/
theorem norm_sub_le_of_ball_zero (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) {x y : E} (hx : ‖x‖ ≤ R / 2) (hy : ‖y‖ ≤ R / 2) :
    ‖f x - f y‖ ≤ 2 * M / R * ‖x - y‖ := by
  have hdiff : ∀ z ∈ closedBall (0 : E) (R / 2), DifferentiableAt ℂ f z := fun z hz ↦
    (hf z (closedBall_subset_ball (by linarith) hz)).differentiableAt
  have hbound : ∀ z ∈ closedBall (0 : E) (R / 2), ‖fderiv ℂ f z‖ ≤ 2 * M / R := fun z hz ↦
    norm_fderiv_le_of_ball_zero hR hf.differentiableOn hM (mem_closedBall_zero_iff.1 hz)
  exact (convex_closedBall (0 : E) (R / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hx)

/-- **The second derivative is Lipschitz at the centre**:
`‖f″(x) - f″(0)‖ ≤ 64 M / R³ ‖x‖` for `‖x‖ ≤ R / 8`. -/
theorem norm_fderiv_fderiv_sub_fderiv_fderiv_zero_le (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hM : ∀ z ∈ ball (0 : E) R, ‖f z‖ ≤ M) {x : E}
    (hx : ‖x‖ ≤ R / 8) :
    ‖fderiv ℂ (fderiv ℂ f) x - fderiv ℂ (fderiv ℂ f) 0‖ ≤ 64 * M / R ^ 3 * ‖x‖ := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hφ : AnalyticOnNhd ℂ (fderiv ℂ f) (ball 0 (R / 2)) :=
    hf.fderiv.mono (ball_subset_ball (by linarith))
  have hφM : ∀ z ∈ ball (0 : E) (R / 2), ‖fderiv ℂ f z‖ ≤ 2 * M / R := fun z hz ↦
    norm_fderiv_le_of_ball_zero hR hf.differentiableOn hM (mem_ball_zero_iff.1 hz).le
  have h := norm_fderiv_sub_fderiv_le_of_ball_zero hR2 hφ hφM (x := x) (y := 0) (by linarith)
    (by rw [norm_zero]; linarith)
  rw [sub_zero] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring
