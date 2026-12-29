/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# The operator norm of an analytic Hessian at the centre

The two-direction Cauchy estimate bounds the native bilinear Hessian itself.
The domain is any complex normed space and the target is complete.

* `norm_fderiv_fderiv_zero_le`: `‖f″(0)‖ ≤ 4 M / R²` on the norm ball;
* `norm_fderiv_fderiv_zero_apply_apply_le_of_seminorm`,
  `norm_fderiv_fderiv_zero_apply_apply_le_mul_seminorm`: on the ball `{p < R}` of a seminorm
  `p` (for instance a usable-radius norm with gradient terms), `‖f″(0) u v‖ ≤ 4 M / R² p u p v`.
-/

@[expose] public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {R M : ℝ}

/-- The bilinear Hessian satisfies the two-circle Cauchy bound in operator norm. -/
theorem norm_fderiv_fderiv_zero_le (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hM : ∀ z ∈ Metric.ball (0 : E) R, ‖f z‖ ≤ M) :
    ‖fderiv ℂ (fderiv ℂ f) 0‖ ≤ 4 * M / R ^ 2 := by
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hR hM
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu ↦ ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
  exact norm_fderiv_fderiv_zero_apply_apply_le hR hf hM hu.le hv.le

/-- **The two-circle Cauchy bound on a seminorm ball**: if `f` is analytic and bounded by `M` at
every point of `{z | p z < R}`, then `‖f″(0) u v‖ ≤ 4 M / R²` for `p u, p v ≤ 1`. The ball of a
seminorm need not be bounded in the ambient norm; only the two complex lines through `0` in the
directions `u`, `v` and their parallels are read. -/
theorem norm_fderiv_fderiv_zero_apply_apply_le_of_seminorm (p : Seminorm ℂ E) (hR : 0 < R)
    (hf : ∀ z, p z < R → AnalyticAt ℂ f z) (hM : ∀ z, p z < R → ‖f z‖ ≤ M) {u v : E}
    (hu : p u ≤ 1) (hv : p v ≤ 1) :
    ‖fderiv ℂ (fderiv ℂ f) 0 u v‖ ≤ 4 * M / R ^ 2 := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hline : ∀ (y w : E), p w ≤ 1 → p y < R / 2 → ∀ l : ℂ, ‖l‖ < R / 2 →
      p (y + l • w) < R := fun y w hw hy l hl ↦ by
    calc p (y + l • w) ≤ p y + ‖l‖ * p w := (map_add_le_add p _ _).trans (by
          rw [map_smul_eq_mul])
      _ < R / 2 + R / 2 * 1 := by
          have := mul_le_mul_of_nonneg_left hw (norm_nonneg l)
          nlinarith [apply_nonneg p w]
      _ = R := by ring
  set G : E → F := fun y ↦ fderiv ℂ f y v
  have hGd : ∀ y, p y < R → DifferentiableAt ℂ G y := fun y hy ↦
    (ContinuousLinearMap.apply ℂ F v).differentiableAt.comp y (hf y hy).fderiv.differentiableAt
  have hGb : ∀ y : E, p y < R / 2 → ‖G y‖ ≤ M / (R / 2) := fun y hy ↦
    norm_fderiv_apply_le_of_line hR2
      (fun l hl ↦ (hf _ (hline y v hv hy l hl)).differentiableAt)
      (fun l hl ↦ hM _ (hline y v hv hy l hl))
  have h0 : p (0 : E) < R / 2 := by simpa using hR2
  have hG := norm_fderiv_apply_le_of_line (f := G) (w := 0) (v := u) hR2
    (fun l hl ↦ hGd _ (hline 0 u hu h0 l hl))
    (fun l hl ↦ hGb _ (by
      rw [zero_add, map_smul_eq_mul]
      calc ‖l‖ * p u ≤ ‖l‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < R / 2 := by simpa using hl))
  have he : fderiv ℂ G 0 u = fderiv ℂ (fderiv ℂ f) 0 u v := by
    have hd := ((hf 0 (by simpa using hR)).fderiv).differentiableAt
    have := fderiv_clm_apply (c := fderiv ℂ f) (u := fun _ : E ↦ v) hd
      (differentiableAt_const v)
    simp only [G]
    rw [this]
    simp
  rw [← he]
  refine hG.trans (le_of_eq ?_)
  field_simp
  ring

/-- **The homogeneous seminorm-ball Cauchy bound**: `‖f″(0) u v‖ ≤ 4 M / R² · p u · p v` for
all `u`, `v`, including directions of seminorm zero (scale to `p ≤ 1 + ε` and let `ε → 0`). -/
theorem norm_fderiv_fderiv_zero_apply_apply_le_mul_seminorm (p : Seminorm ℂ E) (hR : 0 < R)
    (hf : ∀ z, p z < R → AnalyticAt ℂ f z) (hM : ∀ z, p z < R → ‖f z‖ ≤ M) (u v : E) :
    ‖fderiv ℂ (fderiv ℂ f) 0 u v‖ ≤ 4 * M / R ^ 2 * p u * p v := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hR))
  have key : ∀ ε : ℝ, 0 < ε →
      ‖fderiv ℂ (fderiv ℂ f) 0 u v‖ ≤ 4 * M / R ^ 2 * (p u + ε) * (p v + ε) := by
    intro ε hε
    have ha : 0 < p u + ε := by positivity
    have hb : 0 < p v + ε := by positivity
    have hu : p (((p u + ε : ℝ) : ℂ)⁻¹ • u) ≤ 1 := by
      rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        inv_mul_le_iff₀ ha]
      linarith
    have hv : p (((p v + ε : ℝ) : ℂ)⁻¹ • v) ≤ 1 := by
      rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
        inv_mul_le_iff₀ hb]
      linarith
    have h := norm_fderiv_fderiv_zero_apply_apply_le_of_seminorm p hR hf hM hu hv
    have hlin : fderiv ℂ (fderiv ℂ f) 0 (((p u + ε : ℝ) : ℂ)⁻¹ • u)
        (((p v + ε : ℝ) : ℂ)⁻¹ • v) = (((p u + ε : ℝ) : ℂ)⁻¹ * ((p v + ε : ℝ) : ℂ)⁻¹) •
          fderiv ℂ (fderiv ℂ f) 0 u v := by
      simp [smul_smul, mul_comm]
    rw [hlin, norm_smul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb] at h
    calc ‖fderiv ℂ (fderiv ℂ f) 0 u v‖ = (p u + ε) * (p v + ε) *
          ((p u + ε)⁻¹ * (p v + ε)⁻¹ * ‖fderiv ℂ (fderiv ℂ f) 0 u v‖) := by
          field_simp
      _ ≤ (p u + ε) * (p v + ε) * (4 * M / R ^ 2) := by gcongr
      _ = _ := by ring
  have hc : ContinuousWithinAt (fun ε : ℝ ↦ 4 * M / R ^ 2 * (p u + ε) * (p v + ε))
      (Set.Ioi 0) 0 := by fun_prop
  have := hc.tendsto
  refine ge_of_tendsto (by simpa using this) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε
