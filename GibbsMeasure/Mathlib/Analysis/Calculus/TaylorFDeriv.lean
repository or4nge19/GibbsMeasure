/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Taylor's theorem to third order along a segment, from a bound on the third derivative

For `f : E → F` between normed spaces over `𝕜 = ℝ` or `ℂ`, three times differentiable on the
segment `[0, x]` with `‖f‴(·) U‖ ≤ K ‖U‖` there, the Taylor remainders at `0` obey
(`norm_taylor_three_le_of_norm_fderiv_fderiv_fderiv_le`)

  `‖f″(x) - f″(0)‖ ≤ K ‖x‖`, `‖f′(x) - f′(0) - f″(0) x‖ ≤ K ‖x‖² / 2`,
  `‖f(x) - f(0) - f′(0) x - f″(0) x x / 2‖ ≤ K ‖x‖³ / 6`,

with the sharp factors `1, 1/2, 1/6`: each is the integral along the segment of the previous one
(`image_norm_le_of_norm_deriv_right_le_deriv_boundary`, on the real line through `x`,
`HasFDerivAt.hasDerivAt_ofReal_smul`). The bounds do not depend on the dimension.

## Searches

Mathlib `d13f23b7` has the real-variable Taylor theorem (`taylor_mean_remainder_bound`, for
`f : ℝ → E`, with the weaker factor `1 / n!`) and the mean value theorem on convex sets
(`Convex.norm_image_sub_le_of_norm_fderiv_le`), but no Taylor estimate for `f : E → F` from a
bound on `fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f))`.
-/

@[expose] public section

open Set

variable {𝕜 E V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **The derivative along the real line through `x`**: if `g` has the derivative `g′` at
`(t : 𝕜) • x`, then `t ↦ g ((t : 𝕜) • x)` has the derivative `g′ x` at `t`. -/
theorem HasFDerivAt.hasDerivAt_ofReal_smul [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] {g : E → V}
    {g' : E →L[𝕜] V} {x : E} {t : ℝ} (hg : HasFDerivAt g g' ((t : 𝕜) • x)) :
    HasDerivAt (fun t : ℝ ↦ g ((t : 𝕜) • x)) (g' x) t := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hc : HasDerivAt (fun t : ℝ ↦ (t : 𝕜) • x) x t := by
    have := (hasDerivAt_id t).smul_const x
    rw [one_smul] at this
    exact this
  exact (hg.restrictScalars ℝ).comp_hasDerivAt t hc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Taylor's theorem to third order along a segment** (see the module documentation): if `f`,
`f′`, `f″` are differentiable at the points `(t : 𝕜) • x`, `t ∈ [0, 1]`, and
`‖f‴(·) U‖ ≤ K ‖U‖` there, then `‖f″(x) - f″(0)‖ ≤ K ‖x‖`,
`‖f′(x) - f′(0) - f″(0) x‖ ≤ K ‖x‖² / 2` and `‖f(x) - f(0) - f′(0) x - f″(0) x x / 2‖ ≤ K ‖x‖³ / 6`.
-/
theorem norm_taylor_three_le_of_norm_fderiv_fderiv_fderiv_le {f : E → F} {x : E} {K : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt 𝕜 f ((t : 𝕜) • x))
    (hf₁ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 f) ((t : 𝕜) • x))
    (hf₂ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) ((t : 𝕜) • x))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ U,
      ‖fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) ((t : 𝕜) • x) U‖ ≤ K * ‖U‖) :
    ‖fderiv 𝕜 (fderiv 𝕜 f) x - fderiv 𝕜 (fderiv 𝕜 f) 0‖ ≤ K * ‖x‖ ∧
      ‖fderiv 𝕜 f x - fderiv 𝕜 f 0 - fderiv 𝕜 (fderiv 𝕜 f) 0 x‖ ≤ K * ‖x‖ ^ 2 / 2 ∧
      ‖f x - f 0 - fderiv 𝕜 f 0 x - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 x x‖ ≤
        K * ‖x‖ ^ 3 / 6 := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨?_, ?_, ?_⟩
    · rw [sub_self, ContinuousLinearMap.opNorm_zero, norm_zero, mul_zero]
    · simp
    · simp
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  set f₁ := fderiv 𝕜 f with hf₁_def
  set f₂ := fderiv 𝕜 f₁ with hf₂_def
  set f₃ := fderiv 𝕜 f₂ with hf₃_def
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have y0 : ((0 : ℝ) : 𝕜) • x = 0 := by simp
  have y1 : ((1 : ℝ) : 𝕜) • x = x := by simp
  have hIco {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg (f₃ (((0 : ℝ) : 𝕜) • x) x)).trans (hK 0 hI0 x)
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hx0]
  have hlin (w : F) (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : 𝕜) • w) w t := by
    have := (hasDerivAt_id t).smul_const w
    rw [one_smul] at this
    exact this
  -- (a) along the segment, on pairs of vectors
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖f₂ ((t : 𝕜) • x) - f₂ 0‖ ≤ K * t * ‖x‖ := by
    intro t₀ ht₀
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by have := ht₀.1; positivity) fun v w ↦ ?_
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ f₂ ((t : 𝕜) • x) v w - f₂ 0 v w) (f₃ ((t : 𝕜) • x) x v w) t := by
      have h := (((hf₂ t ht).hasFDerivAt.clm_apply (hasFDerivAt_const v _)).clm_apply
        (hasFDerivAt_const w _)).hasDerivAt_ofReal_smul
      exact (h.sub_const _).congr_deriv (by simp [hf₃_def])
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (B := fun t ↦ K * t * ‖x‖ * ‖v‖ * ‖w‖) (B' := fun _ ↦ K * ‖x‖ * ‖v‖ * ‖w‖)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (hIco ht)).hasDerivWithinAt) (by simp)
      (fun t ↦ ?_) (fun t ht ↦ ?_) ht₀
    · simpa [sub_apply] using this
    · have := ((((hasDerivAt_id t).const_mul K).mul_const ‖x‖).mul_const ‖v‖).mul_const ‖w‖
      simpa using this
    · refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      gcongr
      exact hK t (hIco ht) x
  -- (b) along the segment, on vectors
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f₁ ((t : 𝕜) • x) - f₁ 0 - (t : 𝕜) • f₂ 0 x‖ ≤ K * t ^ 2 * ‖x‖ ^ 2 / 2 := by
    intro t₀ ht₀
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := ht₀.1; positivity) fun v ↦ ?_
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ f₁ ((t : 𝕜) • x) v - f₁ 0 v - (t : 𝕜) • f₂ 0 x v)
          ((f₂ ((t : 𝕜) • x) - f₂ 0) x v) t := by
      have h := ((hf₁ t ht).hasFDerivAt.clm_apply (hasFDerivAt_const v _)).hasDerivAt_ofReal_smul
      exact ((h.sub_const _).sub (hlin _ t)).congr_deriv (by simp [hf₂_def])
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (B := fun t ↦ K * t ^ 2 * ‖x‖ ^ 2 / 2 * ‖v‖) (B' := fun t ↦ K * t * ‖x‖ ^ 2 * ‖v‖)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (hIco ht)).hasDerivWithinAt) (by simp)
      (fun t ↦ ?_) (fun t ht ↦ ?_) ht₀
    · simpa [sub_apply] using this
    · have := ((((hasDerivAt_pow 2 t).const_mul K).mul_const (‖x‖ ^ 2)).div_const 2).mul_const ‖v‖
      convert this using 1
      push_cast
      ring
    · refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      calc ‖f₂ ((t : 𝕜) • x) - f₂ 0‖ * ‖x‖ * ‖v‖ ≤ K * t * ‖x‖ * ‖x‖ * ‖v‖ := by
            gcongr
            exact ha t (hIco ht)
        _ = K * t * ‖x‖ ^ 2 * ‖v‖ := by ring
  -- (c) along the segment
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖f ((t : 𝕜) • x) - f 0 - (t : 𝕜) • f₁ 0 x -
      ((t ^ 2 / 2 : ℝ) : 𝕜) • f₂ 0 x x‖ ≤ K * t ^ 3 * ‖x‖ ^ 3 / 6 := by
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ f ((t : 𝕜) • x) - f 0 - (t : 𝕜) • f₁ 0 x -
          ((t ^ 2 / 2 : ℝ) : 𝕜) • f₂ 0 x x)
          ((f₁ ((t : 𝕜) • x) - f₁ 0 - (t : 𝕜) • f₂ 0 x) x) t := by
      have hq : HasDerivAt (fun t : ℝ ↦ ((t ^ 2 / 2 : ℝ) : 𝕜) • f₂ 0 x x)
          ((t : 𝕜) • f₂ 0 x x) t := by
        have := ((hasDerivAt_pow 2 t).div_const 2).smul_const (f₂ 0 x x)
        convert this using 1
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        congr 1
        push_cast
        ring
      have h := ((((hf t ht).hasFDerivAt.hasDerivAt_ofReal_smul).sub_const (f 0)).sub
        (hlin (f₁ 0 x) t)).sub hq
      exact h.congr_deriv (by simp [hf₁_def])
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (B' := fun t ↦ K * t ^ 2 * ‖x‖ ^ 3 / 2)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (hIco ht)).hasDerivWithinAt) (by simp)
      (fun t ↦ ?_) (fun t ht ↦ ?_)
    · have := (((hasDerivAt_pow 3 t).const_mul K).mul_const (‖x‖ ^ 3)).div_const 6
      convert this using 1
      push_cast
      ring
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      calc ‖f₁ ((t : 𝕜) • x) - f₁ 0 - (t : 𝕜) • f₂ 0 x‖ * ‖x‖ ≤
            K * t ^ 2 * ‖x‖ ^ 2 / 2 * ‖x‖ := by
            gcongr
            exact hb t (hIco ht)
        _ = K * t ^ 2 * ‖x‖ ^ 3 / 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [y1] using ha 1 hI1
  · simpa [y1] using hb 1 hI1
  · have h := hc 1 hI1
    have h2 : (((1 : ℝ) ^ 2 / 2 : ℝ) : 𝕜) = (2 : 𝕜)⁻¹ := by push_cast; ring
    rw [h2, y1] at h
    simpa using h
