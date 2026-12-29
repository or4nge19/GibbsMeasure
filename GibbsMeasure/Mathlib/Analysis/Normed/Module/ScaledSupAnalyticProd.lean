/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupAnalytic

/-!
# The partial derivative of a map of two scaled fields is Lipschitz in the first

For a map `F` of two fields, analytic and bounded by `M` on the product of the balls of radius `R`
of a scaled supremum norm (`ScaledSup`), measured in a second scaled supremum norm, the derivative
in the second field at `0` is Lipschitz in the first field on the ball of a quarter of the
radius: `‖∂₂F(x, 0) v - ∂₂F(x′, 0) v‖ ≤ 8 M / R² ‖x - x′‖ ‖v‖`
(`ScaledSup.norm_ofFun_fderiv_snd_sub_le`). It is the Cauchy estimate of the second derivative
(`norm_fderiv_sub_fderiv_le_of_ball_zero`) for the map read on the product of the synonyms, whose
derivative in the direction `(0, v)` is the partial derivative.
-/

@[expose] public section

open Metric

namespace ScaledSup

variable {ι κ V ι' κ' V' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] {S₁ : ScaledSupData ℂ ι κ V}
  {S₂ : ScaledSupData ℂ ι' κ' V'}

/-- **The partial derivative in the second field is Lipschitz in the first**: if `F` is analytic
at every pair of fields of the `S₁`-ball of radius `R` and bounded there by `M` in the `S₂`-norm,
then for `‖x‖, ‖x′‖ ≤ R / 4`,
`‖∂₂F(x, 0) v - ∂₂F(x′, 0) v‖ ≤ 8 M / R² ‖x - x′‖ ‖v‖`. -/
theorem norm_ofFun_fderiv_snd_sub_le {F : (ι → V) × (ι → V) → (ι' → V')} {R M : ℝ}
    (hR : 0 < R)
    (han : ∀ x w : ScaledSup S₁, ‖x‖ < R → ‖w‖ < R → AnalyticAt ℂ F (toFun x, toFun w))
    (hM : ∀ x w : ScaledSup S₁, ‖x‖ < R → ‖w‖ < R → ‖ofFun S₂ (F (toFun x, toFun w))‖ ≤ M)
    (x x' v : ScaledSup S₁) (hx : ‖x‖ ≤ R / 4) (hx' : ‖x'‖ ≤ R / 4) :
    ‖ofFun S₂ (fderiv ℂ (fun w ↦ F (toFun x, w)) 0 (toFun v) -
        fderiv ℂ (fun w ↦ F (toFun x', w)) 0 (toFun v))‖ ≤ 8 * M / R ^ 2 * ‖x - x'‖ * ‖v‖ := by
  set e₁ := equiv S₁ with he₁
  set e₂ := equiv S₂ with he₂
  set P : ScaledSup S₁ × ScaledSup S₁ →L[ℂ] (ι → V) × (ι → V) :=
    (e₁ : ScaledSup S₁ →L[ℂ] (ι → V)).prodMap (e₁ : ScaledSup S₁ →L[ℂ] (ι → V)) with hP
  set G : ScaledSup S₁ × ScaledSup S₁ → ScaledSup S₂ := fun p ↦ ofFun S₂ (F (P p)) with hG
  have hGeq : G = e₂.symm ∘ F ∘ P := rfl
  have hGan : AnalyticOnNhd ℂ G (ball 0 R) := fun p hp ↦ by
    have hp' := mem_ball_zero_iff.1 hp
    rw [Prod.norm_def, max_lt_iff] at hp'
    rw [hGeq]
    exact ((e₂.symm : (ι' → V') →L[ℂ] ScaledSup S₂).analyticAt _).comp
      (AnalyticAt.comp (g := F) (f := ⇑P) (han p.1 p.2 hp'.1 hp'.2) (P.analyticAt p))
  have hGM : ∀ z ∈ ball (0 : ScaledSup S₁ × ScaledSup S₁) R, ‖G z‖ ≤ M := fun z hz ↦ by
    have hz' := mem_ball_zero_iff.1 hz
    rw [Prod.norm_def, max_lt_iff] at hz'
    exact hM z.1 z.2 hz'.1 hz'.2
  have hx0 : ‖((x, 0) : ScaledSup S₁ × ScaledSup S₁)‖ ≤ R / 4 := by
    rw [Prod.norm_def, norm_zero, max_le_iff]
    exact ⟨hx, by positivity⟩
  have hx'0 : ‖((x', 0) : ScaledSup S₁ × ScaledSup S₁)‖ ≤ R / 4 := by
    rw [Prod.norm_def, norm_zero, max_le_iff]
    exact ⟨hx', by positivity⟩
  have hLip := norm_fderiv_sub_fderiv_le_of_ball_zero hR hGan hGM hx0 hx'0
  -- the derivative of `G` in the direction `(0, v)` is the partial derivative of `F`
  have hpart (y : ScaledSup S₁) (hy : ‖y‖ ≤ R / 4) :
      fderiv ℂ G (y, 0) (0, v) = ofFun S₂ (fderiv ℂ (fun w ↦ F (toFun y, w)) 0 (toFun v)) := by
    have hy0 : ‖((y, 0) : ScaledSup S₁ × ScaledSup S₁)‖ < R := by
      rw [Prod.norm_def, norm_zero]
      exact lt_of_le_of_lt (max_le hy (by positivity)) (by linarith)
    have hGd : DifferentiableAt ℂ G (y, 0) :=
      (hGan _ (mem_ball_zero_iff.2 hy0)).differentiableAt
    have hFy : DifferentiableAt ℂ (fun w ↦ F (toFun y, w)) 0 := by
      have h := han y 0 (lt_of_le_of_lt hy (by linarith)) (by rw [norm_zero]; exact hR)
      rw [toFun_zero] at h
      exact (h.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    -- `G (y, ·) = e₂⁻¹ ∘ F (y, ·) ∘ e₁`
    have hcomp : (fun w : ScaledSup S₁ ↦ G (y, w)) =
        e₂.symm ∘ (fun w ↦ F (toFun y, w)) ∘ e₁ := rfl
    have h1 : HasFDerivAt (fun w : ScaledSup S₁ ↦ G (y, w))
        ((fderiv ℂ G (y, 0)).comp (ContinuousLinearMap.inr ℂ (ScaledSup S₁) (ScaledSup S₁))) 0 := by
      have hi : HasFDerivAt (fun w : ScaledSup S₁ ↦ ((y, w) : ScaledSup S₁ × ScaledSup S₁))
          (ContinuousLinearMap.inr ℂ (ScaledSup S₁) (ScaledSup S₁)) 0 :=
        (hasFDerivAt_const y 0).prodMk (hasFDerivAt_id 0)
      exact hGd.hasFDerivAt.comp (0 : ScaledSup S₁) hi
    have h2 : HasFDerivAt (fun w : ScaledSup S₁ ↦ G (y, w))
        (((e₂.symm : (ι' → V') →L[ℂ] ScaledSup S₂).comp
          ((fderiv ℂ (fun w ↦ F (toFun y, w)) 0).comp (e₁ : ScaledSup S₁ →L[ℂ] (ι → V))))) 0 := by
      rw [hcomp]
      have h₂ : HasFDerivAt (fun w ↦ F (toFun y, w)) (fderiv ℂ (fun w ↦ F (toFun y, w)) 0)
          (e₁ 0) := by
        rw [map_zero]
        exact hFy.hasFDerivAt
      exact (e₂.symm : (ι' → V') →L[ℂ] ScaledSup S₂).hasFDerivAt.comp 0
        (h₂.comp 0 (e₁ : ScaledSup S₁ →L[ℂ] (ι → V)).hasFDerivAt)
    have h12 := h1.unique h2
    have := congrArg (fun T : ScaledSup S₁ →L[ℂ] ScaledSup S₂ ↦ T v) h12
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at this
    exact this
  rw [show ofFun S₂ (fderiv ℂ (fun w ↦ F (toFun x, w)) 0 (toFun v) -
      fderiv ℂ (fun w ↦ F (toFun x', w)) 0 (toFun v)) =
      fderiv ℂ G (x, 0) (0, v) - fderiv ℂ G (x', 0) (0, v) by
    rw [hpart x hx, hpart x' hx']
    rfl]
  have hv : ‖((0, v) : ScaledSup S₁ × ScaledSup S₁)‖ = ‖v‖ := by
    rw [Prod.norm_def, norm_zero]
    exact max_eq_right (norm_nonneg v)
  have hxx : ‖((x, 0) : ScaledSup S₁ × ScaledSup S₁) - (x', 0)‖ = ‖x - x'‖ := by
    rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero]
    exact max_eq_left (norm_nonneg _)
  calc ‖fderiv ℂ G (x, 0) (0, v) - fderiv ℂ G (x', 0) (0, v)‖
      = ‖(fderiv ℂ G (x, 0) - fderiv ℂ G (x', 0)) (0, v)‖ := rfl
    _ ≤ ‖fderiv ℂ G (x, 0) - fderiv ℂ G (x', 0)‖ * ‖((0, v) : ScaledSup S₁ × ScaledSup S₁)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 8 * M / R ^ 2 * ‖((x, 0) : ScaledSup S₁ × ScaledSup S₁) - (x', 0)‖ * ‖v‖ := by
        rw [hv]
        exact mul_le_mul_of_nonneg_right hLip (norm_nonneg v)
    _ = 8 * M / R ^ 2 * ‖x - x'‖ * ‖v‖ := by rw [hxx]

end ScaledSup
