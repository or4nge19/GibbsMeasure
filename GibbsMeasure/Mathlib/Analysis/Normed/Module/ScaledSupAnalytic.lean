/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSup
public import GibbsMeasure.Mathlib.Analysis.Analytic.Remainder

/-!
# Cauchy estimates between scaled supremum norms

A map `F` between spaces of fields which is analytic and bounded on a ball of a scaled supremum
norm (`ScaledSup`), measured in a second scaled supremum norm, satisfies the Cauchy estimates in
these norms: if `F 0 = 0`, then on the ball of a quarter of the radius
`‖F W‖ ≤ 2 M / R ‖W‖` and `‖F W - F′(0) W‖ ≤ 8 M / R² ‖W‖²`
(`ScaledSup.norm_ofFun_le_of_analyticAt`). The map read on the synonyms,
`W ↦ ofFun S₂ (F (toFun W))`, is `F` composed with the identities `ScaledSup.equiv`, so it is
analytic with derivative `F′` read on the synonyms; the estimates are those of
`norm_sub_le_of_ball_zero` and `norm_sub_sub_fderiv_zero_le`. The values are finite-dimensional,
so that the scaled and the plain supremum norms define the same topology (`ScaledSup.equiv`).
-/

@[expose] public section

open Metric

namespace ScaledSup

variable {ι κ V ι' κ' V' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] {S₁ : ScaledSupData ℂ ι κ V}
  {S₂ : ScaledSupData ℂ ι' κ' V'}

/-- **Cauchy estimates between scaled supremum norms**: if `F` is analytic at every field of the
`S₁`-ball of radius `R`, bounded there by `M` in the `S₂`-norm, and `F 0 = 0`, then on the ball of
radius `R / 4`, `‖F W‖ ≤ 2 M / R ‖W‖` and `‖F W - F′(0) W‖ ≤ 8 M / R² ‖W‖²`. -/
theorem norm_ofFun_le_of_analyticAt {F : (ι → V) → (ι' → V')} {R M : ℝ} (hR : 0 < R)
    (han : ∀ W : ScaledSup S₁, ‖W‖ < R → AnalyticAt ℂ F (toFun W))
    (hM : ∀ W : ScaledSup S₁, ‖W‖ < R → ‖ofFun S₂ (F (toFun W))‖ ≤ M) (h0 : F 0 = 0)
    (W : ScaledSup S₁) (hW : ‖W‖ ≤ R / 4) :
    ‖ofFun S₂ (F (toFun W))‖ ≤ 2 * M / R * ‖W‖ ∧
      ‖ofFun S₂ (F (toFun W) - fderiv ℂ F 0 (toFun W))‖ ≤ 8 * M / R ^ 2 * ‖W‖ ^ 2 := by
  set G : ScaledSup S₁ → ScaledSup S₂ := fun W ↦ ofFun S₂ (F (toFun W)) with hG
  have hGeq : G = (equiv S₂).symm ∘ F ∘ equiv S₁ := rfl
  have hGan : AnalyticOnNhd ℂ G (ball 0 R) := fun W hW ↦ by
    rw [hGeq]
    exact ((equiv S₂).symm.toContinuousLinearMap.analyticAt _).comp
      ((han W (mem_ball_zero_iff.1 hW)).comp ((equiv S₁).toContinuousLinearMap.analyticAt W))
  have hGM : ∀ z ∈ ball (0 : ScaledSup S₁) R, ‖G z‖ ≤ M := fun z hz ↦
    hM z (mem_ball_zero_iff.1 hz)
  have hG0 : G 0 = 0 := by
    simp only [hG, toFun_zero, h0]
    rfl
  -- the derivative of `G` at `0` is that of `F`, read on the synonyms
  have hFd : HasFDerivAt F (fderiv ℂ F 0) 0 :=
    ((han 0 (by rw [norm_zero]; exact hR)).differentiableAt).hasFDerivAt
  have hGd : HasFDerivAt G (((equiv S₂).symm : (ι' → V') →L[ℂ] ScaledSup S₂).comp
      ((fderiv ℂ F 0).comp ((equiv S₁ : ScaledSup S₁ →L[ℂ] (ι → V))))) 0 := by
    rw [hGeq]
    have h₁ := (equiv S₁ : ScaledSup S₁ →L[ℂ] (ι → V)).hasFDerivAt (x := 0)
    have h₂ : HasFDerivAt F (fderiv ℂ F 0) ((equiv S₁) 0) := by
      rw [map_zero]
      exact hFd
    exact ((equiv S₂).symm : (ι' → V') →L[ℂ] ScaledSup S₂).hasFDerivAt.comp 0 (h₂.comp 0 h₁)
  have hW2 : ‖W‖ ≤ R / 2 := hW.trans (by linarith)
  constructor
  · have h := norm_sub_le_of_ball_zero hR hGan hGM (x := W) (y := 0) hW2
      (by rw [norm_zero]; positivity)
    rwa [hG0, sub_zero, sub_zero] at h
  · have h := norm_sub_sub_fderiv_zero_le hR hGan hGM (ρ := ‖W‖) hW le_rfl (x := W) (y := 0)
      (by rw [norm_zero]; positivity)
    rw [hG0, sub_zero, sub_zero, hGd.fderiv] at h
    calc ‖ofFun S₂ (F (toFun W) - fderiv ℂ F 0 (toFun W))‖ = ‖G W - ((equiv S₂).symm :
          (ι' → V') →L[ℂ] ScaledSup S₂).comp ((fderiv ℂ F 0).comp
            ((equiv S₁ : ScaledSup S₁ →L[ℂ] (ι → V)))) W‖ := rfl
      _ ≤ 8 * M / R ^ 2 * ‖W‖ * ‖W‖ := h
      _ = 8 * M / R ^ 2 * ‖W‖ ^ 2 := by ring

end ScaledSup
