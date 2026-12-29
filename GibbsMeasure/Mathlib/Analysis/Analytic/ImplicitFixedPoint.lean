/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Implicit

/-!
# Analytic dependence of an interior fixed point

Only the central fibre needs a contraction estimate. Uniqueness on nearby
fibres identifies the selection even when the centre lies outside the parameter set.
-/

@[expose] public section

open Filter Topology

/-- At a fixed point of a locally contracting central fibre, the implicit function
provides nearby fixed points in `B`. If every such point over `s` agrees with `g`,
then `g` is analytic within `s` at the centre, even when `x ∉ s`. -/
theorem AnalyticAt.analyticWithinAt_fixedPoint {𝕜 : Type*} [RCLike 𝕜]
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {T : E × Y → Y} {s : Set E} {x : E} {g : E → Y} {B : Set Y}
    (hT : AnalyticAt 𝕜 T (x, g x)) (hfix : T (x, g x) = g x) (hB : B ∈ 𝓝 (g x))
    {c : ℝ} (hc : c < 1)
    (hl : ∀ᶠ y in 𝓝 (g x), ‖T (x, y) - T (x, g x)‖ ≤ c * ‖y - g x‖)
    (hunique : ∀ᶠ t in 𝓝[s] x, ∀ y ∈ B, T (t, y) = y → y = g t) :
    AnalyticWithinAt 𝕜 g s x := by
  let F := fun p : E × Y ↦ p.2 - T p
  let f := fun y ↦ T (x, y)
  have ha : AnalyticAt 𝕜 F (x, g x) := analyticAt_snd.sub hT
  have hf : AnalyticAt 𝕜 f (g x) :=
    hT.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hbound : ‖fderiv 𝕜 f (g x)‖ ≤ max 0 c :=
    norm_fderiv_le_of_lip' 𝕜 (le_max_left _ _) (hl.mono fun _ hy ↦
      hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hu : IsUnit (1 - fderiv 𝕜 f (g x)) :=
    isUnit_one_sub_of_norm_lt_one (hbound.trans_lt (max_lt zero_lt_one hc))
  have hd : fderiv 𝕜 F (x, g x) ∘L .inr 𝕜 E Y = 1 - fderiv 𝕜 f (g x) := by
    rw [← ha.eventually_fderiv_partial_eq.self_of_nhds]
    exact ((hasFDerivAt_id (𝕜 := 𝕜) (g x)).sub hf.differentiableAt.hasFDerivAt).fderiv
  obtain ⟨ψ, hp, han, _, he, _⟩ := ha.exists_implicitFunction
    (by rw [hd]; exact ⟨ContinuousLinearEquiv.ofUnit hu.unit, rfl⟩)
  have hψ : ∀ᶠ t in 𝓝 x, ψ t ∈ B := han.continuousAt.eventually (by rwa [hp])
  have hz : F (x, g x) = 0 := sub_eq_zero.mpr hfix.symm
  refine han.analyticWithinAt.congr_of_eventuallyEq ?_ hp.symm
  filter_upwards [hunique, he.filter_mono nhdsWithin_le_nhds, hψ.filter_mono nhdsWithin_le_nhds]
    with t ht he' hb
  exact (ht _ hb (sub_eq_zero.mp (he'.trans hz)).symm).symm
