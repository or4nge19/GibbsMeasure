/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted means of functions with values in a closed convex set

The integral form of `Convex.centerMass_mem`: a weighted mean `(∫_t w)⁻¹ • ∫_t w • f` of a
function `f` with values in a closed convex set `s`, for a weight `w ≥ 0` with `0 < ∫_t w`, lies
in `s`. It is `Convex.average_mem` for the measure with density `w` on `t`.

* `Convex.inv_setIntegral_smul_setIntegral_smul_mem`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

variable {α E : Type*} {m0 : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure α} {s : Set E} {t : Set α} {f : α → E} {w : α → ℝ}

/-- **A weighted mean of a function with values in a closed convex set lies in the set**: if
`w ≥ 0` a.e. on `t`, `w` is integrable on `t` with `0 < ∫ x in t, w x ∂μ`, `f` sends a.e. point of
`t` into the closed convex set `s`, and `w • f` is integrable on `t`, then
`(∫ x in t, w x ∂μ)⁻¹ • ∫ x in t, w x • f x ∂μ ∈ s`. -/
theorem Convex.inv_setIntegral_smul_setIntegral_smul_mem (hs : Convex ℝ s) (hsc : IsClosed s)
    (hw : 0 ≤ᵐ[μ.restrict t] w) (hwi : IntegrableOn w t μ) (hpos : 0 < ∫ x in t, w x ∂μ)
    (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s) (hwf : IntegrableOn (fun x ↦ w x • f x) t μ) :
    (∫ x in t, w x ∂μ)⁻¹ • ∫ x in t, w x • f x ∂μ ∈ s := by
  have hWm : AEMeasurable (fun x ↦ (w x).toNNReal) (μ.restrict t) :=
    hwi.aestronglyMeasurable.real_toNNReal.aemeasurable
  have hWw : ∀ᵐ x ∂μ.restrict t, ((w x).toNNReal : ℝ) = w x :=
    hw.mono fun x hx ↦ Real.coe_toNNReal _ hx
  have hint : ∫ x, f x ∂(μ.restrict t).withDensity (fun x ↦ ((w x).toNNReal : ℝ≥0∞)) =
      ∫ x in t, w x • f x ∂μ := by
    rw [integral_withDensity_eq_integral_smul₀ hWm f]
    refine integral_congr_ae (hWw.mono fun x hx ↦ ?_)
    simp only [NNReal.smul_def, hx]
  have huniv : (μ.restrict t).withDensity (fun x ↦ ((w x).toNNReal : ℝ≥0∞)) univ =
      ENNReal.ofReal (∫ x in t, w x ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hwi hw]
    rfl
  have : IsFiniteMeasure ((μ.restrict t).withDensity (fun x ↦ ((w x).toNNReal : ℝ≥0∞))) :=
    ⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩
  have : NeZero ((μ.restrict t).withDensity (fun x ↦ ((w x).toNNReal : ℝ≥0∞))) :=
    ⟨fun h ↦ (ENNReal.ofReal_pos.2 hpos).ne' (by rw [← huniv, h, FunLike.coe_zero,
      Pi.zero_apply])⟩
  have hfi : Integrable f ((μ.restrict t).withDensity (fun x ↦ ((w x).toNNReal : ℝ≥0∞))) :=
    (integrable_withDensity_iff_integrable_smul₀ hWm).2
      (hwf.congr (hWw.mono fun x hx ↦ by simp only [NNReal.smul_def, hx]))
  have hfs' : ∀ᵐ x ∂(μ.restrict t).withDensity (fun x ↦ ((w x).toNNReal : ℝ≥0∞)), f x ∈ s :=
    (withDensity_absolutelyContinuous _ _).ae_le hfs
  have h := hs.average_mem hsc hfs' hfi
  rwa [average_eq, hint, measureReal_def, huniv, ENNReal.toReal_ofReal hpos.le] at h
