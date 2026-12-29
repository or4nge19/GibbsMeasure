/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Pointwise semilinear isometries on Lp

The existing pointwise lift of a continuous semilinear map preserves norms when
the map is an isometry. An isometric equivalence lifts with its pointwise inverse.
This includes antiunitaries, on arbitrary measure spaces and for every `p ≥ 1`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {α E F 𝕜 𝕜' : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedSpace 𝕜 E] [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
  (p : ℝ≥0∞) (μ : Measure α) [Fact (1 ≤ p)]

namespace LinearIsometry

/-- The pointwise lift of a semilinear isometry to `Lp`. -/
def compLp (e : E →ₛₗᵢ[σ] F) : Lp E p μ →ₛₗᵢ[σ] Lp F p μ where
  toLinearMap := e.toContinuousLinearMap.compLpₗ p μ
  norm_map' f := by
    apply le_antisymm
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [e.toContinuousLinearMap.coeFn_compLp f] with x hx
      exact (congrArg norm hx).trans (e.norm_map _) |>.le
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [e.toContinuousLinearMap.coeFn_compLp f] with x hx
      exact ((congrArg norm hx).trans (e.norm_map _)).ge

theorem coeFn_compLp (e : E →ₛₗᵢ[σ] F) (f : Lp E p μ) :
    e.compLp p μ f =ᵐ[μ] fun x ↦ e (f x) :=
  e.toContinuousLinearMap.coeFn_compLp f

end LinearIsometry

namespace LinearIsometryEquiv

variable {σ' : 𝕜' →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [RingHomIsometric σ']

/-- The pointwise lift of a semilinear isometric equivalence to `Lp`. -/
def compLp (e : E ≃ₛₗᵢ[σ] F) : Lp E p μ ≃ₛₗᵢ[σ] Lp F p μ :=
  .ofLinearIsometry (e.toLinearIsometry.compLp p μ)
    (e.symm.toLinearIsometry.compLp p μ).toLinearMap
    (by
      apply LinearMap.ext
      intro f
      apply Lp.ext
      filter_upwards [e.symm.toLinearIsometry.coeFn_compLp p μ f,
        e.toLinearIsometry.coeFn_compLp p μ (e.symm.toLinearIsometry.compLp p μ f)]
        with x hx hy
      exact hy.trans ((congrArg e hx).trans (e.apply_symm_apply _)))
    (by
      apply LinearMap.ext
      intro f
      apply Lp.ext
      filter_upwards [e.toLinearIsometry.coeFn_compLp p μ f,
        e.symm.toLinearIsometry.coeFn_compLp p μ (e.toLinearIsometry.compLp p μ f)]
        with x hx hy
      exact hy.trans ((congrArg e.symm hx).trans (e.symm_apply_apply _)))

theorem coeFn_compLp (e : E ≃ₛₗᵢ[σ] F) (f : Lp E p μ) :
    e.compLp p μ f =ᵐ[μ] fun x ↦ e (f x) :=
  e.toLinearIsometry.coeFn_compLp p μ f

/-- Pointwise transport in the domain and fibre of an `Lp` function. -/
theorem coeFn_compLp_compMeasurePreserving {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {φ : α → β} (e : E ≃ₛₗᵢ[σ] F) (hφ : MeasurePreserving φ μ ν)
    (f : Lp E p ν) :
    e.compLp p μ (Lp.compMeasurePreserving φ hφ f) =ᵐ[μ] fun x ↦ e (f (φ x)) := by
  filter_upwards [e.coeFn_compLp p μ (Lp.compMeasurePreserving φ hφ f),
    Lp.coeFn_compMeasurePreserving f hφ] with x hx hy
  exact hx.trans (congrArg e hy)

@[simp]
theorem compLp_symm (e : E ≃ₛₗᵢ[σ] F) :
    (e.compLp p μ).symm = e.symm.compLp p μ := by
  apply LinearIsometryEquiv.ext
  intro f
  rfl

end LinearIsometryEquiv
