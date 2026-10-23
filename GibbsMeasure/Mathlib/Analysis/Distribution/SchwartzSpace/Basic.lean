/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Dilations of Schwartz functions

`SchwartzMap.dilate ℓ hℓ : 𝓢(V, E) →L[ℝ] 𝓢(V, E)`, `f ↦ ℓ f(ℓ⁻¹ ·)` for `ℓ > 0`
(`SchwartzMap.compCLMOfContinuousLinearEquiv` scaled by `ℓ`); it preserves compact support.

## Searches

Mathlib `d13f23b7`: `SchwartzMap.compCLMOfContinuousLinearEquiv`, `HasCompactSupport.comp_smul`;
no named dilation on Schwartz space.
-/

@[expose] public section

open Set

namespace SchwartzMap

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dilation `f ↦ ℓ f(ℓ⁻¹ ·)` on Schwartz space, `ℓ > 0`. -/
noncomputable def dilate (ℓ : ℝ) (hℓ : 0 < ℓ) : 𝓢(V, E) →L[ℝ] 𝓢(V, E) :=
  ℓ • compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.smulOfNeZero ℝ V ℓ⁻¹ (inv_ne_zero hℓ.ne')).toContinuousLinearEquiv

theorem dilate_apply (ℓ : ℝ) (hℓ : 0 < ℓ) (f : 𝓢(V, E)) (x : V) :
    dilate ℓ hℓ f x = ℓ • f (ℓ⁻¹ • x) := by
  simp [dilate]

theorem hasCompactSupport_dilate {f : 𝓢(V, E)} (hf : HasCompactSupport f) (ℓ : ℝ)
    (hℓ : 0 < ℓ) : HasCompactSupport (dilate ℓ hℓ f) := by
  have e : ⇑(dilate ℓ hℓ f) = (ℓ • ·) ∘ fun y ↦ f (ℓ⁻¹ • y) := funext (dilate_apply ℓ hℓ f)
  rw [e]
  exact (hf.comp_smul (inv_ne_zero hℓ.ne')).comp_left (smul_zero ℓ)

end SchwartzMap
