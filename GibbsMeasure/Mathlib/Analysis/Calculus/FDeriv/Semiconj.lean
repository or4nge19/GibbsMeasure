/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.RCLike.Basic

/-!
# Derivatives of functions semiconjugated by antilinear involutions

For `𝕜 = ℝ` or `ℂ`, an **antilinear involution** of a normed `𝕜`-space is a continuous real-linear
involution `σ` with `σ (c • v) = conj c • σ v`: entrywise or pointwise conjugation, the adjoint of
matrices, `starL' ℝ`. If `f₁ ∘ σ = τ ∘ f₂` near `x` for antilinear involutions `σ`, `τ`, then the
Fréchet derivatives over `𝕜` are semiconjugated as well:

* `fderiv_apply_semiconj`: `fderiv 𝕜 f₁ (σ x) (σ v) = τ (fderiv 𝕜 f₂ x v)` — if `f₂` is
  differentiable at `x`, the real chain rule gives `f₁` the real derivative `τ ∘ f₂' ∘ σ` at `σ x`,
  which is `𝕜`-linear (`semiconjCLM`), so `f₁` is `𝕜`-differentiable there with that derivative;
  otherwise neither is differentiable (by symmetry) and both derivatives are `0`;
* `fderiv_fderiv_apply_semiconj`: the second derivatives, when `f₁ ∘ σ = τ ∘ f₂` near `x`:
  `D²f₁(σ x) (σ w) (σ v) = τ (D²f₂(x) w v)` (the first derivatives are semiconjugated by the
  real-linear antilinear involution `semiconjCLML` of `E →L[𝕜] F`, `T ↦ τ ∘ T ∘ σ`); at
  `f₁ = f₂ = f` and `σ x = x`, `D²f(x) (σ w) (σ v) = τ (D²f(x) w v)`.

No differentiability hypothesis: the statements hold for the total `fderiv` (`0` off the
differentiability set), which is how the one-step charts and background systems of the lattice
renormalisation step are defined. Consumer: the conjugation reality of the regional forms at the
trivial pair (YM3_main.tex @5d883a6, (II-45-65), L59285–59286).
-/

@[expose] public section

open Filter Topology

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] {σ : E →L[ℝ] E} {τ : F →L[ℝ] F}

/-- **The `𝕜`-linear map `τ ∘ T ∘ σ`** for antilinear `σ`, `τ` and `𝕜`-linear `T`. -/
def semiconjCLM (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) (T : E →L[𝕜] F) : E →L[𝕜] F where
  toFun v := τ (T (σ v))
  map_add' v w := by simp
  map_smul' c v := by
    simp only [hσ, map_smul, hτ, starRingEnd_self_apply, RingHom.id_apply]
  cont := τ.continuous.comp (T.continuous.comp σ.continuous)

omit [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F] in
theorem semiconjCLM_apply (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) (T : E →L[𝕜] F) (v : E) :
    semiconjCLM hσ hτ T v = τ (T (σ v)) :=
  rfl

/-- **The real chain rule across the semiconjugation**: if `f₁ ∘ σ = τ ∘ f₂` near `y` and `f₂` is
`𝕜`-differentiable at `y`, then `f₁` is `𝕜`-differentiable at `σ y` with derivative
`τ ∘ f₂'(y) ∘ σ`. -/
theorem hasFDerivAt_semiconj (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) (hσi : Function.Involutive σ)
    {f₁ f₂ : E → F} {y : E} (h : ∀ᶠ z in 𝓝 y, f₁ (σ z) = τ (f₂ z))
    (hd : DifferentiableAt 𝕜 f₂ y) :
    HasFDerivAt f₁ (semiconjCLM hσ hτ (fderiv 𝕜 f₂ y)) (σ y) := by
  have h1 : HasFDerivAt (fun z ↦ τ (f₂ z)) (τ.comp ((fderiv 𝕜 f₂ y).restrictScalars ℝ)) y :=
    τ.hasFDerivAt.comp y (hd.hasFDerivAt.restrictScalars ℝ)
  have h2 : HasFDerivAt (fun z ↦ f₁ (σ z)) (τ.comp ((fderiv 𝕜 f₂ y).restrictScalars ℝ)) y :=
    h1.congr_of_eventuallyEq h
  have h2' : HasFDerivAt (fun z ↦ f₁ (σ z)) (τ.comp ((fderiv 𝕜 f₂ y).restrictScalars ℝ))
      (σ (σ y)) := by
    rw [hσi y]
    exact h2
  have h3 : HasFDerivAt (fun z ↦ f₁ (σ (σ z)))
      ((τ.comp ((fderiv 𝕜 f₂ y).restrictScalars ℝ)).comp σ) (σ y) :=
    h2'.comp (σ y) σ.hasFDerivAt
  have h4 : HasFDerivAt f₁ ((τ.comp ((fderiv 𝕜 f₂ y).restrictScalars ℝ)).comp σ) (σ y) :=
    h3.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [hσi z])
  exact hasFDerivAt_of_restrictScalars ℝ h4 (ContinuousLinearMap.ext fun v ↦ rfl)

/-- **Derivatives are semiconjugated**: if `f₁ ∘ σ = τ ∘ f₂` near `x` for antilinear involutions
`σ`, `τ`, then `fderiv 𝕜 f₁ (σ x) (σ v) = τ (fderiv 𝕜 f₂ x v)`, for the total `fderiv` (`0` where
not differentiable: `f₁` is differentiable at `σ x` iff `f₂` is at `x`). -/
theorem fderiv_apply_semiconj (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) (hσi : Function.Involutive σ)
    (hτi : Function.Involutive τ) {f₁ f₂ : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, f₁ (σ y) = τ (f₂ y)) (v : E) :
    fderiv 𝕜 f₁ (σ x) (σ v) = τ (fderiv 𝕜 f₂ x v) := by
  by_cases hd : DifferentiableAt 𝕜 f₂ x
  · rw [(hasFDerivAt_semiconj hσ hτ hσi h hd).fderiv, semiconjCLM_apply, hσi v]
  · have h' : ∀ᶠ z in 𝓝 (σ x), f₂ (σ z) = τ (f₁ z) := by
      have hc : Tendsto σ (𝓝 (σ x)) (𝓝 x) := by
        have := σ.continuous.tendsto (σ x)
        rwa [hσi x] at this
      filter_upwards [hc.eventually h] with z hz
      rw [hσi z] at hz
      rw [hz, hτi]
    have hd' : ¬ DifferentiableAt 𝕜 f₁ (σ x) := fun hd1 ↦ by
      have := (hasFDerivAt_semiconj hσ hτ hσi h' hd1).differentiableAt
      rw [hσi x] at this
      exact hd this
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']
    simp

omit [IsScalarTower ℝ 𝕜 E] in
/-- **The semiconjugation of `𝕜`-linear maps as a real continuous linear map**
`T ↦ τ ∘ T ∘ σ` (`semiconjCLM`), of norm at most `‖τ‖ ‖σ‖`. -/
noncomputable def semiconjCLML (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) : (E →L[𝕜] F) →L[ℝ] (E →L[𝕜] F) :=
  LinearMap.mkContinuous
    { toFun := semiconjCLM hσ hτ
      map_add' := fun T T' ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [semiconjCLM_apply, _root_.add_apply, map_add]
      map_smul' := fun r T ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [semiconjCLM_apply, _root_.smul_apply, map_smul,
          RingHom.id_apply] }
    (‖τ‖ * ‖σ‖) fun T ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖τ (T (σ v))‖ ≤ ‖τ‖ * ‖σ‖ * ‖T‖ * ‖v‖
      calc ‖τ (T (σ v))‖ ≤ ‖τ‖ * (‖T‖ * (‖σ‖ * ‖v‖)) :=
            (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (σ.le_opNorm v) (norm_nonneg _)))
              (norm_nonneg _))
        _ = ‖τ‖ * ‖σ‖ * ‖T‖ * ‖v‖ := by ring

omit [IsScalarTower ℝ 𝕜 E] in
theorem semiconjCLML_apply (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) (T : E →L[𝕜] F) (v : E) :
    semiconjCLML hσ hτ T v = τ (T (σ v)) :=
  rfl

omit [IsScalarTower ℝ 𝕜 E] in
/-- The semiconjugation of `𝕜`-linear maps is antilinear. -/
theorem semiconjCLML_smul (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) (c : 𝕜) (T : E →L[𝕜] F) :
    semiconjCLML hσ hτ (c • T) = starRingEnd 𝕜 c • semiconjCLML hσ hτ T :=
  ContinuousLinearMap.ext fun v ↦ by
    simp only [semiconjCLML_apply, _root_.smul_apply, hτ]

omit [IsScalarTower ℝ 𝕜 E] in
/-- The semiconjugation of `𝕜`-linear maps by involutions is an involution. -/
theorem semiconjCLML_involutive (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) (hσi : Function.Involutive σ)
    (hτi : Function.Involutive τ) : Function.Involutive (semiconjCLML hσ hτ) :=
  fun T ↦ ContinuousLinearMap.ext fun v ↦ by simp only [semiconjCLML_apply, hσi v, hτi _]

/-- **Second derivatives are semiconjugated**: if `f₁ ∘ σ = τ ∘ f₂` near `x` for antilinear
involutions `σ`, `τ`, then
`fderiv 𝕜 (fderiv 𝕜 f₁) (σ x) (σ w) (σ v) = τ (fderiv 𝕜 (fderiv 𝕜 f₂) x w v)` for the total
second `fderiv`: the first derivatives are semiconjugated by `semiconjCLML` near `x`
(`fderiv_apply_semiconj`), hence so are their derivatives. At `f₁ = f₂ = f` and a fixed point
`σ x = x`: `D²f(x) (σ w) (σ v) = τ (D²f(x) w v)`. -/
theorem fderiv_fderiv_apply_semiconj (hσ : ∀ (c : 𝕜) v, σ (c • v) = starRingEnd 𝕜 c • σ v)
    (hτ : ∀ (c : 𝕜) w, τ (c • w) = starRingEnd 𝕜 c • τ w) (hσi : Function.Involutive σ)
    (hτi : Function.Involutive τ) {f₁ f₂ : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, f₁ (σ y) = τ (f₂ y)) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 f₁) (σ x) (σ w) (σ v) = τ (fderiv 𝕜 (fderiv 𝕜 f₂) x w v) := by
  have hg : ∀ᶠ y in 𝓝 x, fderiv 𝕜 f₁ (σ y) = semiconjCLML hσ hτ (fderiv 𝕜 f₂ y) := by
    filter_upwards [eventually_eventually_nhds.2 h] with y hy
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [semiconjCLML_apply, ← fderiv_apply_semiconj hσ hτ hσi hτi hy (σ u), hσi u]
  rw [fderiv_apply_semiconj hσ (semiconjCLML_smul hσ hτ) hσi
    (semiconjCLML_involutive hσ hτ hσi hτi) hg w, semiconjCLML_apply, hσi v]
