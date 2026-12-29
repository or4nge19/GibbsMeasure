/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The derivative of a composition with a left-invertible continuous linear map

`ContinuousLinearEquiv.comp_fderiv` for a continuous linear map `P` with a continuous linear left
inverse `Q`: `fderiv 𝕜 (P ∘ f) x = P ∘ fderiv 𝕜 f x` with no differentiability hypothesis
(`ContinuousLinearMap.comp_fderiv_of_leftInverse`): `P ∘ f` is differentiable at `x` iff `f` is,
and both sides vanish otherwise. The lemma avoids the continuous linear equivalence of operator
spaces whose instances need not be syntactically those of the operator norm. With it, the second
derivatives of two functions agreeing near `x` up to continuous linear equivalences of the source
and the target are intertwined (`fderiv_fderiv_comp_equiv_of_eventuallyEq`).
-/

@[expose] public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The derivative of `P ∘ f` for a left-invertible continuous linear map `P`**:
`fderiv 𝕜 (P ∘ f) x = P ∘ fderiv 𝕜 f x`, with no differentiability hypothesis. -/
theorem ContinuousLinearMap.comp_fderiv_of_leftInverse {P : F →L[𝕜] G} {Q : G →L[𝕜] F}
    (hQP : Function.LeftInverse Q P) (f : E → F) (x : E) :
    fderiv 𝕜 (P ∘ f) x = P.comp (fderiv 𝕜 f x) := by
  by_cases hf : DifferentiableAt 𝕜 f x
  · exact (P.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  · have hPf : ¬DifferentiableAt 𝕜 (P ∘ f) x := fun h ↦ hf <| by
      have h' := Q.differentiableAt.comp x h
      have e : (Q ∘ P ∘ f) = f := funext fun y ↦ hQP (f y)
      rwa [e] at h'
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hPf,
      ContinuousLinearMap.comp_zero]

variable {E₀ E₁ F₀ F₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₁] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [NormedAddCommGroup F₁]
  [NormedSpace 𝕜 F₁]

/-- **The second derivatives of functions agreeing near `x` up to equivalences**: if
`F ∘ Ψ = Φ ∘ G` near `x`, then `d²F(Ψ x)(Ψ B₁, Ψ B₂) = Φ (d²G(x)(B₁, B₂))`, with no
differentiability hypothesis (`ContinuousLinearEquiv.comp_fderiv`, `comp_right_fderiv` and
`ContinuousLinearMap.comp_fderiv_of_leftInverse` for the composition operators). -/
theorem fderiv_fderiv_comp_equiv_of_eventuallyEq (Ψ : E₀ ≃L[𝕜] E₁) (Φ : F₀ ≃L[𝕜] F₁)
    {F : E₁ → F₁} {G : E₀ → F₀} {x : E₀} (hev : F ∘ Ψ =ᶠ[nhds x] Φ ∘ G) (B₁ B₂ : E₀) :
    fderiv 𝕜 (fderiv 𝕜 F) (Ψ x) (Ψ B₁) (Ψ B₂) = Φ (fderiv 𝕜 (fderiv 𝕜 G) x B₁ B₂) := by
  let P : (E₁ →L[𝕜] F₁) →L[𝕜] (E₀ →L[𝕜] F₁) :=
    (ContinuousLinearMap.compL 𝕜 E₀ E₁ F₁).flip (Ψ : E₀ →L[𝕜] E₁)
  let Q : (E₀ →L[𝕜] F₁) →L[𝕜] (E₁ →L[𝕜] F₁) :=
    (ContinuousLinearMap.compL 𝕜 E₁ E₀ F₁).flip (Ψ.symm : E₁ →L[𝕜] E₀)
  have hQP : Function.LeftInverse Q P := fun T ↦ ContinuousLinearMap.ext fun B ↦ by simp [P, Q]
  let P' : (E₀ →L[𝕜] F₀) →L[𝕜] (E₀ →L[𝕜] F₁) :=
    ContinuousLinearMap.compL 𝕜 E₀ F₀ F₁ (Φ : F₀ →L[𝕜] F₁)
  let Q' : (E₀ →L[𝕜] F₁) →L[𝕜] (E₀ →L[𝕜] F₀) :=
    ContinuousLinearMap.compL 𝕜 E₀ F₁ F₀ (Φ.symm : F₁ →L[𝕜] F₀)
  have hQP' : Function.LeftInverse Q' P' := fun T ↦
    ContinuousLinearMap.ext fun B ↦ by simp [P', Q']
  have h1 : fderiv 𝕜 (F ∘ Ψ) = P ∘ fderiv 𝕜 F ∘ Ψ := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  have h2 : fderiv 𝕜 (Φ ∘ G) = P' ∘ fderiv 𝕜 G := by
    funext y
    rw [Function.comp_apply, ContinuousLinearEquiv.comp_fderiv]
    rfl
  have key := (hev.fderiv (𝕜 := 𝕜)).fderiv_eq (𝕜 := 𝕜)
  rw [h1, h2, ContinuousLinearMap.comp_fderiv_of_leftInverse hQP,
    ContinuousLinearEquiv.comp_right_fderiv (𝕜 := 𝕜) (iso := Ψ),
    ContinuousLinearMap.comp_fderiv_of_leftInverse hQP'] at key
  have e := congrArg (fun T : E₀ →L[𝕜] E₀ →L[𝕜] F₁ ↦ T B₁ B₂) key
  simpa [P, P'] using e
