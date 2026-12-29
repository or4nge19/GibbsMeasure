/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The analytic implicit function theorem

Over `𝕜 = ℝ` or `ℂ`, let `E₁`, `E₂`, `F` be Banach spaces and `f : E₁ × E₂ → F` analytic at `u`
with invertible partial derivative `∂₂f(u) : E₂ →L[𝕜] F`. The implicit function `ψ` with
`ψ u.1 = u.2` and `f (x, ψ x) = f u` near `u.1` is analytic at `u.1`. Over `ℂ` this is the
holomorphic implicit function theorem, over `ℝ` the real-analytic one.

Mathlib proves the `C^n` implicit function theorem for every `n : ℕ∞ω`
(`ContDiffAt.contDiffAt_implicitFunction`), and `C^ω` is analyticity in complete spaces
(`ContDiffAt.analyticAt`, `AnalyticAt.contDiffAt`); this file records the case `n = ω` for the
three forms of Mathlib's implicit function:

* `ImplicitFunctionData.analyticAt_implicitFunction`: the general form;
* `HasStrictFDerivAt.analyticAt_implicitFunctionOfProdDomain`: domain a product;
* `ContDiffAt.analyticAt_implicitFunction`: the familiar form;
* `AnalyticAt.exists_implicitFunction`: the statement as an existence theorem.

`AnalyticAt.exists_analyticAt_fderiv_eq_zero` is the analytic dependence of a nondegenerate
critical point on parameters: if `y ↦ g (u.1, y)` has a critical point at `u.2` whose second
derivative `E₂ →L[𝕜] (E₂ →L[𝕜] F)` is invertible, then the critical point continues to an analytic
function `ψ` of the parameter, and near `u` the critical points of `y ↦ g (x, y)` are exactly the
points `(x, ψ x)`. This is the implicit function theorem for the partial derivative `∂₂g`.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

variable {𝕜 : Type*} [RCLike 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

namespace ImplicitFunctionData

/-- **Analytic implicit function theorem**, general form: if the two functions of an implicit
function datum are analytic at its base point, the implicit function is analytic there. -/
theorem analyticAt_implicitFunction (φ : ImplicitFunctionData 𝕜 E₁ E₂ F)
    (hl : AnalyticAt 𝕜 φ.leftFun φ.pt) (hr : AnalyticAt 𝕜 φ.rightFun φ.pt) :
    AnalyticAt 𝕜 φ.implicitFunction.uncurry (φ.prodFun φ.pt) :=
  (φ.contDiffAt_implicitFunction (n := ω) hl.contDiffAt hr.contDiffAt (by simp)).analyticAt

end ImplicitFunctionData

namespace HasStrictFDerivAt

variable {u : E₁ × E₂} {f : E₁ × E₂ → F} {f'u : E₁ × E₂ →L[𝕜] F}

/-- **Analytic implicit function theorem**, domain a product: if `f` is analytic at `u` and its
partial derivative in the second variable is invertible, the implicit function is analytic. -/
theorem analyticAt_implicitFunctionOfProdDomain (dfu : HasStrictFDerivAt f f'u u)
    (if₂u : (f'u ∘L .inr 𝕜 E₁ E₂).IsInvertible) (hf : AnalyticAt 𝕜 f u) :
    AnalyticAt 𝕜 (dfu.implicitFunctionOfProdDomain if₂u) u.1 := by
  obtain rfl := dfu.hasFDerivAt.fderiv
  have h := ((hf.contDiffAt (n := ω)).contDiffAt_implicitFunction (by simp) if₂u).analyticAt
  rwa [ContDiffAt.implicitFunction_def] at h

end HasStrictFDerivAt

namespace ContDiffAt

variable {u : E₁ × E₂} {f : E₁ × E₂ → F} {n : ℕ∞ω}

/-- **Analytic implicit function theorem**: the implicit function of an implicit equation that is
analytic at `u` is analytic at `u.1`, whatever smoothness class it was built from. -/
theorem analyticAt_implicitFunction (cdf : ContDiffAt 𝕜 n f u) (pn : n ≠ 0)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) (hf : AnalyticAt 𝕜 f u) :
    AnalyticAt 𝕜 (cdf.implicitFunction pn if₂) u.1 := by
  rw [cdf.implicitFunction_def]
  exact (cdf.hasStrictFDerivAt_fderiv pn).analyticAt_implicitFunctionOfProdDomain if₂ hf

end ContDiffAt

namespace AnalyticAt

variable {u : E₁ × E₂} {f : E₁ × E₂ → F}

/-- **Analytic implicit function theorem.** If `f : E₁ × E₂ → F` is analytic at `u` and its
partial derivative `∂₂f(u)` is invertible, there is a function `ψ`, analytic at `u.1`, with
`ψ u.1 = u.2`, strict derivative `-(∂₂f(u))⁻¹ ∘ ∂₁f(u)` at `u.1`, and `f (x, ψ x) = f u` near
`u.1`; near `u`, the level set `{f = f u}` is the graph of `ψ`. -/
theorem exists_implicitFunction (hf : AnalyticAt 𝕜 f u)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    ∃ ψ : E₁ → E₂, ψ u.1 = u.2 ∧ AnalyticAt 𝕜 ψ u.1 ∧
      HasStrictFDerivAt ψ
        (-(fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).inverse ∘L (fderiv 𝕜 f u ∘L .inl 𝕜 E₁ E₂)) u.1 ∧
      (∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u) ∧ ∀ᶠ v in 𝓝 u, f v = f u ↔ ψ v.1 = v.2 := by
  have cdf : ContDiffAt 𝕜 ω f u := hf.contDiffAt
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨cdf.implicitFunction pn if₂, cdf.implicitFunction_apply_self pn if₂,
    cdf.analyticAt_implicitFunction pn if₂ hf, cdf.hasStrictFDerivAt_implicitFunction pn if₂,
    cdf.eventually_apply_implicitFunction pn if₂,
    cdf.eventually_apply_eq_iff_implicitFunction pn if₂⟩

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Near a point where `g` is analytic, the partial derivative of `g` in the second variable is
the restriction of the full derivative. -/
theorem eventually_fderiv_partial_eq {g : E₁ × E₂ → F} (hg : AnalyticAt 𝕜 g u) :
    ∀ᶠ p in 𝓝 u, fderiv 𝕜 (fun y ↦ g (p.1, y)) p.2 = fderiv 𝕜 g p ∘L .inr 𝕜 E₁ E₂ := by
  filter_upwards [hg.eventually_analyticAt] with p hp
  have h := hp.differentiableAt.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := 𝕜) p.1 p.2)
  exact h.fderiv

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- The partial derivative in the second variable of a function analytic at `u` is analytic
at `u`. -/
theorem fderiv_partial {g : E₁ × E₂ → F} (hg : AnalyticAt 𝕜 g u) :
    AnalyticAt 𝕜 (fun p : E₁ × E₂ ↦ fderiv 𝕜 (fun y ↦ g (p.1, y)) p.2) u := by
  have h : AnalyticAt 𝕜 (fun p ↦ fderiv 𝕜 g p ∘L .inr 𝕜 E₁ E₂) u :=
    ((ContinuousLinearMap.compL 𝕜 E₂ (E₁ × E₂) F).flip
      (.inr 𝕜 E₁ E₂)).analyticAt _ |>.comp hg.fderiv
  exact h.congr (hg.eventually_fderiv_partial_eq.mono fun _ hp ↦ hp.symm)

/-- **Analytic dependence of a nondegenerate critical point on parameters.** Let `g` be analytic
at `u`, let `u.2` be a critical point of `y ↦ g (u.1, y)` whose second derivative
`E₂ →L[𝕜] (E₂ →L[𝕜] F)` is invertible. Then there is `ψ`, analytic at `u.1` with
`ψ u.1 = u.2`, such that `ψ x` is a critical point of `y ↦ g (x, y)` for `x` near `u.1`, and near
`u` these are the only critical points. Over `ℂ`, the critical point depends holomorphically on
the parameter. -/
theorem exists_analyticAt_fderiv_eq_zero {g : E₁ × E₂ → F} (hg : AnalyticAt 𝕜 g u)
    (hu : fderiv 𝕜 (fun y ↦ g (u.1, y)) u.2 = 0)
    (hnd : (fderiv 𝕜 (fderiv 𝕜 fun y ↦ g (u.1, y)) u.2).IsInvertible) :
    ∃ ψ : E₁ → E₂, ψ u.1 = u.2 ∧ AnalyticAt 𝕜 ψ u.1 ∧
      (∀ᶠ x in 𝓝 u.1, fderiv 𝕜 (fun y ↦ g (x, y)) (ψ x) = 0) ∧
      ∀ᶠ p in 𝓝 u, fderiv 𝕜 (fun y ↦ g (p.1, y)) p.2 = 0 ↔ ψ p.1 = p.2 := by
  set Φ : E₁ × E₂ → E₂ →L[𝕜] F := fun p ↦ fderiv 𝕜 (fun y ↦ g (p.1, y)) p.2 with hΦ
  have hΦa : AnalyticAt 𝕜 Φ u := hg.fderiv_partial
  have hΦ₂ : fderiv 𝕜 Φ u ∘L .inr 𝕜 E₁ E₂ = fderiv 𝕜 (fderiv 𝕜 fun y ↦ g (u.1, y)) u.2 := by
    have h := hΦa.differentiableAt.hasFDerivAt.comp u.2
      (hasFDerivAt_prodMk_right (𝕜 := 𝕜) u.1 u.2)
    exact h.fderiv.symm
  obtain ⟨ψ, hψu, hψa, -, hψ, hψiff⟩ := hΦa.exists_implicitFunction (hΦ₂ ▸ hnd)
  have hΦu : Φ u = 0 := hu
  refine ⟨ψ, hψu, hψa, ?_, ?_⟩
  · filter_upwards [hψ] with x hx
    rw [hΦu] at hx
    exact hx
  · filter_upwards [hψiff] with p hp
    rw [hΦu] at hp
    exact hp

end AnalyticAt
