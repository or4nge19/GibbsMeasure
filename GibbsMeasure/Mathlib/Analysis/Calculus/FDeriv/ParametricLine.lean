/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Constructions

/-!
# Derivatives along lines, depending on a parameter

* `continuousAt_fderiv_apply_of_analyticAt`: for `G` analytic at `(p₀, 0)`, the derivative of
  `G (p, ·)` at `0` in the direction `Y` is jointly continuous in `(p, Y)` at every `(p₀, Y₀)`.
* `continuous_deriv_deriv_of_analyticOnNhd`: for `Φ` analytic on `P × ℝ`, the second derivative
  at `0` of `t ↦ Φ (p, t)` is continuous in `p`.
* `deriv_deriv_comp_mul_left`: `(d/dt)² g (s t) |₀ = s² (d/dt)² g |₀`, with no hypothesis; its
  field form `fderiv_fderiv_comp_smul`: `D²(f (c • ·))(x) = c² D²f(c x)` over any nontrivially
  normed field, with no hypothesis on `f`, and with a prefactor
  `fderiv_fderiv_const_smul_comp_smul`: `D²(a f (c • ·))(x) = a c² D²f(c x)` (the rescaling of a
  lattice action to mesh `η`).
-/

@[expose] public section

open Filter Topology

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The derivative in the second variable is jointly continuous** in the parameter and the
direction: for `G` analytic at `(p₀, 0)`, `(p, Y) ↦ D(G (p, ·))(0) Y` is continuous at `(p₀, Y₀)`.
It is the derivative at `τ = 0` of the analytic function `(p, Y, τ) ↦ G (p, τ Y)`. -/
theorem continuousAt_fderiv_apply_of_analyticAt [CompleteSpace F] {G : P × E → F} {p₀ : P}
    (hG : AnalyticAt ℝ G (p₀, 0)) (Y₀ : E) :
    ContinuousAt (fun z : P × E ↦ fderiv ℝ (fun Z ↦ G (z.1, Z)) 0 z.2) (p₀, Y₀) := by
  set Ψ : P × E × ℝ → F := fun w ↦ G (w.1, w.2.2 • w.2.1) with hΨdef
  have hlin : AnalyticAt ℝ (fun w : P × E × ℝ ↦ ((w.1, w.2.2 • w.2.1) : P × E)) (p₀, Y₀, 0) :=
    analyticAt_fst.prod
      ((((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ P (E × ℝ))).analyticAt
        _).smul (((ContinuousLinearMap.fst ℝ E ℝ).comp
          (ContinuousLinearMap.snd ℝ P (E × ℝ))).analyticAt _))
  have hΨ : AnalyticAt ℝ Ψ (p₀, Y₀, 0) :=
    hG.comp_of_eq (f := fun w : P × E × ℝ ↦ ((w.1, w.2.2 • w.2.1) : P × E)) hlin (by simp)
  have hemb : Continuous fun z : P × E ↦ ((z.1, z.2, (0 : ℝ)) : P × E × ℝ) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hcont : ContinuousAt (fun z : P × E ↦ fderiv ℝ Ψ (z.1, z.2, 0) (0, 0, 1)) (p₀, Y₀) :=
    (hΨ.fderiv.continuousAt.comp_of_eq hemb.continuousAt rfl).clm_apply continuousAt_const
  refine hcont.congr ?_
  have hG' : ∀ᶠ z : P × E in 𝓝 (p₀, Y₀), AnalyticAt ℝ G (z.1, 0) :=
    ((continuous_fst.prodMk continuous_const).tendsto' (p₀, Y₀) (p₀, (0 : E)) rfl).eventually
      hG.eventually_analyticAt
  have hΨ' : ∀ᶠ z : P × E in 𝓝 (p₀, Y₀), AnalyticAt ℝ Ψ (z.1, z.2, 0) :=
    (hemb.tendsto (p₀, Y₀)).eventually hΨ.eventually_analyticAt
  filter_upwards [hG', hΨ'] with z hz hz'
  have h₁ : HasDerivAt (fun τ : ℝ ↦ G (z.1, τ • z.2))
      (fderiv ℝ (fun Z ↦ G (z.1, Z)) 0 z.2) 0 := by
    have hd : HasFDerivAt (fun Z ↦ G (z.1, Z)) (fderiv ℝ (fun Z ↦ G (z.1, Z)) 0)
        ((0 : ℝ) • z.2) := by
      rw [zero_smul]
      exact (hz.differentiableAt.comp (0 : E)
        (hasFDerivAt_prodMk_right z.1 (0 : E)).differentiableAt).hasFDerivAt
    have hτ : HasDerivAt (fun τ : ℝ ↦ τ • z.2) z.2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z.2
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd hτ
  have h₂ : HasDerivAt (fun τ : ℝ ↦ Ψ (z.1, z.2, τ)) (fderiv ℝ Ψ (z.1, z.2, 0) (0, 0, 1)) 0 := by
    have hτ : HasDerivAt (fun τ : ℝ ↦ ((z.1, z.2, τ) : P × E × ℝ)) (0, 0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) z.1).prodMk ((hasDerivAt_const (0 : ℝ) z.2).prodMk
        (hasDerivAt_id (0 : ℝ)))
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hz'.differentiableAt.hasFDerivAt hτ
  exact (h₁.unique h₂).symm

/-- **The second derivative along the last variable is continuous in the parameter** for a
function analytic everywhere: it is `D²Φ (p, 0) ((0, 1), (0, 1))`. -/
theorem continuous_deriv_deriv_of_analyticOnNhd [CompleteSpace F] {Φ : P × ℝ → F}
    (hΦ : AnalyticOnNhd ℝ Φ Set.univ) :
    Continuous fun p ↦ deriv (deriv fun t ↦ Φ (p, t)) 0 := by
  have h₁ : AnalyticOnNhd ℝ (fderiv ℝ Φ) Set.univ := hΦ.fderiv
  have h₂ : AnalyticOnNhd ℝ (fderiv ℝ (fderiv ℝ Φ)) Set.univ := h₁.fderiv
  have key : ∀ p : P, deriv (deriv fun t ↦ Φ (p, t)) 0 =
      fderiv ℝ (fderiv ℝ Φ) (p, 0) (0, 1) (0, 1) := by
    intro p
    have hline (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ ((p, τ) : P × ℝ)) (0, 1) t :=
      (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
    have hd : deriv (fun t ↦ Φ (p, t)) = fun t ↦ fderiv ℝ Φ (p, t) (0, 1) := funext fun t ↦
      (HasFDerivAt.comp_hasDerivAt t (hΦ (p, t) trivial).differentiableAt.hasFDerivAt
        (hline t)).deriv
    rw [hd]
    have h := (HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h₁ (p, 0) trivial).differentiableAt.hasFDerivAt (hline 0)).clm_apply
        (hasDerivAt_const (0 : ℝ) ((0, 1) : P × ℝ))
    have h' := h.deriv
    simp only [Function.comp_apply, map_zero, add_zero] at h'
    exact h'
  simp only [key]
  have hc : Continuous (fderiv ℝ (fderiv ℝ Φ)) :=
    continuousOn_univ.1 h₂.continuousOn
  exact ((hc.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).clm_apply
    continuous_const

/-- **Second derivatives along rescaled lines**: `(d/dt)² g (s t) |₀ = s² (d/dt)² g |₀`. -/
theorem deriv_deriv_comp_mul_left (g : ℝ → F) (s : ℝ) :
    deriv (deriv fun t ↦ g (s * t)) 0 = s ^ 2 • deriv (deriv g) 0 := by
  have h : deriv (fun t ↦ g (s * t)) = fun t ↦ s • deriv g (s * t) :=
    funext fun t ↦ deriv_comp_mul_left s g t
  rw [h, deriv_fun_const_smul_field]
  have h' := deriv_comp_mul_left s (deriv g) 0
  simp only [mul_zero] at h'
  change s • deriv (fun t ↦ deriv g (s * t)) 0 = _
  rw [h', smul_smul, sq]

/-- **Second derivatives of a rescaled map**: `D²(f (c • ·))(x) = c² D²f(c x)`, with no hypothesis
on `f` (the field form of `deriv_deriv_comp_mul_left`, from `fderiv_comp_smul`). -/
theorem fderiv_fderiv_comp_smul {𝕜 E' F' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (f : E' → F') (c : 𝕜) (x : E') :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ f (c • y)) x = c ^ 2 • fderiv 𝕜 (fderiv 𝕜 f) (c • x) := by
  have h : (fderiv 𝕜 fun y ↦ f (c • y)) = c • fun y ↦ fderiv 𝕜 f (c • y) :=
    funext fun y ↦ fderiv_comp_smul c
  have h' : fderiv 𝕜 (c • fun y ↦ fderiv 𝕜 f (c • y)) =
      c • fderiv 𝕜 (fun y ↦ fderiv 𝕜 f (c • y)) :=
    fderiv_const_smul_field (F := E' →L[𝕜] F') (f := fun y ↦ fderiv 𝕜 f (c • y)) c
  rw [h, h', Pi.smul_apply, fderiv_comp_smul, smul_smul, sq]

/-- **Second derivatives of a rescaled map with a prefactor**:
`D²(a f (c • ·))(x) = a c² D²f(c x)`, with no hypothesis on `f` (`fderiv_fderiv_comp_smul`). -/
theorem fderiv_fderiv_const_smul_comp_smul {𝕜 E' F' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (f : E' → F') (a c : 𝕜) (x : E') :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ a • f (c • y)) x =
      (a * c ^ 2) • fderiv 𝕜 (fderiv 𝕜 f) (c • x) := by
  have h₁ : fderiv 𝕜 (a • fun y ↦ f (c • y)) = a • fderiv 𝕜 (fun y ↦ f (c • y)) :=
    fderiv_const_smul_field a
  have h₂ : fderiv 𝕜 (a • fderiv 𝕜 fun y ↦ f (c • y)) =
      a • fderiv 𝕜 (fderiv 𝕜 fun y ↦ f (c • y)) :=
    fderiv_const_smul_field (F := E' →L[𝕜] F') (f := fderiv 𝕜 fun y ↦ f (c • y)) a
  change fderiv 𝕜 (fderiv 𝕜 (a • fun y ↦ f (c • y))) x = _
  rw [h₁, h₂, Pi.smul_apply, fderiv_fderiv_comp_smul, smul_smul]
