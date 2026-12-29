/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.Implicit
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Constrained critical points depending analytically on the constraint

Over `𝕜 = ℝ` or `ℂ`, let `f : E → 𝕜` and `g : E → F` be analytic. The critical points of `f` on
the level set `{g = b}` are, by the method of Lagrange multipliers, the critical points `(z, λ)`
of the Lagrangian `f z - λ (g z - b)` (`lagrangian`, its derivative `lagrangianDeriv`,
`hasFDerivAt_lagrangian`, `lagrangianDeriv_eq_zero_iff`: `f′(z) = λ ∘ g′(z)` and `g z = b`). At a
critical point `z₀` of `f` with multiplier `0` the second derivative of the Lagrangian is the
bordered Hessian `((h′, μ′), (h, μ)) ↦ f″(z₀) h′ h - μ′ (g′(z₀) h) - μ (g′(z₀) h′)`
(`borderedHessian`, `hasFDerivAt_lagrangianDeriv`); in finite dimensions it is invertible if
`g′(z₀)` is surjective and `f″(z₀)` is nondegenerate on `ker g′(z₀)`
(`isInvertible_borderedHessian`).

**Theorem** (`AnalyticAt.exists_constrainedCritical`). Under these conditions the constrained
critical point continues to an analytic function `b ↦ (z b, λ b)` of the level `b` near `g z₀`,
and near `(g z₀, z₀, 0)` it is the only constrained critical point with its multiplier. Over `ℂ`
this is a holomorphic family of complex critical points. It is the analytic implicit function
theorem (`AnalyticAt.exists_analyticAt_fderiv_eq_zero`) for the Lagrangian.

**Derivatives along lines.** The first and second derivatives in a direction `h` are those of
`t ↦ F (x + t h)` (`fderiv_apply_eq_of_hasDerivAt_line`,
`fderiv_fderiv_apply_eq_of_hasDerivAt_line`), and for complex derivatives also those along the
real line `t ∈ ℝ` (`fderiv_apply_eq_of_hasDerivAt_real_line`,
`fderiv_fderiv_apply_eq_of_hasDerivAt_real_line`). **Symmetries**: if `F ∘ σ = ρ ∘ F` near `Z`
then `F′(σ Z) ∘ σ = ρ ∘ F′(Z)`, for linear `σ`, `ρ` (`fderiv_apply_map_of_eventually_eq`) and,
for complex derivatives, real-linear ones such as complex conjugations
(`fderiv_apply_map_of_eventually_eq_real`).

**Invariance directions** (the Ward identity of research notes RS17 (45.11) and RS18 (R6.7), one
lemma). If `F` is constant along a curve with velocity `v`, then `F′(x) v = 0`
(`fderiv_apply_eq_zero_of_eventually_comp_curve_eq`). If `F′(y) (v y) = 0` near a critical point
`x₀`, then `F″(x₀) w (v x₀) = 0` (`fderiv_fderiv_apply_eq_zero_of_eventually_fderiv_apply_eq_zero`;
with a symmetric second derivative, `F″(x₀) (v x₀) = 0`,
`fderiv_fderiv_eq_zero_of_eventually_fderiv_apply_eq_zero`). For the Lagrangian at a constrained
critical point `f′(x₀) = ℓ ∘ g′(x₀)` with `f`, `g` infinitesimally invariant along `v`, the
Lagrangian Hessian `K = f″ - ℓ ∘ g″` annihilates `v x₀` (`fderiv_fderiv_lagrangian_apply_eq_zero`).
-/

@[expose] public section

open Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The Lagrangian** `f z - λ (g z - b)` of the problem of `f` on the level set `{g = b}`, as a
function of the level `b` and of the point `z` with its multiplier `λ`. -/
def lagrangian (f : E → 𝕜) (g : E → F) (p : F × (E × StrongDual 𝕜 F)) : 𝕜 :=
  f p.2.1 - p.2.2 (g p.2.1 - p.1)

/-- The derivative of the Lagrangian in `(z, λ)`:
`(h, μ) ↦ f′(z) h - λ (g′(z) h) - μ (g z - b)`. -/
noncomputable def lagrangianDeriv (f : E → 𝕜) (g : E → F) (b : F) (y : E × StrongDual 𝕜 F) :
    E × StrongDual 𝕜 F →L[𝕜] 𝕜 :=
  (fderiv 𝕜 f y.1 - y.2 ∘L fderiv 𝕜 g y.1) ∘L ContinuousLinearMap.fst 𝕜 E (StrongDual 𝕜 F) -
    ContinuousLinearMap.apply 𝕜 𝕜 (g y.1 - b) ∘L ContinuousLinearMap.snd 𝕜 E (StrongDual 𝕜 F)

@[simp]
theorem lagrangianDeriv_apply (f : E → 𝕜) (g : E → F) (b : F) (y : E × StrongDual 𝕜 F)
    (v : E × StrongDual 𝕜 F) :
    lagrangianDeriv f g b y v =
      fderiv 𝕜 f y.1 v.1 - y.2 (fderiv 𝕜 g y.1 v.1) - v.2 (g y.1 - b) := by
  simp [lagrangianDeriv]

theorem hasFDerivAt_lagrangian {f : E → 𝕜} {g : E → F} {b : F} {y : E × StrongDual 𝕜 F}
    (hf : DifferentiableAt 𝕜 f y.1) (hg : DifferentiableAt 𝕜 g y.1) :
    HasFDerivAt (fun y' ↦ lagrangian f g (b, y')) (lagrangianDeriv f g b y) y := by
  have h₁ : HasFDerivAt (fun y' : E × StrongDual 𝕜 F ↦ f y'.1)
      (fderiv 𝕜 f y.1 ∘L ContinuousLinearMap.fst 𝕜 E (StrongDual 𝕜 F)) y :=
    hf.hasFDerivAt.comp y hasFDerivAt_fst
  have h₂ := (hasFDerivAt_snd (p := y)).clm_apply
    ((hg.hasFDerivAt.comp y (hasFDerivAt_fst (p := y))).sub_const b)
  refine (h₁.sub h₂).congr_fderiv ?_
  ext v <;> simp [lagrangianDeriv]

/-- **The critical points of the Lagrangian are the constrained critical points**:
`f′(z) = λ ∘ g′(z)` and `g z = b`. -/
theorem lagrangianDeriv_eq_zero_iff {f : E → 𝕜} {g : E → F} {b : F} {y : E × StrongDual 𝕜 F} :
    lagrangianDeriv f g b y = 0 ↔ fderiv 𝕜 f y.1 = y.2 ∘L fderiv 𝕜 g y.1 ∧ g y.1 = b := by
  constructor
  · intro h
    refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ?_⟩
    · have := congrArg (fun T ↦ T (v, 0)) h
      simp only [lagrangianDeriv_apply, zero_apply, map_sub] at this
      simpa [sub_eq_zero] using this
    · refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun μ ↦ ?_)
      have := congrArg (fun T ↦ T (0, μ)) h
      simp only [lagrangianDeriv_apply, map_zero, sub_zero, zero_sub, neg_eq_zero, zero_apply]
        at this
      simpa using this
  · rintro ⟨h₁, h₂⟩
    ext v <;> simp [lagrangianDeriv, h₁, h₂]


/-- **The bordered Hessian** at a point `z` with multiplier `0`:
`((h′, μ′), (h, μ)) ↦ f″(z) h′ h - μ′ (g′(z) h) - μ (g′(z) h′)`. -/
noncomputable def borderedHessian (f : E → 𝕜) (g : E → F) (z : E) :
    E × StrongDual 𝕜 F →L[𝕜] E × StrongDual 𝕜 F →L[𝕜] 𝕜 :=
  let P := ContinuousLinearMap.fst 𝕜 E (StrongDual 𝕜 F)
  let Q : E × StrongDual 𝕜 F →L[𝕜] F →L[𝕜] 𝕜 := ContinuousLinearMap.snd 𝕜 E (StrongDual 𝕜 F)
  let mixed : E × StrongDual 𝕜 F →L[𝕜] E × StrongDual 𝕜 F →L[𝕜] 𝕜 :=
    Q.bilinearComp (ContinuousLinearMap.id 𝕜 _) (fderiv 𝕜 g z ∘L P)
  let H : E × StrongDual 𝕜 F →L[𝕜] E × StrongDual 𝕜 F →L[𝕜] 𝕜 :=
    (fderiv 𝕜 (fderiv 𝕜 f) z).bilinearComp P P
  let mixed' : E × StrongDual 𝕜 F →L[𝕜] E × StrongDual 𝕜 F →L[𝕜] 𝕜 := mixed.flip
  letI : Sub (E × StrongDual 𝕜 F →L[𝕜] E × StrongDual 𝕜 F →L[𝕜] 𝕜) :=
    ContinuousLinearMap.sub (M := E × StrongDual 𝕜 F) (M₂ := E × StrongDual 𝕜 F →L[𝕜] 𝕜)
      (σ₁₂ := RingHom.id 𝕜)
  H - mixed - mixed'

@[simp]
theorem borderedHessian_apply_apply (f : E → 𝕜) (g : E → F) (z : E)
    (v w : E × StrongDual 𝕜 F) :
    borderedHessian f g z v w =
      fderiv 𝕜 (fderiv 𝕜 f) z v.1 w.1 - v.2 (fderiv 𝕜 g z w.1) - w.2 (fderiv 𝕜 g z v.1) := by
  rfl

/-- The derivative of `lagrangianDeriv` at a point with multiplier `0` is the bordered
Hessian. -/
theorem hasFDerivAt_lagrangianDeriv {f : E → 𝕜} {g : E → F} {b : F} {z : E}
    (hf : DifferentiableAt 𝕜 (fderiv 𝕜 f) z) (hg : DifferentiableAt 𝕜 g z)
    (hg' : DifferentiableAt 𝕜 (fderiv 𝕜 g) z) :
    HasFDerivAt (lagrangianDeriv f g b) (borderedHessian f g z) (z, 0) := by
  have h₁ : HasFDerivAt (fun y : E × StrongDual 𝕜 F ↦ fderiv 𝕜 f y.1)
      (fderiv 𝕜 (fderiv 𝕜 f) z ∘L ContinuousLinearMap.fst 𝕜 E (StrongDual 𝕜 F)) (z, 0) :=
    hf.hasFDerivAt.comp (z, 0) hasFDerivAt_fst
  have h₂ := (hasFDerivAt_snd (p := ((z, 0) : E × StrongDual 𝕜 F))).clm_comp
    (hg'.hasFDerivAt.comp ((z, 0) : E × StrongDual 𝕜 F) hasFDerivAt_fst)
  have h₃ := ((h₁.sub h₂).clm_comp (hasFDerivAt_const (ContinuousLinearMap.fst 𝕜 E
    (StrongDual 𝕜 F)) ((z, 0) : E × StrongDual 𝕜 F)))
  have hu : HasFDerivAt (fun y : E × StrongDual 𝕜 F ↦ g y.1 - b)
      (fderiv 𝕜 g z ∘L ContinuousLinearMap.fst 𝕜 E (StrongDual 𝕜 F)) (z, 0) :=
    (hg.hasFDerivAt.comp ((z, 0) : E × StrongDual 𝕜 F) hasFDerivAt_fst).sub_const b
  let ev : F →L[𝕜] StrongDual 𝕜 F →L[𝕜] 𝕜 := NormedSpace.inclusionInDoubleDual 𝕜 F
  have hap : HasFDerivAt ev ev (g z - b) := by
    exact ContinuousLinearMap.hasFDerivAt (F := StrongDual 𝕜 F →L[𝕜] 𝕜) ev
  have h₅ := HasFDerivAt.comp (G := StrongDual 𝕜 F →L[𝕜] 𝕜) ((z, 0) : E × StrongDual 𝕜 F)
    hap hu
  have h₄ := h₅.clm_comp (hasFDerivAt_const (ContinuousLinearMap.snd 𝕜 E (StrongDual 𝕜 F))
    ((z, 0) : E × StrongDual 𝕜 F))
  refine (h₃.sub h₄).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [borderedHessian_apply_apply]
  simp [ev]

theorem finrank_strongDual [FiniteDimensional 𝕜 E] :
    Module.finrank 𝕜 (StrongDual 𝕜 E) = Module.finrank 𝕜 E := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := 𝕜)).finrank_eq]
  exact Subspace.dual_finrank_eq

/-- **The bordered Hessian is invertible** in finite dimensions if `g′(z)` is surjective and
`f″(z)` is nondegenerate on `ker g′(z)`. -/
theorem isInvertible_borderedHessian [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {f : E → 𝕜} {g : E → F} {z : E} (hsurj : Function.Surjective (fderiv 𝕜 g z))
    (hnd : ∀ h, fderiv 𝕜 g z h = 0 →
      (∀ h', fderiv 𝕜 g z h' = 0 → fderiv 𝕜 (fderiv 𝕜 f) z h h' = 0) → h = 0) :
    (borderedHessian f g z).IsInvertible := by
  set T := borderedHessian f g z
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun v hv ↦ ?_
    obtain ⟨h, μ⟩ := v
    have hT (w : E × StrongDual 𝕜 F) : T (h, μ) w = 0 := by rw [hv]; rfl
    have h₁ : fderiv 𝕜 g z h = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜)
      fun μ' ↦ by simpa [T] using hT (0, μ')
    have h₂ : h = 0 := hnd h h₁ fun h' hh' ↦ by simpa [T, hh'] using hT (h', 0)
    subst h₂
    refine Prod.ext rfl (ContinuousLinearMap.ext fun w ↦ ?_)
    obtain ⟨h', rfl⟩ := hsurj w
    simpa [T] using hT (h', 0)
  set e := LinearMap.linearEquivOfInjective T.toLinearMap hinj
    (by convert (finrank_strongDual (𝕜 := 𝕜) (E := E × StrongDual 𝕜 F)).symm)
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := LinearMap.toContinuousLinearMap e.symm.toLinearMap) ?_ ?_
  · exact ContinuousLinearMap.ext fun w ↦ e.apply_symm_apply w
  · exact ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v

theorem analyticAt_lagrangian {f : E → 𝕜} {g : E → F} {u : F × (E × StrongDual 𝕜 F)}
    (hf : AnalyticAt 𝕜 f u.2.1) (hg : AnalyticAt 𝕜 g u.2.1) : AnalyticAt 𝕜 (lagrangian f g) u := by
  have hsel : AnalyticAt 𝕜 (fun p : F × (E × StrongDual 𝕜 F) ↦ p.2.1) u :=
    ((ContinuousLinearMap.fst 𝕜 E (StrongDual 𝕜 F)).comp
      (ContinuousLinearMap.snd 𝕜 F (E × StrongDual 𝕜 F))).analyticAt u
  have hsel₂ : AnalyticAt 𝕜 (fun p : F × (E × StrongDual 𝕜 F) ↦ p.2.2) u :=
    ((ContinuousLinearMap.snd 𝕜 E (StrongDual 𝕜 F)).comp
      (ContinuousLinearMap.snd 𝕜 F (E × StrongDual 𝕜 F))).analyticAt u
  have hsel₃ : AnalyticAt 𝕜 (fun p : F × (E × StrongDual 𝕜 F) ↦ p.1) u :=
    (ContinuousLinearMap.fst 𝕜 F (E × StrongDual 𝕜 F)).analyticAt u
  have h₁ : AnalyticAt 𝕜 (fun p : F × (E × StrongDual 𝕜 F) ↦ f p.2.1) u :=
    AnalyticAt.comp (f := fun p : F × (E × StrongDual 𝕜 F) ↦ p.2.1) hf hsel
  have h₂ : AnalyticAt 𝕜 (fun p : F × (E × StrongDual 𝕜 F) ↦ (p.2.2, g p.2.1 - p.1)) u :=
    hsel₂.prod ((AnalyticAt.comp (f := fun p : F × (E × StrongDual 𝕜 F) ↦ p.2.1) hg hsel).sub
      hsel₃)
  have h₃ : AnalyticAt 𝕜 (fun p : F × (E × StrongDual 𝕜 F) ↦ p.2.2 (g p.2.1 - p.1)) u :=
    AnalyticAt.comp (f := fun p : F × (E × StrongDual 𝕜 F) ↦ (p.2.2, g p.2.1 - p.1))
      (ContinuousLinearMap.analyticAt_bilinear
        (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 F)) (u.2.2, g u.2.1 - u.1)) h₂
  exact h₁.sub h₃

/-! ### Derivatives along lines -/

section Line

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The derivative in a direction is the derivative along the line**: if `F` is differentiable
at `x` and `t ↦ F (x + t h)` has derivative `v` at `0`, then `F′(x) h = v`. -/
theorem fderiv_apply_eq_of_hasDerivAt_line {F : E → G} {x h : E} {v : G}
    (hF : DifferentiableAt 𝕜 F x) (hv : HasDerivAt (fun t : 𝕜 ↦ F (x + t • h)) v 0) :
    fderiv 𝕜 F x h = v := by
  have hl : HasDerivAt (fun t : 𝕜 ↦ x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const h).const_add x
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : 𝕜) hl (by simp)).unique hv

/-- **The second derivative in a direction is the second derivative along the line**: if `F` is
analytic at `x`, `t ↦ F (x + t h)` has derivative `φ′ t` near `0` and `φ′` has derivative `a`
at `0`, then `F″(x) h h = a`. -/
theorem fderiv_fderiv_apply_eq_of_hasDerivAt_line [CompleteSpace G] {F : E → G} {x h : E}
    {φ' : 𝕜 → G} {a : G} (hF : AnalyticAt 𝕜 F x)
    (hφ : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t : 𝕜 ↦ F (x + t • h)) (φ' t) t)
    (ha : HasDerivAt φ' a 0) : fderiv 𝕜 (fderiv 𝕜 F) x h h = a := by
  have hl (t : 𝕜) : HasDerivAt (fun t : 𝕜 ↦ x + t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hcont : ContinuousAt (fun t : 𝕜 ↦ x + t • h) 0 := (hl 0).continuousAt
  have hdiff : ∀ᶠ t in 𝓝 (0 : 𝕜), DifferentiableAt 𝕜 F (x + t • h) := by
    have h₀ : ∀ᶠ y in 𝓝 (x + (0 : 𝕜) • h), DifferentiableAt 𝕜 F y := by
      simpa using hF.eventually_analyticAt.mono fun y hy ↦ hy.differentiableAt
    exact hcont.eventually h₀
  have heq : φ' =ᶠ[𝓝 0] fun t ↦ fderiv 𝕜 F (x + t • h) h := by
    filter_upwards [hφ, hdiff] with t ht htd
    exact ht.unique (htd.hasFDerivAt.comp_hasDerivAt t (hl t))
  have hg : HasDerivAt (fun t : 𝕜 ↦ fderiv 𝕜 F (x + t • h)) (fderiv 𝕜 (fderiv 𝕜 F) x h) 0 :=
    hF.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : 𝕜) (hl 0) (by simp)
  have hgh := hg.clm_apply (hasDerivAt_const (0 : 𝕜) h)
  simp only [map_zero, add_zero] at hgh
  exact (ha.congr_of_eventuallyEq heq.symm).unique hgh |>.symm

/-- **Derivatives of a function with a linear symmetry**: if `F (σ W) = ρ (F W)` near `Z` for
continuous linear maps `σ`, `ρ` and `F` is differentiable at `Z` and `σ Z`, then
`F′(σ Z) (σ Y) = ρ (F′(Z) Y)`. -/
theorem fderiv_apply_map_of_eventually_eq {F : E → G} {Z : E} (σ : E →L[𝕜] E) (ρ : G →L[𝕜] G)
    (hF : DifferentiableAt 𝕜 F Z) (hF' : DifferentiableAt 𝕜 F (σ Z))
    (hsym : ∀ᶠ W in 𝓝 Z, F (σ W) = ρ (F W)) (Y : E) :
    fderiv 𝕜 F (σ Z) (σ Y) = ρ (fderiv 𝕜 F Z Y) := by
  have h₁ : HasFDerivAt (fun W ↦ F (σ W)) (fderiv 𝕜 F (σ Z) ∘L σ) Z :=
    hF'.hasFDerivAt.comp Z σ.hasFDerivAt
  have h₂ : HasFDerivAt (fun W ↦ ρ (F W)) (ρ ∘L fderiv 𝕜 F Z) Z :=
    ρ.hasFDerivAt.comp Z hF.hasFDerivAt
  have h := (h₁.congr_of_eventuallyEq (hsym.mono fun W hW ↦ hW.symm)).unique h₂
  simpa using congrArg (fun T ↦ T Y) h

end Line

/-! ### Complex derivatives along real lines -/

section RealLine

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G]
  [NormedSpace ℂ G]

/-- **A complex derivative in a direction is the derivative along the real line**: if `F` is
complex differentiable at `x` and `t ↦ F (x + t h)`, `t` real, has derivative `v` at `0`, then
`F′(x) h = v`. -/
theorem fderiv_apply_eq_of_hasDerivAt_real_line {F : E → G} {x h : E} {v : G}
    (hF : DifferentiableAt ℂ F x) (hv : HasDerivAt (fun t : ℝ ↦ F (x + t • h)) v 0) :
    fderiv ℂ F x h = v := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  exact ((hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by simp)).unique hv

/-- **A complex second derivative in a direction is the second derivative along the real
line**: if `F` is analytic at `x`, `t ↦ F (x + t h)`, `t` real, has derivative `φ′ t` near `0`
and `φ′` has derivative `a` at `0`, then `F″(x) h h = a`. -/
theorem fderiv_fderiv_apply_eq_of_hasDerivAt_real_line [CompleteSpace G] {F : E → G} {x h : E}
    {φ' : ℝ → G} {a : G} (hF : AnalyticAt ℂ F x)
    (hφ : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t : ℝ ↦ F (x + t • h)) (φ' t) t)
    (ha : HasDerivAt φ' a 0) : fderiv ℂ (fderiv ℂ F) x h h = a := by
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • h) 0 := (hl 0).continuousAt
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℂ F (x + t • h) := by
    have h₀ : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • h), DifferentiableAt ℂ F y := by
      simpa using hF.eventually_analyticAt.mono fun y hy ↦ hy.differentiableAt
    exact hcont.eventually h₀
  have heq : φ' =ᶠ[𝓝 0] fun t ↦ fderiv ℂ F (x + t • h) h := by
    filter_upwards [hφ, hdiff] with t ht htd
    have h₂ := (htd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hl t)
    exact ht.unique h₂
  have hg : HasDerivAt (fun t : ℝ ↦ fderiv ℂ F (x + t • h)) (fderiv ℂ (fderiv ℂ F) x h) 0 :=
    (hF.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
      (hl 0) (by simp)
  have hgh : HasDerivAt (fun t : ℝ ↦ fderiv ℂ F (x + t • h) h)
      (fderiv ℂ (fderiv ℂ F) x h h) 0 :=
    ((ContinuousLinearMap.apply ℂ G h).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hg
  exact (ha.congr_of_eventuallyEq heq.symm).unique hgh |>.symm

/-- **Derivatives of a function with a real symmetry**: if `F (σ W) = ρ (F W)` near `Z` for real
continuous linear maps `σ`, `ρ` (e.g. complex conjugations) and `F` is complex differentiable at
`Z` and `σ Z`, then `F′(σ Z) (σ Y) = ρ (F′(Z) Y)`. The real structures are arbitrary compatible
ones (`IsScalarTower ℝ ℂ`), so that `σ`, `ρ` need not be stated over `NormedSpace.complexToReal`.
-/
theorem fderiv_apply_map_of_eventually_eq_real [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] {F : E → G} {Z : E} (σ : E →L[ℝ] E) (ρ : G →L[ℝ] G)
    (hF : DifferentiableAt ℂ F Z) (hF' : DifferentiableAt ℂ F (σ Z))
    (hsym : ∀ᶠ W in 𝓝 Z, F (σ W) = ρ (F W)) (Y : E) :
    fderiv ℂ F (σ Z) (σ Y) = ρ (fderiv ℂ F Z Y) := by
  have h₁ : HasFDerivAt (fun W ↦ F (σ W))
      ((fderiv ℂ F (σ Z)).restrictScalars ℝ ∘L σ) Z :=
    (hF'.hasFDerivAt.restrictScalars ℝ).comp Z σ.hasFDerivAt
  have h₂ : HasFDerivAt (fun W ↦ ρ (F W)) (ρ ∘L (fderiv ℂ F Z).restrictScalars ℝ) Z :=
    ρ.hasFDerivAt.comp Z (hF.hasFDerivAt.restrictScalars ℝ)
  have h := (h₁.congr_of_eventuallyEq (hsym.mono fun W hW ↦ hW.symm)).unique h₂
  simpa using congrArg (fun T ↦ T Y) h

end RealLine

/-! ### Invariance directions at a critical point -/

section Invariance

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The derivative vanishes along an invariance curve**: if `F` is constant near `t = 0` along a
curve `γ` through `x` with velocity `v`, then `F′(x) v = 0`. -/
theorem fderiv_apply_eq_zero_of_eventually_comp_curve_eq {F : E → G} {x v : E} {γ : 𝕜 → E}
    (hF : DifferentiableAt 𝕜 F x) (hγ : HasDerivAt γ v 0) (hγ0 : γ 0 = x)
    (hc : ∀ᶠ t in 𝓝 (0 : 𝕜), F (γ t) = F x) : fderiv 𝕜 F x v = 0 := by
  subst hγ0
  have h₁ : HasDerivAt (F ∘ γ) (fderiv 𝕜 F (γ 0) v) 0 := hF.hasFDerivAt.comp_hasDerivAt 0 hγ
  exact h₁.unique ((hasDerivAt_const 0 (F (γ 0))).congr_of_eventuallyEq hc)

/-- **The second derivative annihilates an infinitesimal invariance at a critical point**
(research notes RS17 (45.11) and RS18 (R6.7), one lemma): if `F′(y) (v y) = 0` for all `y` near
a critical point `x₀` of `F`, with `F′` and the vector field `v` differentiable at `x₀`, then
`F″(x₀) w (v x₀) = 0` for every `w`. -/
theorem fderiv_fderiv_apply_eq_zero_of_eventually_fderiv_apply_eq_zero {F : E → G} {v : E → E}
    {x₀ : E} (hF : DifferentiableAt 𝕜 (fderiv 𝕜 F) x₀) (hv : DifferentiableAt 𝕜 v x₀)
    (h0 : fderiv 𝕜 F x₀ = 0) (hinv : ∀ᶠ y in 𝓝 x₀, fderiv 𝕜 F y (v y) = 0) (w : E) :
    fderiv 𝕜 (fderiv 𝕜 F) x₀ w (v x₀) = 0 := by
  have h₁ := fderiv_clm_apply hF hv
  have h₂ : fderiv 𝕜 (fun y ↦ fderiv 𝕜 F y (v y)) x₀ = 0 := by
    have hEq : (fun y ↦ fderiv 𝕜 F y (v y)) =ᶠ[𝓝 x₀] fun _ ↦ (0 : G) := hinv
    rw [hEq.fderiv_eq, fderiv_const_apply]
  have := congrArg (fun T : E →L[𝕜] G ↦ T w) (h₁.symm.trans h₂)
  simpa [h0] using this

/-- **The Hessian annihilates an infinitesimal invariance at a critical point**, as an operator:
with symmetric second derivative, `F″(x₀) (v x₀) = 0`. -/
theorem fderiv_fderiv_eq_zero_of_eventually_fderiv_apply_eq_zero {F : E → G} {v : E → E}
    {x₀ : E} (hsymm : IsSymmSndFDerivAt 𝕜 F x₀) (hF : DifferentiableAt 𝕜 (fderiv 𝕜 F) x₀)
    (hv : DifferentiableAt 𝕜 v x₀) (h0 : fderiv 𝕜 F x₀ = 0)
    (hinv : ∀ᶠ y in 𝓝 x₀, fderiv 𝕜 F y (v y) = 0) :
    fderiv 𝕜 (fderiv 𝕜 F) x₀ (v x₀) = 0 :=
  ContinuousLinearMap.ext fun w ↦ by
    rw [hsymm, fderiv_fderiv_apply_eq_zero_of_eventually_fderiv_apply_eq_zero hF hv h0 hinv w]
    simp

/-- **The Lagrangian Hessian annihilates the gauge directions at a constrained critical point**
(research notes RS17 (45.9)–(45.11), RS18 (R6.7)): if `f` and `g` are differentiable near `x₀`
and infinitesimally invariant along `v` (`f′(y) (v y) = 0`, `g′(y) (v y) = 0`), and
`f′(x₀) = ℓ ∘ g′(x₀)`, then the second `z`-derivative `K` of the Lagrangian
`z ↦ f z - ℓ (g z - b)` has `K w (v x₀) = 0` for every `w`. -/
theorem fderiv_fderiv_lagrangian_apply_eq_zero {f : E → 𝕜} {g : E → F} {b : F}
    {ℓ : StrongDual 𝕜 F} {v : E → E} {x₀ : E} (hf : ∀ᶠ y in 𝓝 x₀, DifferentiableAt 𝕜 f y)
    (hg : ∀ᶠ y in 𝓝 x₀, DifferentiableAt 𝕜 g y)
    (hK : DifferentiableAt 𝕜 (fderiv 𝕜 fun z ↦ lagrangian f g (b, z, ℓ)) x₀)
    (hv : DifferentiableAt 𝕜 v x₀) (hcrit : fderiv 𝕜 f x₀ = ℓ ∘L fderiv 𝕜 g x₀)
    (hfv : ∀ᶠ y in 𝓝 x₀, fderiv 𝕜 f y (v y) = 0) (hgv : ∀ᶠ y in 𝓝 x₀, fderiv 𝕜 g y (v y) = 0)
    (w : E) : fderiv 𝕜 (fderiv 𝕜 fun z ↦ lagrangian f g (b, z, ℓ)) x₀ w (v x₀) = 0 := by
  have hd : ∀ y, DifferentiableAt 𝕜 f y → DifferentiableAt 𝕜 g y →
      fderiv 𝕜 (fun z ↦ lagrangian f g (b, z, ℓ)) y = fderiv 𝕜 f y - ℓ ∘L fderiv 𝕜 g y := by
    intro y hfy hgy
    have h := ((hfy.hasFDerivAt).sub ((ℓ.hasFDerivAt).comp y (hgy.hasFDerivAt.sub_const b)))
    exact (h.congr_fderiv (by ext; simp)).fderiv
  refine fderiv_fderiv_apply_eq_zero_of_eventually_fderiv_apply_eq_zero hK hv ?_ ?_ w
  · rw [hd x₀ hf.self_of_nhds hg.self_of_nhds, hcrit, sub_self]
  · filter_upwards [hf, hg, hfv, hgv] with y hfy hgy h₁ h₂
    simp [hd y hfy hgy, h₁, h₂]

end Invariance

variable [CompleteSpace E] [CompleteSpace F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- **Constrained critical points depend analytically on the constraint level** (the method of
Lagrange multipliers with the analytic implicit function theorem). Let `f : E → 𝕜` and
`g : E → F` be analytic at a critical point `z₀` of `f`, let `g′(z₀)` be surjective and `f″(z₀)`
nondegenerate on `ker g′(z₀)`. Then there is `ψ = (z, λ)`, analytic at `g z₀` with
`ψ (g z₀) = (z₀, 0)`, such that for `b` near `g z₀`, `z b` is a critical point of `f` on
`{g = b}` with multiplier `λ b`: `g (z b) = b` and `f′(z b) = λ b ∘ g′(z b)`; and near
`(g z₀, z₀, 0)` these are the only such points. -/
theorem AnalyticAt.exists_constrainedCritical {f : E → 𝕜} {g : E → F} {z₀ : E}
    (hf : AnalyticAt 𝕜 f z₀) (hg : AnalyticAt 𝕜 g z₀) (hcrit : fderiv 𝕜 f z₀ = 0)
    (hsurj : Function.Surjective (fderiv 𝕜 g z₀))
    (hnd : ∀ h, fderiv 𝕜 g z₀ h = 0 →
      (∀ h', fderiv 𝕜 g z₀ h' = 0 → fderiv 𝕜 (fderiv 𝕜 f) z₀ h h' = 0) → h = 0) :
    ∃ ψ : F → E × StrongDual 𝕜 F, ψ (g z₀) = (z₀, 0) ∧ AnalyticAt 𝕜 ψ (g z₀) ∧
      (∀ᶠ b in 𝓝 (g z₀), g (ψ b).1 = b ∧ fderiv 𝕜 f (ψ b).1 = (ψ b).2 ∘L fderiv 𝕜 g (ψ b).1) ∧
      ∀ᶠ p in 𝓝 ((g z₀, (z₀, 0)) : F × (E × StrongDual 𝕜 F)),
        (g p.2.1 = p.1 ∧ fderiv 𝕜 f p.2.1 = p.2.2 ∘L fderiv 𝕜 g p.2.1) ↔ ψ p.1 = p.2 := by
  set u : F × (E × StrongDual 𝕜 F) := (g z₀, (z₀, 0)) with hu_def
  have hΛ : AnalyticAt 𝕜 (_root_.lagrangian f g) u := analyticAt_lagrangian hf hg
  set S : Set (E × StrongDual 𝕜 F) := {y | DifferentiableAt 𝕜 f y.1 ∧ DifferentiableAt 𝕜 g y.1}
  have hS0 : {z | DifferentiableAt 𝕜 f z ∧ DifferentiableAt 𝕜 g z} ∈ 𝓝 z₀ :=
    (hf.eventually_analyticAt.and hg.eventually_analyticAt).mono fun z hz ↦
      ⟨hz.1.differentiableAt, hz.2.differentiableAt⟩
  have hS : S ∈ 𝓝 ((z₀, 0) : E × StrongDual 𝕜 F) :=
    continuousAt_fst.preimage_mem_nhds (x := ((z₀, 0) : E × StrongDual 𝕜 F)) hS0
  have hD (b : F) {y : E × StrongDual 𝕜 F} (hy : y ∈ S) :
      fderiv 𝕜 (fun y' ↦ lagrangian f g (b, y')) y = lagrangianDeriv f g b y :=
    (hasFDerivAt_lagrangian hy.1 hy.2).fderiv
  have hu : fderiv 𝕜 (fun y ↦ lagrangian f g (u.1, y)) u.2 = 0 := by
    rw [hD u.1 (mem_of_mem_nhds hS), lagrangianDeriv_eq_zero_iff]
    exact ⟨by simp [hcrit], rfl⟩
  have hH : fderiv 𝕜 (fderiv 𝕜 fun y ↦ lagrangian f g (u.1, y)) u.2 = borderedHessian f g z₀ := by
    have h₂ := hasFDerivAt_lagrangianDeriv (b := u.1) hf.fderiv.differentiableAt
      hg.differentiableAt hg.fderiv.differentiableAt
    exact (h₂.congr_of_eventuallyEq (Filter.mem_of_superset hS fun y hy ↦ hD u.1 hy)).fderiv
  obtain ⟨ψ, hψ0, hψa, hψc, hψiff⟩ :=
    hΛ.exists_analyticAt_fderiv_eq_zero hu (hH ▸ isInvertible_borderedHessian hsurj hnd)
  have hψS : ∀ᶠ b in 𝓝 (g z₀), ψ b ∈ S := hψa.continuousAt.preimage_mem_nhds (hψ0 ▸ hS)
  refine ⟨ψ, hψ0, hψa, ?_, ?_⟩
  · filter_upwards [hψc, hψS] with b hb hbS
    rw [hD b hbS, lagrangianDeriv_eq_zero_iff] at hb
    exact ⟨hb.2, hb.1⟩
  · have hp : ∀ᶠ p in 𝓝 u, p.2 ∈ S := continuousAt_snd.preimage_mem_nhds hS
    filter_upwards [hψiff, hp] with p hp₁ hp₂
    rw [← hp₁, hD p.1 hp₂, lagrangianDeriv_eq_zero_iff, and_comm]
