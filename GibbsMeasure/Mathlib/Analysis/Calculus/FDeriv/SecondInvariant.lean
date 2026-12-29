/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Second derivatives of invariant functions

For `f` complex analytic near `0` and a continuous linear map `T` with `f (T x) = f x` for `x`
near `0`, the second derivative at `0` is `T`-invariant:
`f″(0) (T u) (T v) = f″(0) u v` (`fderiv_fderiv_apply_map_eq_of_eventually`). It is also
symmetric (`fderiv_fderiv_apply_comm_of_analyticAt`, from Mathlib's
`ContDiffAt.isSymmSndFDerivAt_of_omega`). The same holds for the first derivative
(`fderiv_apply_map_eq_of_eventually`). For a continuous linear equivalence `T` with `f ∘ T = f`
the invariance holds over any field and with no regularity
(`fderiv_fderiv_apply_map_eq_of_comp_eq`). Functions agreeing on a line near `0` have the same
derivative along it (`fderiv_apply_eq_of_eventually_smul`). The second derivative of a composite is
`(f ∘ g)″(x) (u, v) = f″(g x) (g′ u, g′ v) + f′(g x) (g″(x) (u, v))` for `C²` maps over any field
(`fderiv_fderiv_comp_apply_of_contDiffAt`; analytic at `0`: `fderiv_fderiv_comp_apply`).

This is how a symmetry of a functional passes to its quadratic part at a critical point. In
T. Bałaban, CMP 109 (1987), (1.20)–(1.21) it gives the vacuum polarisation tensor of a gauge
invariant term its invariance under global gauge transformations and lattice translations.
-/

@[expose] public section

open Filter Topology

section General

variable {𝕜 E' F' G' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedAddCommGroup G']
  [NormedSpace 𝕜 G']

/-- **The second-order chain rule**, at any point and over any field, for `C²` maps:
`(f ∘ g)″(x) (u, v) = f″(g x) (g′(x) u, g′(x) v) + f′(g x) (g″(x) (u, v))`. -/
theorem fderiv_fderiv_comp_apply_of_contDiffAt {f : F' → G'} {g : E' → F'} {x : E'}
    (hf : ContDiffAt 𝕜 2 f (g x)) (hg : ContDiffAt 𝕜 2 g x) (u v : E') :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ g)) x u v =
      fderiv 𝕜 (fderiv 𝕜 f) (g x) (fderiv 𝕜 g x u) (fderiv 𝕜 g x v) +
        fderiv 𝕜 f (g x) (fderiv 𝕜 (fderiv 𝕜 g) x u v) := by
  have hfg : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f (g y) :=
    hg.continuousAt.tendsto.eventually
      ((hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp))
  have hg1 : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 g y :=
    (hg.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have heq : fderiv 𝕜 (f ∘ g) =ᶠ[𝓝 x] fun y ↦ (fderiv 𝕜 f (g y)).comp (fderiv 𝕜 g y) := by
    filter_upwards [hfg, hg1] with y h₁ h₂
    exact fderiv_comp y h₁ h₂
  have hc : HasFDerivAt (fun y ↦ fderiv 𝕜 f (g y))
      ((fderiv 𝕜 (fderiv 𝕜 f) (g x)).comp (fderiv 𝕜 g x)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hg.differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun y ↦ fderiv 𝕜 g y) (fderiv 𝕜 (fderiv 𝕜 g) x) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [heq.fderiv_eq, (hc.clm_comp hd).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]

end General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The second derivative of an analytic function is symmetric. -/
theorem fderiv_fderiv_apply_comm_of_analyticAt [CompleteSpace F] {f : E → F}
    (hf : AnalyticAt ℂ f 0) (u v : E) :
    fderiv ℂ (fderiv ℂ f) 0 u v = fderiv ℂ (fderiv ℂ f) 0 v u :=
  hf.contDiffAt.isSymmSndFDerivAt_of_omega u v

/-- **The second derivative of an invariant function is invariant**: if `f` is analytic on an
open set `s ∋ 0` and `f ∘ T = f` near `0` for a continuous linear map `T`, then
`f″(0) (T u) (T v) = f″(0) u v`. -/
theorem fderiv_fderiv_apply_map_eq_of_eventually [CompleteSpace F] {f : E → F} {s : Set E}
    (hs : IsOpen s) (h0 : (0 : E) ∈ s) (hf : AnalyticOnNhd ℂ f s) (T : E →L[ℂ] E)
    (hT : ∀ᶠ x in 𝓝 (0 : E), f (T x) = f x) (u v : E) :
    fderiv ℂ (fderiv ℂ f) 0 (T u) (T v) = fderiv ℂ (fderiv ℂ f) 0 u v := by
  have hcd : ContDiffOn ℂ 2 f s := hf.contDiffOn hs.uniqueDiffOn
  have hpre : IsOpen (T ⁻¹' s) := hs.preimage T.continuous
  have h0' : (0 : E) ∈ T ⁻¹' s := by simpa using h0
  have hT0 : T 0 ∈ s := by simpa using h0
  have hcomp := T.iteratedFDerivWithin_comp_right hcd hs.uniqueDiffOn hpre.uniqueDiffOn hT0
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hpre h0', iteratedFDerivWithin_of_isOpen 2 hs hT0,
    map_zero] at hcomp
  have heq : iteratedFDeriv ℂ 2 (f ∘ T) 0 = iteratedFDeriv ℂ 2 f 0 :=
    (Filter.EventuallyEq.iteratedFDeriv ℂ (hT : (f ∘ T) =ᶠ[𝓝 0] f) 2).eq_of_nhds
  have h := congrArg (fun φ ↦ φ ![u, v]) (hcomp.symm.trans heq)
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h
  simpa using h

/-- `fderiv_fderiv_apply_map_eq_of_eventually` for a function analytic at `0`. -/
theorem fderiv_fderiv_apply_map_eq_of_eventually' [CompleteSpace F] {f : E → F}
    (hf : AnalyticAt ℂ f 0) (T : E →L[ℂ] E) (hT : ∀ᶠ x in 𝓝 (0 : E), f (T x) = f x) (u v : E) :
    fderiv ℂ (fderiv ℂ f) 0 (T u) (T v) = fderiv ℂ (fderiv ℂ f) 0 u v := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  exact fderiv_fderiv_apply_map_eq_of_eventually Metric.isOpen_ball (Metric.mem_ball_self hr) hfr
    T hT u v

/-- **The second derivative of a composite**:
`(f ∘ g)″(0) (u, v) = f″(g 0) (g′(0) u, g′(0) v) + f′(g 0) (g″(0) (u, v))`, for `f` analytic at
`g 0` and `g` analytic at `0` (`fderiv_fderiv_comp_apply_of_contDiffAt`). -/
theorem fderiv_fderiv_comp_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace F] [CompleteSpace G] {f : F → G} {g : E → F} (hf : AnalyticAt ℂ f (g 0))
    (hg : AnalyticAt ℂ g 0) (u v : E) :
    fderiv ℂ (fderiv ℂ (f ∘ g)) 0 u v =
      fderiv ℂ (fderiv ℂ f) (g 0) (fderiv ℂ g 0 u) (fderiv ℂ g 0 v) +
        fderiv ℂ f (g 0) (fderiv ℂ (fderiv ℂ g) 0 u v) :=
  fderiv_fderiv_comp_apply_of_contDiffAt hf.contDiffAt hg.contDiffAt u v

/-- **The first derivative of an invariant function is invariant**: if `f ∘ T = f` near `0` for a
continuous linear map `T`, then `f′(0) (T u) = f′(0) u`. -/
theorem fderiv_apply_map_eq_of_eventually {f : E → F} (hf : DifferentiableAt ℂ f 0)
    (T : E →L[ℂ] E) (hT : ∀ᶠ x in 𝓝 (0 : E), f (T x) = f x) (u : E) :
    fderiv ℂ f 0 (T u) = fderiv ℂ f 0 u := by
  have hT' : (f ∘ T) =ᶠ[𝓝 0] f := hT
  have h1 : fderiv ℂ (f ∘ T) 0 = fderiv ℂ f 0 := hT'.fderiv_eq
  have hf' : DifferentiableAt ℂ f (T 0) := by rw [map_zero]; exact hf
  have h2 := fderiv_comp (0 : E) hf' T.differentiableAt
  rw [h1, T.fderiv, map_zero] at h2
  exact (congrArg (fun φ : E →L[ℂ] F ↦ φ u) h2).symm

/-- **The second derivative of a function invariant under a continuous linear equivalence is
invariant**, over any nontrivially normed field and with no regularity: if `f ∘ T = f`, then
`f″(0) (T u) (T v) = f″(0) u v` (both sides are `0` where `f` is not twice differentiable). -/
theorem fderiv_fderiv_apply_map_eq_of_comp_eq {𝕜 E' F' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {f : E' → F'} (T : E' ≃L[𝕜] E') (hT : f ∘ T = f) (u v : E') :
    fderiv 𝕜 (fderiv 𝕜 f) 0 (T u) (T v) = fderiv 𝕜 (fderiv 𝕜 f) 0 u v := by
  set Φ := T.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F')
  have h₁ : fderiv 𝕜 f = Φ ∘ fderiv 𝕜 f ∘ T := by
    funext x
    conv_lhs => rw [← hT]
    rw [T.comp_right_fderiv]
    ext w
    simp [Φ]
  conv_rhs => rw [h₁, Φ.comp_fderiv, T.comp_right_fderiv]
  simp [Φ]

/-- **Derivatives in the direction of a line agree for functions agreeing on the line near `0`**:
if `f`, `g` are differentiable at `0` and `f (t v) = g (t v)` for `t` near `0`, then
`f′(0) v = g′(0) v`. -/
theorem fderiv_apply_eq_of_eventually_smul {𝕜 E' F' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {f g : E' → F'} (hf : DifferentiableAt 𝕜 f 0) (hg : DifferentiableAt 𝕜 g 0) {v : E'}
    (h : ∀ᶠ t in 𝓝 (0 : 𝕜), f (t • v) = g (t • v)) : fderiv 𝕜 f 0 v = fderiv 𝕜 g 0 v := by
  have hl : HasDerivAt (fun t : 𝕜 ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : 𝕜)).smul_const v
  have hf0 : HasFDerivAt f (fderiv 𝕜 f 0) ((0 : 𝕜) • v) := by
    rw [zero_smul]
    exact hf.hasFDerivAt
  have hg0 : HasFDerivAt g (fderiv 𝕜 g 0) ((0 : 𝕜) • v) := by
    rw [zero_smul]
    exact hg.hasFDerivAt
  exact (hf0.comp_hasDerivAt (0 : 𝕜) hl).unique
    ((hg0.comp_hasDerivAt (0 : 𝕜) hl).congr_of_eventuallyEq h)
