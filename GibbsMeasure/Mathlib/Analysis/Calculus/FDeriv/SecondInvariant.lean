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

/-!
# Second derivatives of invariant functions

For `f` complex analytic near `0` and a continuous linear map `T` with `f (T x) = f x` for `x`
near `0`, the second derivative at `0` is `T`-invariant:
`f″(0) (T u) (T v) = f″(0) u v` (`fderiv_fderiv_apply_map_eq_of_eventually`). It is also
symmetric (`fderiv_fderiv_apply_comm_of_analyticAt`, from Mathlib's
`ContDiffAt.isSymmSndFDerivAt_of_omega`).

This is how a symmetry of a functional passes to its quadratic part at a critical point. In
T. Bałaban, CMP 109 (1987), (1.20)–(1.21) it gives the vacuum polarisation tensor of a gauge
invariant term its invariance under global gauge transformations and lattice translations.
-/

@[expose] public section

open Filter Topology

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
