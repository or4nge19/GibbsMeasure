/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The second derivative along a direction of invariance

Let `f : E → F` be twice complex differentiable at `0`. If moving along the real direction `a`
does not change `f` on the complex line `ℂ w` near `0`, that is
`f (r w + s a) = f (r w)` for complex `r` and real `s` near `0`, then the mixed second derivative
vanishes: `f″(0) w a = 0` (`fderiv_fderiv_apply_eq_zero_of_eventually_eq`).

The proof: for each small `r`, the real derivative of `s ↦ f (r w + s a)` at `0` is
`f′(r w) a`, and it vanishes because the function is constant near `0`; so `r ↦ f′(r w) a`
vanishes near `0`, and its complex derivative at `0` is `f″(0) w a`.

This is how a gauge invariance of a functional removes a gauge direction from its Hessian at a
critical point (the cancellation behind a lattice Ward identity).
-/

@[expose] public section

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The second derivative vanishes along a direction of invariance**: if `f` is `C²` at `0`
and `f (r w + s a) = f (r w)` for complex `r` and real `s` near `0`, then `f″(0) w a = 0`. -/
theorem fderiv_fderiv_apply_eq_zero_of_eventually_eq {f : E → F} (hf : ContDiffAt ℂ 2 f 0)
    (w a : E) (h : ∀ᶠ p : ℂ × ℝ in 𝓝 (0, 0), f (p.1 • w + (p.2 : ℂ) • a) = f (p.1 • w)) :
    fderiv ℂ (fderiv ℂ f) 0 w a = 0 := by
  have hdiff : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℂ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hcont : Continuous fun r : ℂ ↦ r • w := continuous_id.smul continuous_const
  have hdiff' : ∀ᶠ r in 𝓝 (0 : ℂ), DifferentiableAt ℂ f (r • w) := by
    have ht := hcont.tendsto 0
    rw [zero_smul] at ht
    exact ht.eventually hdiff
  rw [nhds_prod_eq] at h
  have hzero : ∀ᶠ r in 𝓝 (0 : ℂ), fderiv ℂ f (r • w) a = 0 := by
    filter_upwards [h.curry, hdiff'] with r hr hd
    have hg : HasDerivAt (fun s : ℝ ↦ r • w + (s : ℂ) • a) a 0 := by
      have h1 := HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)).ofReal_comp a
      simp only [id, Complex.ofReal_one, one_smul] at h1
      exact h1.const_add (r • w)
    have hD : HasDerivAt (fun s : ℝ ↦ f (r • w + (s : ℂ) • a)) (fderiv ℂ f (r • w) a) 0 := by
      have hc := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hg
        (by simp)
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using hc
    have hconst : HasDerivAt (fun s : ℝ ↦ f (r • w + (s : ℂ) • a)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (f (r • w))).congr_of_eventuallyEq (hr.mono fun s hs ↦ hs)
    exact hD.unique hconst
  have hfd : DifferentiableAt ℂ (fderiv ℂ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : HasDerivAt (fun r : ℂ ↦ r • w) w 0 := by
    simpa only [one_smul, id] using HasDerivAt.smul_const (hasDerivAt_id (0 : ℂ)) w
  have hD2 : HasDerivAt (fun r : ℂ ↦ fderiv ℂ f (r • w) a) (fderiv ℂ (fderiv ℂ f) 0 w a) 0 := by
    have hc := hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hg (by simp)
    exact (ContinuousLinearMap.apply ℂ F a).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hc
  exact hD2.unique ((hasDerivAt_const (0 : ℂ) (0 : F)).congr_of_eventuallyEq hzero)
