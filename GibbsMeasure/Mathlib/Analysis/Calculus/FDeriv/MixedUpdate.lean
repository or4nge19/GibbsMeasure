/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Mixed second derivatives from derivatives along coordinate lines

For `f : (ι → 𝕜) → F` analytic at `t` and two distinct coordinates `c ≠ c'`, the mixed second
derivative `D²f(t) (e_c, e_{c'})` along the coordinate vectors `e_i = Pi.single i 1` is the
iterated partial derivative `∂_{c'} ∂_c f (t)`: if `w ↦ f (t[c' ↦ z][c ↦ w])` has derivative
`g z` at `t c` for `z` near `t c'`, and `g` has derivative `a` at `t c'`, then
`D²f(t) (e_c, e_{c'}) = a` (`iteratedFDeriv_two_single_eq_of_hasDerivAt_update`). Only the
partial derivatives along the two coordinate lines enter; the order of `∂_c` and `∂_{c'}` is
exchanged by the symmetry of the second derivative of an analytic function.

## Searches

Mathlib `d13f23b7` has `iteratedFDeriv_two_apply`, `hasDerivAt_update` and
`ContDiffAt.isSymmSndFDerivAt_of_omega`; this library has the diagonal form `D²f(x) (h, h)` along
one line (`fderiv_fderiv_apply_eq_of_hasDerivAt_line`, `Analytic/LagrangeMultiplier.lean`). No
mixed form along two coordinates.
-/

@[expose] public section

open Filter Function Topology

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The mixed second derivative along two coordinates is the iterated partial derivative**:
for `f` analytic at `t` and `c ≠ c'`, if `w ↦ f (t[c' ↦ z][c ↦ w])` has derivative `g z` at `t c`
for every `z` near `t c'` and `g` has derivative `a` at `t c'`, then
`D²f(t) (e_c, e_{c'}) = a`. -/
theorem iteratedFDeriv_two_single_eq_of_hasDerivAt_update [CompleteSpace F]
    {f : (ι → 𝕜) → F} {t : ι → 𝕜} {c c' : ι} (hcc : c ≠ c') (hf : AnalyticAt 𝕜 f t)
    {g : 𝕜 → F} {a : F}
    (hg : ∀ᶠ z in 𝓝 (t c'), HasDerivAt (fun w ↦ f (update (update t c' z) c w)) (g z) (t c))
    (ha : HasDerivAt g a (t c')) :
    iteratedFDeriv 𝕜 2 f t ![Pi.single c 1, Pi.single c' 1] = a := by
  have hl (z : 𝕜) : HasDerivAt (update t c') (Pi.single c' 1) z := hasDerivAt_update t c' z
  have hdiff : ∀ᶠ z in 𝓝 (t c'), DifferentiableAt 𝕜 f (update t c' z) := by
    have h₀ : ∀ᶠ y in 𝓝 (update t c' (t c')), DifferentiableAt 𝕜 f y := by
      simpa using hf.eventually_analyticAt.mono fun y hy ↦ hy.differentiableAt
    exact (hl (t c')).continuousAt.eventually h₀
  have heq : g =ᶠ[𝓝 (t c')] fun z ↦ fderiv 𝕜 f (update t c' z) (Pi.single c 1) := by
    filter_upwards [hg, hdiff] with z hz hzd
    have hy : update t c' z = update (update t c' z) c (t c) :=
      (update_eq_self_iff.2 (update_of_ne hcc z t).symm).symm
    exact hz.unique (hzd.hasFDerivAt.comp_hasDerivAt_of_eq (t c)
      (hasDerivAt_update (update t c' z) c (t c)) hy)
  have hG : HasDerivAt (fun z ↦ fderiv 𝕜 f (update t c' z) (Pi.single c 1))
      (fderiv 𝕜 (fderiv 𝕜 f) t (Pi.single c' 1) (Pi.single c 1)) (t c') := by
    have h₁ : HasDerivAt (fun z ↦ fderiv 𝕜 f (update t c' z))
        (fderiv 𝕜 (fderiv 𝕜 f) t (Pi.single c' 1)) (t c') :=
      hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (t c') (hl (t c'))
        (update_eq_self c' t).symm
    have h₂ := h₁.clm_apply (hasDerivAt_const (t c') (Pi.single c (1 : 𝕜)))
    simp only [map_zero, add_zero] at h₂
    exact h₂
  have hsymm := hf.contDiffAt.isSymmSndFDerivAt_of_omega (Pi.single c (1 : 𝕜)) (Pi.single c' 1)
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsymm]
  exact ((ha.congr_of_eventuallyEq heq.symm).unique hG).symm
