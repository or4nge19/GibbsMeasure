/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariant
public import GibbsMeasure.Mathlib.Analysis.Analytic.LagrangeMultiplier

/-!
# Second derivatives are determined on a real form

Let `S` be a real form of a complex normed space `E`: a set closed under addition and under
multiplication by real scalars, whose complex span is `E` (`v = x + i y` with `x, y ∈ S`). A
function analytic at `0` is determined to second order by its values on `S` near `0`:

* if `f = 0` on `S` near `0`, then `f″(0) h h = 0` for `h ∈ S`, since `t ↦ f (t h)`, `t` real,
  vanishes near `0` (`fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_zero_real`, from
  `fderiv_fderiv_apply_eq_of_hasDerivAt_real_line`);
* if `f = g` on `S` near `0`, then `f″(0) = g″(0)`: by symmetry of the second derivative the
  diagonal values on `S` determine the values on `S × S`, and complex bilinearity the rest
  (`fderiv_fderiv_eq_of_eventually_eq_real`);
* if `f ∘ T = f` on `S` near `0` for a continuous linear `T`, then
  `f″(0) (T u) (T v) = f″(0) u v` for all `u`, `v`
  (`fderiv_fderiv_apply_map_eq_of_eventually_real`), the real-form version of
  `fderiv_fderiv_apply_map_eq_of_eventually'`.

This is how a symmetry known only on real configurations (the unitary gauge fields, the Hermitian
real form of the complexified Lie algebra) passes to the complex second derivative.
-/

@[expose] public section

open Filter Topology Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F]

/-- **A function vanishing on a real form near `0` has vanishing second derivative on it**: if
`f` is analytic at `0`, `S` is closed under real scaling and `f = 0` on `S` near `0`, then
`f″(0) h h = 0` for `h ∈ S`. -/
theorem fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_zero_real {f : E → F}
    (hf : AnalyticAt ℂ f 0) {S : Set E} (hS : ∀ x ∈ S, ∀ t : ℝ, (t : ℂ) • x ∈ S)
    (hf0 : ∀ᶠ x in 𝓝 0, x ∈ S → f x = 0) {h : E} (hh : h ∈ S) :
    fderiv ℂ (fderiv ℂ f) 0 h h = 0 := by
  have hl : Tendsto (fun t : ℝ ↦ (0 : E) + t • h) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ (0 : E) + t • h := by fun_prop
    simpa using this.tendsto 0
  have hφ : (fun t : ℝ ↦ f (0 + t • h)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hl.eventually hf0] with t ht
    refine ht ?_
    rw [zero_add, ← Complex.coe_smul]
    exact hS h hh t
  refine fderiv_fderiv_apply_eq_of_hasDerivAt_real_line (φ' := fun _ ↦ 0) hf ?_
    (hasDerivAt_const 0 0)
  filter_upwards [hφ.eventuallyEq_nhds] with t ht
  exact (hasDerivAt_const t (0 : F)).congr_of_eventuallyEq ht

/-- **Second derivatives are determined on a real form**: if `f`, `g` are analytic at `0` and
agree near `0` on a set `S` closed under addition and real scaling with complex span `E`, then
`f″(0) = g″(0)`. -/
theorem fderiv_fderiv_eq_of_eventually_eq_real {f g : E → F} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) {S : Set E} (hS : ∀ x ∈ S, ∀ t : ℝ, (t : ℂ) • x ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hspan : ∀ v, ∃ x ∈ S, ∃ y ∈ S, v = x + I • y)
    (hfg : ∀ᶠ x in 𝓝 0, x ∈ S → f x = g x) :
    fderiv ℂ (fderiv ℂ f) 0 = fderiv ℂ (fderiv ℂ g) 0 := by
  have hd : AnalyticAt ℂ (f - g) 0 := hf.sub hg
  have hd2 : fderiv ℂ (fderiv ℂ (f - g)) 0 =
      fderiv ℂ (fderiv ℂ f) 0 - fderiv ℂ (fderiv ℂ g) 0 := by
    have heq : fderiv ℂ (f - g) =ᶠ[𝓝 0] fderiv ℂ f - fderiv ℂ g := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hx hx'
      exact fderiv_sub hx.differentiableAt hx'.differentiableAt
    rw [heq.fderiv_eq]
    exact fderiv_sub hf.fderiv.differentiableAt hg.fderiv.differentiableAt
  have h0 : ∀ᶠ x in 𝓝 0, x ∈ S → (f - g) x = 0 :=
    hfg.mono fun x hx hxS ↦ by rw [Pi.sub_apply, hx hxS, sub_self]
  have hdiag {h : E} (hh : h ∈ S) : fderiv ℂ (fderiv ℂ (f - g)) 0 h h = 0 :=
    fderiv_fderiv_apply_self_eq_zero_of_eventually_eq_zero_real hd hS h0 hh
  have hoff {h k : E} (hh : h ∈ S) (hk : k ∈ S) : fderiv ℂ (fderiv ℂ (f - g)) 0 h k = 0 := by
    have h₁ := hdiag (hadd h hh k hk)
    simp only [map_add, add_apply, hdiag hh, hdiag hk, zero_add, add_zero] at h₁
    rw [fderiv_fderiv_apply_comm_of_analyticAt hd k h, ← two_smul ℂ] at h₁
    exact (smul_eq_zero.1 h₁).resolve_left two_ne_zero
  rw [← sub_eq_zero, ← hd2]
  ext u v
  obtain ⟨x, hx, y, hy, rfl⟩ := hspan u
  obtain ⟨x', hx', y', hy', rfl⟩ := hspan v
  simp only [map_add, map_smul, add_apply, smul_apply, hoff hx hx', hoff hx hy', hoff hy hx',
    hoff hy hy', smul_zero, add_zero, zero_apply]

/-- **The second derivative of a function invariant on a real form is invariant**: if `f` is
analytic at `0` and `f (T x) = f x` near `0` on a real form `S` of `E`, `T` continuous linear,
then `f″(0) (T u) (T v) = f″(0) u v` for all `u`, `v`. -/
theorem fderiv_fderiv_apply_map_eq_of_eventually_real [CompleteSpace E] {f : E → F}
    (hf : AnalyticAt ℂ f 0) (T : E →L[ℂ] E) {S : Set E} (hS : ∀ x ∈ S, ∀ t : ℝ, (t : ℂ) • x ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hspan : ∀ v, ∃ x ∈ S, ∃ y ∈ S, v = x + I • y)
    (hT : ∀ᶠ x in 𝓝 0, x ∈ S → f (T x) = f x) (u v : E) :
    fderiv ℂ (fderiv ℂ f) 0 (T u) (T v) = fderiv ℂ (fderiv ℂ f) 0 u v := by
  have hf' : AnalyticAt ℂ f (T 0) := by rwa [map_zero]
  have hcomp := fderiv_fderiv_comp_apply hf' (T.analyticAt 0) u v
  have hT2 : fderiv ℂ (fderiv ℂ T) 0 = 0 := by
    have : fderiv ℂ (T : E → E) = fun _ ↦ T := funext fun _ ↦ T.fderiv
    rw [this, fderiv_const_apply]
  rw [hT2, T.fderiv, map_zero, zero_apply, zero_apply, map_zero, add_zero] at hcomp
  rw [← hcomp, fderiv_fderiv_eq_of_eventually_eq_real (hf'.comp (T.analyticAt 0)) hf hS hadd
    hspan hT]
