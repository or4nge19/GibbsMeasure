/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.QuadraticPolar

/-!
# Polarisation of the derivative of a complex cubic form

For a `C³` map `f` homogeneous of degree three, `f (c • x) = c³ • f x`, the derivative is a
quadratic form in the point:

* `fderiv_apply_self_eq_two_smul_of_homogeneous`: Euler's identity in degree two,
  `Dg(x) x = 2 g(x)` for `g (c • x) = c² • g x` differentiable at `x`;
* `fderiv_apply_eq_inv_two_smul_of_homogeneous_three`: `Df(x) w = ½ D³f(0) x x w` (Euler's
  identity for the degree-two map `Df`, `fderiv_smul_of_homogeneous`, and `D²f(x) = D³f(0) x`,
  `fderiv_fderiv_eq_fderiv_fderiv_fderiv_zero_apply_of_homogeneous`);
* `fderiv_add_I_smul_apply_of_homogeneous` (**polarisation**): over `ℂ`,
  `Df(x + i y) w = Df(x) w - Df(y) w + (i/2) (Df(x + y) w - Df(x - y) w)`;
* `hasDerivAt_add_real_smul_of_differentiableAt`: the derivative along a real line of a complex
  differentiable map is its complex derivative in the direction of the line.

The derivative at a complex point is a fixed combination of the derivatives at the four points
`x`, `y`, `x ± y`; when these are real points of a complexification (Hermitian fields), a bound on
the derivative at real points is a bound at complex points with a numerical factor. This is the
step from the Hermitian to the complex stencil bound of the flat cubic Wilson force.
-/

@[expose] public section

/-- **Euler's identity in degree two**: if `g (c • y) = c² • g y` for every scalar `c` and `g` is
differentiable at `x`, then `Dg(x) x = 2 g(x)` (the derivatives at `1` of `t ↦ g (t x)` and of
`t ↦ t² g x`). -/
theorem fderiv_apply_self_eq_two_smul_of_homogeneous {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : E → F} {x : E} (hg : DifferentiableAt 𝕜 g x)
    (hhom : ∀ (c : 𝕜) (y : E), g (c • y) = c ^ 2 • g y) :
    fderiv 𝕜 g x x = (2 : 𝕜) • g x := by
  have hd : DifferentiableAt 𝕜 g ((1 : 𝕜) • x) := by rwa [one_smul]
  have h1 : HasDerivAt (fun t : 𝕜 ↦ g (t • x)) (fderiv 𝕜 g x x) 1 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt (1 : 𝕜) ((hasDerivAt_id' (1 : 𝕜)).smul_const x)
    rw [one_smul] at h
    exact h
  have h2 : HasDerivAt (fun t : 𝕜 ↦ t ^ 2 • g x) ((2 : 𝕜) • g x) 1 := by
    have h := (hasDerivAt_pow 2 (1 : 𝕜)).smul_const (g x)
    have e : ((2 : ℕ) : 𝕜) * (1 : 𝕜) ^ (2 - 1) = 2 := by norm_num
    rw [e] at h
    exact h
  have hfun : (fun t : 𝕜 ↦ g (t • x)) = fun t ↦ t ^ 2 • g x := funext fun t ↦ hhom t x
  rw [hfun] at h1
  exact h1.unique h2

/-- **The derivative of a cubic form is half its third derivative at `0` on the diagonal**: if
`f` is `C³` and `f (c • x) = c³ • f x` for every scalar `c` (characteristic zero), then
`Df(x) w = ½ D³f(0) x x w`. `Df` is homogeneous of degree two (`fderiv_smul_of_homogeneous`), so
`D(Df)(x) x = 2 Df(x)` (`fderiv_apply_self_eq_two_smul_of_homogeneous`), and
`D²f(x) = D³f(0) x` (`fderiv_fderiv_eq_fderiv_fderiv_fderiv_zero_apply_of_homogeneous`). -/
theorem fderiv_apply_eq_inv_two_smul_of_homogeneous_three {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} (hf : ContDiff 𝕜 3 f)
    (hhom : ∀ (c : 𝕜) (x : E), f (c • x) = c ^ 3 • f x) (x w : E) :
    fderiv 𝕜 f x w = (2⁻¹ : 𝕜) • fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) 0 x x w := by
  have hd1 : Differentiable 𝕜 (fderiv 𝕜 f) :=
    (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hd2 : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) 0 :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero 0
  have hlin := fderiv_fderiv_eq_fderiv_fderiv_fderiv_zero_apply_of_homogeneous hd2 hhom x
  have hE := fderiv_apply_self_eq_two_smul_of_homogeneous (hd1 x)
    (fun c y ↦ fderiv_smul_of_homogeneous (k := 1) hhom c y)
  rw [hlin] at hE
  have h3 : fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) 0 x x w = (2 : 𝕜) • fderiv 𝕜 f x w :=
    congrArg (fun T ↦ T w) hE
  rw [h3, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **Polarisation of the derivative of a complex cubic form**: if `f` is `C³` over `ℂ` and
`f (c • x) = c³ • f x`, then for all `x y w`,
`Df(x + i y) w = Df(x) w - Df(y) w + (i/2) (Df(x + y) w - Df(x - y) w)`. Proof:
`Df(v) w = ½ T v v w` with `T = D³f(0)` (`fderiv_apply_eq_inv_two_smul_of_homogeneous_three`), `T`
is `ℂ`-bilinear in its first two slots, and `i² = -1`; no symmetry of `T` is used. -/
theorem fderiv_add_I_smul_apply_of_homogeneous {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} (hf : ContDiff ℂ 3 f)
    (hhom : ∀ (c : ℂ) (x : E), f (c • x) = c ^ 3 • f x) (x y w : E) :
    fderiv ℂ f (x + Complex.I • y) w = fderiv ℂ f x w - fderiv ℂ f y w +
      (Complex.I / 2) • (fderiv ℂ f (x + y) w - fderiv ℂ f (x - y) w) := by
  simp only [fderiv_apply_eq_inv_two_smul_of_homogeneous_three hf hhom _ w]
  generalize fderiv ℂ (fderiv ℂ (fderiv ℂ f)) 0 = T
  simp only [map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply]
  have hI : ∀ a b : F, Complex.I • (a + Complex.I • b) = Complex.I • a - b := fun a b ↦ by
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, sub_eq_add_neg]
  rw [hI]
  module

/-- **The derivative along a real line of a complex differentiable map**: if `f` is complex
differentiable at `x`, then `t ↦ f (x + t • v)`, `t` real, has at `0` the derivative `Df(x) v`
(`HasFDerivAt.restrictScalars`). -/
theorem hasDerivAt_add_real_smul_of_differentiableAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℂ f x) (v : E) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℂ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    rwa [one_smul] at h
  exact (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
