/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.HomogeneousRemainder

/-!
# The Taylor terms of order one and two of a sum of homogeneous maps

* `fderiv_fderiv_zero_apply_apply_of_homogeneous_two`: `D²f(0) x x = 2 f x` for `f` homogeneous of
  degree two;
* `fderiv_zero_apply_eq_and_fderiv_fderiv_zero_apply_apply_eq_of_homogeneous`: for
  `f = a + g₁ + g₂ + g₃ + R` with `R′(0) = R″(0) = 0`, `Df(0) x = g₁ x`, `D²f(0) x x = 2 g₂ x`.
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A map homogeneous of degree two is half its Hessian at `0`**: if `f (c • x) = c² • f x`,
`f` is differentiable at `x` and `Df` at `0`, then `D²f(0) x x = 2 f x` (Euler's identity
`Df(x) x = 2 f x` at `t = 1` of `t ↦ f (t x) = t² f x`, and
`fderiv_eq_fderiv_fderiv_zero_apply_of_homogeneous_two`). -/
theorem fderiv_fderiv_zero_apply_apply_of_homogeneous_two {f : E → F} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hf2 : DifferentiableAt 𝕜 (fderiv 𝕜 f) 0)
    (hhom : ∀ (c : 𝕜) (y : E), f (c • y) = c ^ 2 • f y) :
    fderiv 𝕜 (fderiv 𝕜 f) 0 x x = (2 : 𝕜) • f x := by
  have hd : DifferentiableAt 𝕜 f ((1 : 𝕜) • x) := by rwa [one_smul]
  have h1 : HasDerivAt (fun t : 𝕜 ↦ f (t • x)) (fderiv 𝕜 f x x) 1 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt (1 : 𝕜) ((hasDerivAt_id' (1 : 𝕜)).smul_const x)
    simp only [one_smul] at h
    exact h
  have h2 : HasDerivAt (fun t : 𝕜 ↦ t ^ 2 • f x) ((2 : 𝕜) • f x) 1 := by
    have h := (hasDerivAt_pow 2 (1 : 𝕜)).smul_const (f x)
    convert h using 1
    norm_num
  have hfun : (fun t : 𝕜 ↦ f (t • x)) = fun t ↦ t ^ 2 • f x := funext fun t ↦ hhom t x
  rw [hfun] at h1
  rw [← fderiv_eq_fderiv_fderiv_zero_apply_of_homogeneous_two hf2 hhom x]
  exact h1.unique h2

/-- **The first two Taylor terms of a sum of homogeneous maps**: if `f = a + g₁ + g₂ + g₃ + R`
with `gₖ (c • x) = cᵏ • gₖ x`, all of class `C²`, and `DR(0) = 0`, `D²R(0) = 0`, then
`Df(0) x = g₁ x` and `D²f(0) x x = 2 g₂ x`. -/
theorem fderiv_zero_apply_eq_and_fderiv_fderiv_zero_apply_apply_eq_of_homogeneous
    {f g₁ g₂ g₃ R : E → F} (a : F) (hf : ∀ x, f x = a + g₁ x + g₂ x + g₃ x + R x)
    (h₁ : ContDiff 𝕜 2 g₁) (h₂ : ContDiff 𝕜 2 g₂) (h₃ : ContDiff 𝕜 2 g₃) (hR : ContDiff 𝕜 2 R)
    (hom₁ : ∀ (c : 𝕜) (x : E), g₁ (c • x) = c • g₁ x)
    (hom₂ : ∀ (c : 𝕜) (x : E), g₂ (c • x) = c ^ 2 • g₂ x)
    (hom₃ : ∀ (c : 𝕜) (x : E), g₃ (c • x) = c ^ 3 • g₃ x)
    (hR1 : fderiv 𝕜 R 0 = 0) (hR2 : fderiv 𝕜 (fderiv 𝕜 R) 0 = 0) (x : E) :
    fderiv 𝕜 f 0 x = g₁ x ∧ fderiv 𝕜 (fderiv 𝕜 f) 0 x x = (2 : 𝕜) • g₂ x := by
  have d1 (g : E → F) (hg : ContDiff 𝕜 2 g) : Differentiable 𝕜 g :=
    hg.differentiable (by norm_num)
  have d2 (g : E → F) (hg : ContDiff 𝕜 2 g) : Differentiable 𝕜 (fderiv 𝕜 g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfe : f = fun y ↦ a + g₁ y + g₂ y + g₃ y + R y := funext hf
  have hD : fderiv 𝕜 f =
      fun y ↦ fderiv 𝕜 g₁ y + fderiv 𝕜 g₂ y + fderiv 𝕜 g₃ y + fderiv 𝕜 R y := by
    funext y
    have h := (((((hasFDerivAt_const a y).add (d1 g₁ h₁ y).hasFDerivAt).add
      (d1 g₂ h₂ y).hasFDerivAt).add (d1 g₃ h₃ y).hasFDerivAt).add (d1 R hR y).hasFDerivAt)
    rw [zero_add] at h
    rw [hfe]
    exact h.fderiv
  have hD2 : fderiv 𝕜 (fderiv 𝕜 f) 0 = fderiv 𝕜 (fderiv 𝕜 g₁) 0 +
      fderiv 𝕜 (fderiv 𝕜 g₂) 0 + fderiv 𝕜 (fderiv 𝕜 g₃) 0 + fderiv 𝕜 (fderiv 𝕜 R) 0 := by
    rw [hD]
    exact ((((d2 g₁ h₁ 0).hasFDerivAt.add (d2 g₂ h₂ 0).hasFDerivAt).add
      (d2 g₃ h₃ 0).hasFDerivAt).add (d2 R hR 0).hasFDerivAt).fderiv
  have hg₁ : ∀ y, fderiv 𝕜 g₁ y = fderiv 𝕜 g₁ 0 := by
    intro y
    have h := (fderiv 𝕜 g₁ 0).hasFDerivAt (x := y)
    have he : (⇑(fderiv 𝕜 g₁ 0) : E → F) = g₁ :=
      (funext (eq_fderiv_zero_apply_of_homogeneous (d1 g₁ h₁ 0) hom₁)).symm
    rw [he] at h
    exact h.fderiv
  have hg₁0 : fderiv 𝕜 (fderiv 𝕜 g₁) 0 = 0 :=
    ((hasFDerivAt_const (fderiv 𝕜 g₁ 0) (0 : E)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hg₁)).fderiv
  have hg₂0 : fderiv 𝕜 g₂ 0 = 0 :=
    fderiv_zero_eq_zero_of_homogeneous (k := 0) fun c y ↦ by rw [hom₂ c y]
  have hg₃0 : fderiv 𝕜 g₃ 0 = 0 :=
    fderiv_zero_eq_zero_of_homogeneous (k := 1) fun c y ↦ by rw [hom₃ c y]
  have hg₃00 : fderiv 𝕜 (fderiv 𝕜 g₃) 0 = 0 :=
    fderiv_fderiv_zero_eq_zero_of_homogeneous (k := 0) fun c y ↦ by rw [hom₃ c y]
  have hg₂2 := fderiv_fderiv_zero_apply_apply_of_homogeneous_two (d1 g₂ h₂ x) (d2 g₂ h₂ 0) hom₂
  refine ⟨?_, ?_⟩
  · rw [hD]
    simp only [hg₂0, hg₃0, hR1, add_zero]
    exact (eq_fderiv_zero_apply_of_homogeneous (d1 g₁ h₁ 0) hom₁ x).symm
  · rw [hD2, hg₁0, hg₃00, hR2, zero_add, add_zero, add_zero]
    exact hg₂2

/-! ### Axiom guards -/

/-- info: 'fderiv_fderiv_zero_apply_apply_of_homogeneous_two' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_fderiv_zero_apply_apply_of_homogeneous_two

/-- info: 'fderiv_zero_apply_eq_and_fderiv_fderiv_zero_apply_apply_eq_of_homogeneous' depends on
  axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_zero_apply_eq_and_fderiv_fderiv_zero_apply_apply_eq_of_homogeneous
