/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.QuadraticPolar

/-!
# The second-order remainder of the derivative of a sum of homogeneous maps

For `f = a + g₁ + g₂ + g₃ + R` with `gₖ` homogeneous of degree `k` and of class `C²`,
`Df(x) - Df(0) - D²f(0) x = Dg₃(x) + (DR(x) - DR(0) - D²R(0) x)`
(`fderiv_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq_of_homogeneous`).
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A map homogeneous of degree `k + 2` has derivative `0` at `0`. -/
theorem fderiv_zero_eq_zero_of_homogeneous {f : E → F} {k : ℕ}
    (hhom : ∀ (c : 𝕜) (x : E), f (c • x) = c ^ (k + 2) • f x) : fderiv 𝕜 f 0 = 0 := by
  have h := fderiv_smul_of_homogeneous hhom (0 : 𝕜) (0 : E)
  rwa [zero_smul, zero_pow (Nat.succ_ne_zero _), zero_smul] at h

/-- A map homogeneous of degree `k + 3` has second derivative `0` at `0`. -/
theorem fderiv_fderiv_zero_eq_zero_of_homogeneous {f : E → F} {k : ℕ}
    (hhom : ∀ (c : 𝕜) (x : E), f (c • x) = c ^ (k + 3) • f x) :
    fderiv 𝕜 (fderiv 𝕜 f) 0 = 0 := by
  have h1 (c : 𝕜) (x : E) : f (c • x) = c ^ (k + 1 + 2) • f x := by
    rw [hhom c x, show k + 1 + 2 = k + 3 by omega]
  refine fderiv_zero_eq_zero_of_homogeneous (k := k) fun c x ↦ ?_
  rw [fderiv_smul_of_homogeneous h1 c x, show k + 1 + 1 = k + 2 by omega]

/-- **The derivative of a map homogeneous of degree two is linear in the point**: if
`f (c • x) = c² • f x` and `Df` is differentiable at `0`, then `Df(x) = D²f(0) x`. -/
theorem fderiv_eq_fderiv_fderiv_zero_apply_of_homogeneous_two {f : E → F}
    (hf : DifferentiableAt 𝕜 (fderiv 𝕜 f) 0)
    (hhom : ∀ (c : 𝕜) (x : E), f (c • x) = c ^ 2 • f x) (x : E) :
    fderiv 𝕜 f x = fderiv 𝕜 (fderiv 𝕜 f) 0 x := by
  have h0 (c : 𝕜) (y : E) : f (c • y) = c ^ (0 + 2) • f y := by rw [hhom c y]
  refine eq_fderiv_zero_apply_of_homogeneous hf (fun c y ↦ ?_) x
  rw [fderiv_smul_of_homogeneous h0 c y, zero_add, pow_one]

/-- **The second-order remainder of the derivative of a sum of homogeneous maps**: if
`f = a + g₁ + g₂ + g₃ + R` with `gₖ (c • x) = cᵏ • gₖ x` and `g₁`, `g₂`, `g₃`, `R` of class `C²`,
then `Df(x) - Df(0) - D²f(0) x = Dg₃(x) + (DR(x) - DR(0) - D²R(0) x)`. -/
theorem fderiv_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq_of_homogeneous
    {f g₁ g₂ g₃ R : E → F} (a : F) (hf : ∀ x, f x = a + g₁ x + g₂ x + g₃ x + R x)
    (h₁ : ContDiff 𝕜 2 g₁) (h₂ : ContDiff 𝕜 2 g₂) (h₃ : ContDiff 𝕜 2 g₃) (hR : ContDiff 𝕜 2 R)
    (hom₁ : ∀ (c : 𝕜) (x : E), g₁ (c • x) = c • g₁ x)
    (hom₂ : ∀ (c : 𝕜) (x : E), g₂ (c • x) = c ^ 2 • g₂ x)
    (hom₃ : ∀ (c : 𝕜) (x : E), g₃ (c • x) = c ^ 3 • g₃ x) (x : E) :
    fderiv 𝕜 f x - fderiv 𝕜 f 0 - fderiv 𝕜 (fderiv 𝕜 f) 0 x =
      fderiv 𝕜 g₃ x + (fderiv 𝕜 R x - fderiv 𝕜 R 0 - fderiv 𝕜 (fderiv 𝕜 R) 0 x) := by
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
  have hg₂ := fderiv_eq_fderiv_fderiv_zero_apply_of_homogeneous_two (d2 g₂ h₂ 0) hom₂ x
  have hg₂0 : fderiv 𝕜 g₂ 0 = 0 :=
    fderiv_zero_eq_zero_of_homogeneous (k := 0) fun c y ↦ by rw [hom₂ c y]
  have hg₃0 : fderiv 𝕜 g₃ 0 = 0 :=
    fderiv_zero_eq_zero_of_homogeneous (k := 1) fun c y ↦ by rw [hom₃ c y]
  have hg₃00 : fderiv 𝕜 (fderiv 𝕜 g₃) 0 = 0 :=
    fderiv_fderiv_zero_eq_zero_of_homogeneous (k := 0) fun c y ↦ by rw [hom₃ c y]
  rw [hD2, hD]
  simp only [hg₁ x, hg₂, hg₂0, hg₃0, hg₁0, hg₃00, _root_.add_apply, _root_.zero_apply]
  abel

/-- info: 'fderiv_zero_eq_zero_of_homogeneous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_zero_eq_zero_of_homogeneous

/-- info: 'fderiv_fderiv_zero_eq_zero_of_homogeneous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_fderiv_zero_eq_zero_of_homogeneous

/-- info: 'fderiv_eq_fderiv_fderiv_zero_apply_of_homogeneous_two' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_eq_fderiv_fderiv_zero_apply_of_homogeneous_two

/-- info: 'fderiv_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq_of_homogeneous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq_of_homogeneous
