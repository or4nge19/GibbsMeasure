/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Second-derivative criteria for minima in several variables

For `f : E → ℝ` on a real normed space with derivative `f' x` and second derivative `f'' x` at
every point of a convex set `D` (not necessarily open), and a submodule `T` of directions:

* `Convex.add_fderiv_add_le_of_le_hessian`: if `m ‖h‖² ≤ f'' x h h` on `D` for `h ∈ T`, then
  `f x + f' x (y - x) + m / 2 ‖y - x‖² ≤ f y` for `x, y ∈ D` with `y - x ∈ T` (convexity along the
  segment, `convexOn_of_hasDerivWithinAt2_nonneg`, and the tangent line below a convex function,
  `ConvexOn.le_slope_of_hasDerivAt`);
* `Convex.eq_of_le_hessian`: for `m > 0`, two points of `D` critical along `T` whose difference
  lies in `T` coincide;
* `Convex.isMinOn_inter_mk'_of_hessian_nonneg`: if `0 ≤ f'' x h h` on `D` for `h ∈ T`, a point
  `x ∈ D` critical along `T` (`f' x h = 0` for `h ∈ T`) is a minimum of `f` on `D ∩ (x + T)`
  (`AffineSubspace.mk' x T`); witness `ContinuousLinearMap.isMinOn_inter_mk'_ker` (a continuous
  linear functional, critical only along its kernel).

Searched (pin `d13f23b7`): Mathlib has the one-dimensional criteria (`convexOn_of_deriv2_nonneg`,
`ConvexOn.isMinOn_of_rightDeriv_eq_zero`) and `IsMinOn.of_isLocalMinOn_of_convexOn`, but no
second-derivative criterion in several variables. Intended home: `Mathlib/Analysis/Convex/Deriv`.
-/

@[expose] public section

open Set

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ}
  {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ} {m : ℝ}

/-- **A Hessian bounded below along a subspace gives quadratic growth along it**: if on a convex
set the second derivative of `f` is at least `m ‖h‖²` in the directions `h ∈ T`, then
`f x + f' x (y - x) + m / 2 ‖y - x‖² ≤ f y` whenever `y - x ∈ T`. -/
theorem add_fderiv_add_le_of_le_hessian (hD : Convex ℝ D) (T : Submodule ℝ E)
    (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x) (hf' : ∀ x ∈ D, HasFDerivAt f' (f'' x) x)
    (hm : ∀ x ∈ D, ∀ h ∈ T, m * ‖h‖ ^ 2 ≤ f'' x h h) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : y - x ∈ T) :
    f x + f' x (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  set ℓ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y with hℓ
  set S : Set ℝ := ℓ ⁻¹' D with hS
  have hSc : Convex ℝ S := hD.affine_preimage ℓ
  have h0 : (0 : ℝ) ∈ S := by simpa [hS, hℓ] using hx
  have h1 : (1 : ℝ) ∈ S := by simpa [hS, hℓ] using hy
  set c := m * ‖y - x‖ ^ 2 with hc
  have hline (t : ℝ) : HasDerivAt ℓ (y - x) t := AffineMap.hasDerivAt_lineMap
  -- the function along the segment, minus the quadratic
  have hg (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun t ↦ f (ℓ t) - c / 2 * t ^ 2) (f' (ℓ t) (y - x) - c * t) t := by
    have h₁ := (hf _ ht).comp_hasDerivAt t (hline t)
    have h₂ := ((hasDerivAt_pow 2 t).const_mul (c / 2))
    refine (h₁.sub h₂).congr_deriv ?_
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
    ring
  have hg' (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun t ↦ f' (ℓ t) (y - x) - c * t) (f'' (ℓ t) (y - x) (y - x) - c) t := by
    have h₁ := (hf' _ ht).comp_hasDerivAt t (hline t)
    have h₂ := h₁.clm_apply (hasDerivAt_const t (y - x))
    simp only [map_zero, add_zero] at h₂
    refine (h₂.sub ((hasDerivAt_id t).const_mul c)).congr_deriv ?_
    rw [mul_one]
  have hconv : ConvexOn ℝ S (fun t ↦ f (ℓ t) - c / 2 * t ^ 2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg hSc
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hg' t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht' : t ∈ S := interior_subset ht
    have := hm _ ht' (y - x) hxy
    rw [hc]
    linarith
  have hslope := hconv.le_slope_of_hasDerivAt h0 h1 zero_lt_one (hg 0 h0)
  rw [slope_def_field] at hslope
  simp only [hℓ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, mul_zero, sub_zero,
    div_one, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hslope
  rw [hc] at hslope
  linarith

/-- **Two critical points along a subspace coincide** under a Hessian bound `m ‖h‖²`, `m > 0`, in
the directions of `T` on a convex set: if `x, y ∈ D`, `y - x ∈ T` and `f' x`, `f' y` vanish on
`T`, then `x = y`. -/
theorem eq_of_le_hessian (hD : Convex ℝ D) (T : Submodule ℝ E)
    (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x) (hf' : ∀ x ∈ D, HasFDerivAt f' (f'' x) x)
    (hm : ∀ x ∈ D, ∀ h ∈ T, m * ‖h‖ ^ 2 ≤ f'' x h h) (hm0 : 0 < m) {x y : E} (hx : x ∈ D)
    (hy : y ∈ D) (hxy : y - x ∈ T) (hx' : ∀ h ∈ T, f' x h = 0) (hy' : ∀ h ∈ T, f' y h = 0) :
    x = y := by
  have hyx : x - y ∈ T := by simpa using T.neg_mem hxy
  have h₁ := hD.add_fderiv_add_le_of_le_hessian T hf hf' hm hx hy hxy
  have h₂ := hD.add_fderiv_add_le_of_le_hessian T hf hf' hm hy hx hyx
  rw [hx' _ hxy] at h₁
  rw [hy' _ hyx, norm_sub_rev] at h₂
  have h : m * ‖y - x‖ ^ 2 ≤ 0 := by linarith
  have h' : ‖y - x‖ ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    exact (mul_pos hm0 hc).not_ge h
  have : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-- **A critical point along a subspace of a function convex along it is a minimum on the affine
slice**: if `0 ≤ f'' z h h` for `z ∈ D` and `h ∈ T`, and `f' x` vanishes on `T` at `x ∈ D`, then
`x` minimises `f` on `D ∩ (x + T)`. -/
theorem isMinOn_inter_mk'_of_hessian_nonneg (hD : Convex ℝ D) (T : Submodule ℝ E)
    (hf : ∀ x ∈ D, HasFDerivAt f (f' x) x) (hf' : ∀ x ∈ D, HasFDerivAt f' (f'' x) x)
    (h0 : ∀ x ∈ D, ∀ h ∈ T, 0 ≤ f'' x h h) {x : E} (hx : x ∈ D)
    (hcrit : ∀ h ∈ T, f' x h = 0) :
    IsMinOn f (D ∩ AffineSubspace.mk' x T) x := by
  refine isMinOn_iff.2 fun y hy ↦ ?_
  have hxy : y - x ∈ T := AffineSubspace.mem_mk'.1 hy.2
  have h := hD.add_fderiv_add_le_of_le_hessian (m := 0) T hf hf'
    (fun z hz h hh ↦ by simpa using h0 z hz h hh) hx hy.1 hxy
  rw [hcrit _ hxy] at h
  simpa using h

end Convex

/-- **Witness** for `Convex.isMinOn_inter_mk'_of_hessian_nonneg`: a continuous linear functional
`φ` (derivative `φ`, second derivative `0`) is critical along its kernel, hence minimal at every
`x` on the affine hyperplane `x + ker φ`, although for `φ ≠ 0` it has no critical point. -/
theorem ContinuousLinearMap.isMinOn_inter_mk'_ker {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : E →L[ℝ] ℝ) (x : E) :
    IsMinOn φ (univ ∩ AffineSubspace.mk' x (LinearMap.ker (φ : E →ₗ[ℝ] ℝ))) x :=
  convex_univ.isMinOn_inter_mk'_of_hessian_nonneg (f' := fun _ ↦ φ) (f'' := fun _ ↦ 0) _
    (fun _ _ ↦ φ.hasFDerivAt) (fun z _ ↦ hasFDerivAt_const φ z) (fun _ _ _ _ ↦ by simp)
    (mem_univ x) fun _ hh ↦ hh
