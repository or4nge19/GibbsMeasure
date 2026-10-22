/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Hessian of `x ↦ ‖x‖⁻²`

On a real inner product space, away from `0`:

* `fderiv_inv_norm_sq_apply`: `D(‖·‖⁻²)(y) v = -2 ⟪y, v⟫ / ‖y‖⁴`;
* `iteratedFDeriv_two_inv_norm_sq`: `D²(‖·‖⁻²)(x)(u, v) = 8 ⟪x, u⟫ ⟪x, v⟫ / ‖x‖⁶ - 2 ⟪u, v⟫ / ‖x‖⁴`.

In `ℝ⁴`, `(4π² ‖x‖²)⁻¹` is the Green function of `-Δ`, and its Hessian is the covariance of the
curvature of the free Maxwell field.
-/

@[expose] public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasFDerivAt_inv_norm_sq {y : E} (hy : y ≠ 0) :
    HasFDerivAt (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (-((‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y)) y :=
  (hasDerivAt_inv (by positivity : ‖y‖ ^ 2 ≠ 0)).comp_hasFDerivAt y
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt

theorem fderiv_inv_norm_sq_apply {y : E} (hy : y ≠ 0) (v : E) :
    fderiv ℝ (fun x : E ↦ (‖x‖ ^ 2)⁻¹) y v = -(2 * ⟪y, v⟫) / ‖y‖ ^ 4 := by
  rw [(hasFDerivAt_inv_norm_sq hy).fderiv, smul_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul]
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  field_simp
  ring

/-- **The Hessian of `‖·‖⁻²`**: `D²(‖·‖⁻²)(x)(u, v) = 8 ⟪x, u⟫ ⟪x, v⟫ / ‖x‖⁶ - 2 ⟪u, v⟫ / ‖x‖⁴`
for `x ≠ 0`. -/
theorem iteratedFDeriv_two_inv_norm_sq {x : E} (hx : x ≠ 0) (u v : E) :
    iteratedFDeriv ℝ 2 (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x ![u, v] =
      8 * ⟪x, u⟫ * ⟪x, v⟫ / ‖x‖ ^ 6 - 2 * ⟪u, v⟫ / ‖x‖ ^ 4 := by
  set G : E → ℝ := fun y ↦ (‖y‖ ^ 2)⁻¹
  have hG : ContDiffAt ℝ 2 G x := (contDiff_norm_sq ℝ).contDiffAt.inv (by positivity)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  -- the second derivative along `u` of the first derivative along `v`
  have hclm := fderiv_clm_apply (c := fderiv ℝ G) (u := fun _ : E ↦ v) hdiff
    (differentiableAt_const v)
  have h1 : fderiv ℝ (fderiv ℝ G) x u v = fderiv ℝ (fun y ↦ fderiv ℝ G y v) x u := by
    rw [hclm]
    simp
  rw [h1]
  have hev : (fun y ↦ fderiv ℝ G y v) =ᶠ[nhds x] fun y ↦ -(2 * ⟪y, v⟫) * ((‖y‖ ^ 2)⁻¹) ^ 2 :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ by
      change fderiv ℝ G y v = _
      rw [fderiv_inv_norm_sq_apply hy v]
      have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      field_simp
  rw [hev.fderiv_eq]
  have h0 : HasFDerivAt (fun y : E ↦ ⟪y, v⟫) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt (x := x) using 1
    funext y
    rw [innerSL_apply_apply, real_inner_comm]
  have hsq := (hasFDerivAt_inv_norm_sq hx).pow 2
  have hd : HasFDerivAt (fun y ↦ -(2 * ⟪y, v⟫) * ((‖y‖ ^ 2)⁻¹) ^ 2) _ x :=
    (h0.const_mul 2).neg.mul hsq
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply,
    Pi.neg_apply]
  rw [real_inner_comm u v]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h2 : ‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2 = 1 := by field_simp
  field_simp
  linear_combination (⟪x, v⟫ * ⟪x, u⟫ * 8) * h2
