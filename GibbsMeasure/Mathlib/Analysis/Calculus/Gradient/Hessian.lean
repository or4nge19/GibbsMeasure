/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The Hessian operator

For `f : E → ℝ` on a real inner product space, the derivative of the gradient,
`fderiv ℝ (∇ f) x : E →L[ℝ] E`, is the **Hessian operator** of `f` at `x`:

* `inner_fderiv_gradient_apply`: its form is the second derivative,
  `⟪f″ₒₚ(x) u, v⟫ = f″(x) u v`, as soon as `fderiv ℝ f` is differentiable at `x`
  (`differentiableAt_gradient`);
* `isSymmetric_fderiv_gradient`: it is symmetric when `f` is `C²` at `x`;
* `inner_fderiv_gradient_self`: its quadratic form is the second derivative along the line,
  `⟪f″ₒₚ(x) u, u⟫ = (d/dt)² f (x + t u) |₀`, from `deriv_deriv_comp_add_smul`
  (`(d/dt)² f (x + t y) |₀ = f″(x) y y` for `f` `C²` at `x`, any normed target);
* `ContinuousLinearMap.opNorm_le_of_abs_inner_self_le`: a symmetric operator is bounded by the
  bound of its form, `|⟪T u, u⟫| ≤ c ‖u‖²` for all `u` gives `‖T‖ ≤ c`.

A quadratic form given as a second derivative along lines (a Hessian in a chart) is thereby the
form of one symmetric operator, to which the operator theory of `ConstrainedGreen` applies.

## Searches

Mathlib `d13f23b7`: `gradient`, `IsSymmSndFDerivAt`, `ContDiffAt.isSymmSndFDerivAt`,
`InnerProductSpace.toDual_symm_apply`, `ContinuousLinearMap.norm_eq_iSup_rayleighQuotient`;
`hessian`: no match (no Hessian operator); no second derivative along a line in terms of
`fderiv ℝ (fderiv ℝ f)`. Carrier: `deriv_deriv_comp_mul_left` (`ParametricLine`, rescaled lines
only).
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace Gradient

section Line

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The second derivative along a line**: for `f` `C²` at `x`,
`(d/dt)² f (x + t y) |₀ = f″(x) y y`. -/
theorem deriv_deriv_comp_add_smul {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (y : E) :
    deriv (deriv fun t : ℝ ↦ f (x + t • y)) 0 = fderiv ℝ (fderiv ℝ f) x y y := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x
  have hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have htend : Tendsto (fun t : ℝ ↦ x + t • y) (𝓝 0) (𝓝 x) := by
    have h : Continuous fun t : ℝ ↦ x + t • y := by fun_prop
    have h' := h.tendsto 0
    rwa [zero_smul, add_zero] at h'
  have hd : deriv (fun t : ℝ ↦ f (x + t • y)) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (x + t • y) y :=
    (htend.eventually hev).mono fun t ht ↦ (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [hd.deriv_eq]
  have h₁ : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • y)) (fderiv ℝ (fderiv ℝ f) x y) 0 :=
    h₁.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
  exact (h₂.clm_apply (hasDerivAt_const 0 y)).deriv.trans (by simp)

end Line

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x : E}

/-- The gradient has the derivative `u ↦ (f″(x) u)♯` where `fderiv ℝ f` is differentiable. -/
theorem exists_hasFDerivAt_gradient (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    ∃ T : E →L[ℝ] E, HasFDerivAt (∇ f) T x ∧
      ∀ u v, ⟪T u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v := by
  set B := fderiv ℝ (fderiv ℝ f) x
  let T : E →L[ℝ] E :=
    { toFun := fun u ↦ (toDual ℝ E).symm (B u)
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp
      cont := (toDual ℝ E).symm.continuous.comp B.continuous }
  refine ⟨T, ?_, fun u v ↦ toDual_symm_apply⟩
  have hB := hasFDerivAt_iff_isLittleO_nhds_zero.1 h.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (hB.norm_left.congr_left fun k ↦ ?_).of_norm_left
  have hk : ∇ f (x + k) - ∇ f x - T k =
      (toDual ℝ E).symm (fderiv ℝ f (x + k) - fderiv ℝ f x - B k) := by
    simp [gradient, T, map_sub]
  rw [hk, LinearIsometryEquiv.norm_map]

theorem differentiableAt_gradient (h : DifferentiableAt ℝ (fderiv ℝ f) x) :
    DifferentiableAt ℝ (∇ f) x :=
  let ⟨_, hT, _⟩ := exists_hasFDerivAt_gradient h
  hT.differentiableAt

/-- **The form of the Hessian operator is the second derivative**:
`⟪(∇ f)′(x) u, v⟫ = f″(x) u v`. -/
theorem inner_fderiv_gradient_apply (h : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : E) :
    ⟪fderiv ℝ (∇ f) x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v := by
  obtain ⟨T, hT, hTB⟩ := exists_hasFDerivAt_gradient h
  rw [hT.fderiv, hTB]

/-- **The Hessian operator of a `C²` function is symmetric.** -/
theorem isSymmetric_fderiv_gradient (hf : ContDiffAt ℝ 2 f x) :
    (fderiv ℝ (∇ f) x : E →ₗ[ℝ] E).IsSymmetric := fun u v ↦ by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hf.isSymmSndFDerivAt (by simp)
  change ⟪fderiv ℝ (∇ f) x u, v⟫_ℝ = ⟪u, fderiv ℝ (∇ f) x v⟫_ℝ
  rw [inner_fderiv_gradient_apply h, real_inner_comm, inner_fderiv_gradient_apply h, hs]

/-- **The quadratic form of the Hessian operator is the second derivative along lines**:
`⟪(∇ f)′(x) u, u⟫ = (d/dt)² f (x + t u) |₀`. -/
theorem inner_fderiv_gradient_self (hf : ContDiffAt ℝ 2 f x) (u : E) :
    ⟪fderiv ℝ (∇ f) x u, u⟫_ℝ = deriv (deriv fun t : ℝ ↦ f (x + t • u)) 0 := by
  rw [inner_fderiv_gradient_apply
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)),
    deriv_deriv_comp_add_smul hf]

end Hessian

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A symmetric operator is bounded by the bound of its form**: `|⟪T u, u⟫| ≤ c ‖u‖²` for all
`u` gives `‖T‖ ≤ c`. -/
theorem opNorm_le_of_abs_inner_self_le {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ u, |⟪T u, u⟫_ℝ| ≤ c * ‖u‖ ^ 2) : ‖T‖ ≤ c := by
  rw [T.norm_eq_iSup_rayleighQuotient hT]
  refine ciSup_le fun u ↦ ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using hc
  · have hu2 : 0 < ‖u‖ ^ 2 := by positivity
    rw [rayleighQuotient, reApplyInnerSelf_apply, abs_div, abs_of_pos hu2, div_le_iff₀ hu2]
    simpa using h u

end ContinuousLinearMap
