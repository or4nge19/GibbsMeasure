/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Topology.Algebra.Module.Star

/-!
# The identity principle on the self-adjoint part

For complex normed spaces `E`, `F` with a conjugate-linear involution `star`, a holomorphic map
`f : E → F` which maps the self-adjoint points near `0` to self-adjoint points commutes with the
star near `0`, and then on every preconnected domain of holomorphy that contains `0` and is
closed under the star. The self-adjoint part is a totally real subspace: through every `z` passes
the complex line `t ↦ x + t y`, `x`, `y` self-adjoint, `z = x + i y`, `z⋆ = x - i y`, on which
`t ↦ f (x + t y) - (f (x + t̄ y))⋆` is holomorphic and vanishes on the real axis.

## Main statements

* `HasDerivAt.star_comp_conj`: `t ↦ (φ (t̄))⋆` is holomorphic, with derivative `(φ′(t̄))⋆`.
* `AnalyticAt.eventually_apply_star_eq`: real on the self-adjoint points near `0` ⇒
  `f (z⋆) = (f z)⋆` near `0`.
* `AnalyticOnNhd.apply_star_eq`: the same on a preconnected domain of holomorphy closed under the
  star (the real identity theorem, from the statement near `0`).
* `fderiv_star_apply_of_eventually`: at a self-adjoint point the derivative of such a map commutes
  with the star.

## Searches

Mathlib `d13f23b7`: `DifferentiableAt.conj_conj` (functions `ℂ → ℂ` only),
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`,
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`; the carrier's
`Complex.eq_of_forall_ofReal_eq` (`RealAxis`) is the case `E = ℂ` of entire functions. No identity
principle on the self-adjoint part of a normed space with a star.
-/

@[expose] public section

open Filter Topology Metric ComplexConjugate Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
  [StarModule ℂ E] [ContinuousStar E] [NormedAddCommGroup F] [NormedSpace ℂ F] [StarAddMonoid F]
  [StarModule ℂ F] [ContinuousStar F]

/-- **The conjugate of a holomorphic curve at the conjugate point is holomorphic**:
`t ↦ (φ (t̄))⋆` has the derivative `(φ′)⋆` at `t` when `φ` has the derivative `φ′` at `t̄`. -/
theorem HasDerivAt.star_comp_conj {φ : ℂ → F} {φ' : F} {t : ℂ} (h : HasDerivAt φ φ' (conj t)) :
    HasDerivAt (fun s ↦ star (φ (conj s))) (star φ') t := by
  have h1 : HasFDerivAt (𝕜 := ℝ) φ
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) φ').restrictScalars ℝ) (conjCLE t) := by
    rw [conjCLE_apply]
    exact h.hasFDerivAt.restrictScalars ℝ
  have h3 := (starL' ℝ : F ≃L[ℝ] F).hasFDerivAt.comp t (h1.comp t conjCLE.hasFDerivAt)
  have h4 : HasFDerivAt (𝕜 := ℝ) (fun s ↦ star (φ (conj s)))
      ((starL' ℝ : F ≃L[ℝ] F).toContinuousLinearMap.comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) φ').restrictScalars ℝ).comp
          (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap)) t := h3
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ h4 ?_)
  refine ContinuousLinearMap.ext fun s ↦ ?_
  simp [star_smul]

/-- **The identity principle on the self-adjoint part, near `0`**: a map holomorphic at `0` that
maps the self-adjoint points near `0` to self-adjoint points commutes with the star near `0`. -/
theorem AnalyticAt.eventually_apply_star_eq [CompleteSpace F] {f : E → F}
    (hf : AnalyticAt ℂ f 0) (hreal : ∀ᶠ x in 𝓝 (0 : E), star x = x → star (f x) = f x) :
    ∀ᶠ z in 𝓝 (0 : E), f (star z) = star (f z) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and hreal)
  have hre : Tendsto (fun z : E ↦ (2⁻¹ : ℂ) • (z + star z)) (𝓝 0) (𝓝 0) :=
    ((continuous_id.add continuous_star).const_smul (2⁻¹ : ℂ)).tendsto' 0 0 (by simp)
  have him : Tendsto (fun z : E ↦ (2⁻¹ : ℂ) • ((-I) • (z - star z))) (𝓝 0) (𝓝 0) :=
    (((continuous_id.sub continuous_star).const_smul (-I)).const_smul (2⁻¹ : ℂ)).tendsto' 0 0
      (by simp)
  have hρ4 : 0 < ρ / 4 := by positivity
  filter_upwards [Metric.tendsto_nhds.1 hre (ρ / 4) hρ4, Metric.tendsto_nhds.1 him (ρ / 4) hρ4]
    with z hx hy
  rw [dist_zero_right] at hx hy
  obtain ⟨x, hxdef⟩ : ∃ x : E, x = (2⁻¹ : ℂ) • (z + star z) := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : E, y = (2⁻¹ : ℂ) • ((-I) • (z - star z)) := ⟨_, rfl⟩
  rw [← hxdef] at hx
  rw [← hydef] at hy
  have hxs : star x = x := by
    rw [hxdef, star_smul, star_add, star_star, add_comm (star z) z,
      show star (2⁻¹ : ℂ) = 2⁻¹ by simp]
  have hys : star y = y := by
    simp only [hydef, star_smul, star_sub, star_star, Complex.star_def, map_inv₀, map_ofNat,
      map_neg, Complex.conj_I, neg_neg]
    rw [← neg_sub, smul_neg, neg_smul]
  have hI : I * (2⁻¹ * -I) = (2⁻¹ : ℂ) := by linear_combination (-(2⁻¹ : ℂ)) * I_sq
  have hz : x + I • y = z := by
    rw [hxdef, hydef]
    simp only [smul_smul]
    rw [hI]
    module
  have hzs : star z = x + conj I • y := by
    rw [← hz, star_add, star_smul, hxs, hys, Complex.star_def]
  -- the complex line through `z`
  have hmem (t : ℂ) (ht : ‖t‖ < 2) : x + t • y ∈ ball (0 : E) ρ := by
    rw [mem_ball_zero_iff]
    have h2 : ‖t‖ * ‖y‖ ≤ 2 * (ρ / 4) := mul_le_mul ht.le hy.le (norm_nonneg y) zero_le_two
    calc ‖x + t • y‖ ≤ ‖x‖ + ‖t‖ * ‖y‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
      _ < ρ := by linarith
  have hφ (t : ℂ) (ht : ‖t‖ < 2) : DifferentiableAt ℂ (fun s : ℂ ↦ f (x + s • y)) t :=
    (hball _ (hmem t ht)).1.differentiableAt.comp t
      ((differentiableAt_id.smul_const y).const_add x)
  obtain ⟨g, hgdef⟩ : ∃ g : ℂ → F, g = fun t ↦ f (x + t • y) - star (f (x + conj t • y)) :=
    ⟨_, rfl⟩
  have hg : AnalyticOnNhd ℂ g (ball 0 2) := by
    rw [hgdef]
    refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) isOpen_ball
    have ht' : ‖t‖ < 2 := mem_ball_zero_iff.1 ht
    have hc : ‖conj t‖ < 2 := by rwa [Complex.norm_conj]
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ star (f (x + conj s • y))) t :=
      (hφ (conj t) hc).hasDerivAt.star_comp_conj.differentiableAt
    exact ((hφ t ht').sub h2).differentiableWithinAt
  -- `g` vanishes on the real axis
  have hreal' : ∀ s : ℝ, |s| < 2 → g s = 0 := fun s hs ↦ by
    have hs' : ‖(s : ℂ)‖ < 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hw : star (x + (s : ℂ) • y) = x + (s : ℂ) • y := by
      rw [star_add, star_smul, hxs, hys, Complex.star_def, Complex.conj_ofReal]
    simp only [hgdef, Complex.conj_ofReal]
    rw [(hball _ (hmem _ hs')).2 hw, sub_self]
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), g t = 0 := by
    have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa using hs
    have hev : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), g (s : ℂ) = 0 := by
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < 2 :=
        (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds two_pos)
      exact (eventually_nhdsWithin_of_eventually_nhds h2).mono fun s hs ↦ hreal' s hs
    exact ht.frequently hev.frequently
  have hzero := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self two_pos) hfreq
    (mem_ball_zero_iff.2 (by simp : ‖I‖ < 2))
  simp only [hgdef, Pi.zero_apply, sub_eq_zero] at hzero
  rw [hz, ← hzs] at hzero
  rw [hzero, star_star]

/-- **The identity principle on the self-adjoint part, from `0` to a domain**: a map holomorphic on
a preconnected set `U ∋ 0` closed under the star which commutes with the star near `0` commutes
with it on `U` (the real identity theorem for `z ↦ f (z⋆) - (f z)⋆`). -/
theorem AnalyticOnNhd.apply_star_eq_of_eventually [CompleteSpace F] {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) (h0 : (0 : E) ∈ U)
    (hstar : ∀ x ∈ U, star x ∈ U) (hloc : ∀ᶠ z in 𝓝 (0 : E), f (star z) = star (f z))
    {z : E} (hz : z ∈ U) : f (star z) = star (f z) := by
  have hG : AnalyticOnNhd ℝ (fun w ↦ f (star w) - star (f w)) U := fun w hw ↦ by
    have h1 : AnalyticAt ℝ f (star w) := (hf _ (hstar w hw)).restrictScalars
    have h2 : AnalyticAt ℝ (fun w : E ↦ star w) w :=
      (starL' ℝ : E ≃L[ℝ] E).toContinuousLinearMap.analyticAt w
    have h3 : AnalyticAt ℝ (fun v : F ↦ star v) (f w) :=
      (starL' ℝ : F ≃L[ℝ] F).toContinuousLinearMap.analyticAt (f w)
    exact (h1.comp h2).sub (h3.comp (hf w hw).restrictScalars)
  have h := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0
    (hloc.mono fun w hw ↦ by simp only [Pi.zero_apply, hw, sub_self]) hz
  exact sub_eq_zero.1 h

/-- **The identity principle on the self-adjoint part**: a map holomorphic on a preconnected set
`U ∋ 0` closed under the star, which maps the self-adjoint points near `0` to self-adjoint points,
commutes with the star on `U`. -/
theorem AnalyticOnNhd.apply_star_eq [CompleteSpace F] {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) (h0 : (0 : E) ∈ U)
    (hstar : ∀ x ∈ U, star x ∈ U) (hreal : ∀ᶠ x in 𝓝 (0 : E), star x = x → star (f x) = f x)
    {z : E} (hz : z ∈ U) : f (star z) = star (f z) :=
  hf.apply_star_eq_of_eventually hU h0 hstar ((hf 0 h0).eventually_apply_star_eq hreal) hz

/-- **The derivative of a star-equivariant map at a self-adjoint point commutes with the star**:
if `f (z⋆) = (f z)⋆` near `x₀ = x₀⋆` and `f` is differentiable at `x₀`, then
`f′(x₀) v⋆ = (f′(x₀) v)⋆` (the real derivatives of `f ∘ star` and `star ∘ f` agree). -/
theorem fderiv_star_apply_of_eventually {f : E → F} {x₀ : E} (hx₀ : star x₀ = x₀)
    (hf : DifferentiableAt ℂ f x₀) (hloc : ∀ᶠ z in 𝓝 x₀, f (star z) = star (f z)) (v : E) :
    fderiv ℂ f x₀ (star v) = star (fderiv ℂ f x₀ v) := by
  have hf₁ : HasFDerivAt (𝕜 := ℝ) f ((fderiv ℂ f x₀).restrictScalars ℝ)
      ((starL' ℝ : E ≃L[ℝ] E) x₀) := by
    rw [starL'_apply, hx₀]
    exact hf.hasFDerivAt.restrictScalars ℝ
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun z ↦ f (star z))
      (((fderiv ℂ f x₀).restrictScalars ℝ).comp
        (starL' ℝ : E ≃L[ℝ] E).toContinuousLinearMap) x₀ :=
    hf₁.comp x₀ (starL' ℝ : E ≃L[ℝ] E).hasFDerivAt
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun z ↦ star (f z))
      ((starL' ℝ : F ≃L[ℝ] F).toContinuousLinearMap.comp
        ((fderiv ℂ f x₀).restrictScalars ℝ)) x₀ :=
    (starL' ℝ : F ≃L[ℝ] F).hasFDerivAt.comp x₀ (hf.hasFDerivAt.restrictScalars ℝ)
  have h := congrArg (fun T : E →L[ℝ] F ↦ T v) (h1.unique (h2.congr_of_eventuallyEq hloc))
  simpa using h
