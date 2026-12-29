/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import all Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local separation of critical points on fibres

A quadratic bound on the central fibre detects null directions of its Hessian.
-/

@[expose] public section

open Filter Topology Function

/-- Only directions in the kernel of the linear observation need a lower bound. -/
theorem HasStrictFDerivAt.exists_injOn_prodMk_of_injective {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [AddCommGroup G] [Module 𝕜 G]
    {f : E → F} {D : E →L[𝕜] F} {a : E} (h : HasStrictFDerivAt f D a)
    (P : E →ₗ[𝕜] G) [FiniteDimensional 𝕜 (LinearMap.ker P)]
    (hi : ∀ v, P v = 0 → D v = 0 → v = 0) :
    ∃ s ∈ 𝓝 a, Set.InjOn (fun x ↦ (P x, f x)) s := by
  let T := D.comp (LinearMap.ker P).subtypeL
  have ht : Injective T := (injective_iff_map_eq_zero _).2 fun v hv ↦
    Subtype.ext (hi v v.property hv)
  obtain ⟨K, hK, hT⟩ := T.toLinearMap.injective_iff_antilipschitz.mp ht
  obtain ⟨c, hc, hcK⟩ := exists_between (inv_pos.mpr hK)
  obtain ⟨s, hs, hlin⟩ := h.approximates_deriv_on_nhds (.inr hc)
  refine ⟨s, hs, fun x hx y hy he ↦ ?_⟩
  obtain ⟨hp, hf⟩ := Prod.mk.inj he
  let v : LinearMap.ker P := ⟨x - y, LinearMap.sub_mem_ker_iff.mpr hp⟩
  have hlo : (K : ℝ)⁻¹ * ‖x - y‖ ≤ ‖D (x - y)‖ := by
    have H : AntilipschitzWith K T := hT
    have hv := H.mul_le_dist v 0
    rw [dist_zero_right, map_zero, dist_zero_right] at hv
    exact hv
  have hhi : ‖D (x - y)‖ ≤ (c : ℝ) * ‖x - y‖ := by
    simpa only [hf, sub_self, zero_sub, norm_neg] using hlin x hx y hy
  by_contra hne
  exact (mul_lt_mul_of_pos_right (show (c : ℝ) < (K : ℝ)⁻¹ by exact_mod_cast hcK)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge (hlo.trans hhi)

/-- An injective strict derivative on a finite-dimensional source gives local injectivity
even when the dimensions differ. -/
theorem HasStrictFDerivAt.exists_injOn_of_injective {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {D : E →L[𝕜] F} {a : E} (h : HasStrictFDerivAt f D a) (hi : Injective D) :
    ∃ s ∈ 𝓝 a, Set.InjOn f s := by
  obtain ⟨s, hs, h'⟩ := h.exists_injOn_prodMk_of_injective (0 : E →ₗ[𝕜] E)
    (fun v _ hv ↦ hi (hv.trans (map_zero D).symm))
  exact ⟨s, hs, fun _ hx _ hy he ↦ h' hx hy (Prod.ext rfl he)⟩

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A quadratic displacement bound forces zero velocity when the second derivative
of the bounding function vanishes. The scale may have either sign. -/
theorem HasDerivAt.eq_zero_of_norm_sq_le_of_hasDerivAt {u : ℝ → H} {v : H}
    (hu : HasDerivAt u v 0) {f g : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (hg : HasDerivAt g 0 0) {C : ℝ}
    (h : ∀ᶠ t in 𝓝 0, ‖u t - u 0‖ ^ 2 ≤ C * (f t - f 0)) : v = 0 := by
  have hm : IsLocalMin (fun t ↦ C * f t) 0 := by
    filter_upwards [h] with t ht
    exact sub_nonneg.mp (by rw [← mul_sub]; exact (sq_nonneg _).trans ht)
  have hg0 : C * g 0 = 0 := hm.hasDerivAt_eq_zero (hf.self_of_nhds.const_mul C)
  have hdiv : Tendsto (fun t ↦ C * g t / (2 * t)) (𝓝[≠] 0) (𝓝 0) := by
    have hh := (hg.const_mul C).tendsto_slope_zero.div_const (2 : ℝ)
    simpa [hg0, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hh
  have ht : Tendsto (fun t ↦ C * (f t - f 0) / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine HasDerivAt.lhopital_zero_nhdsNE ?_ ?_ ?_ ?_ ?_ hdiv
    · exact (hf.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ (ht.sub_const _).const_mul C
    · exact Eventually.of_forall fun t ↦ by simpa using! (hasDerivAt_id' t).pow 2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (by norm_num) ht
    · simpa using ((hf.self_of_nhds.continuousAt.tendsto.sub_const (f 0)).const_mul C).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℝ))
        (continuousAt_id.tendsto.pow 2) (s := ({0} : Set ℝ)ᶜ))
  have hv : ‖v‖ ^ 2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto (hu.tendsto_slope_zero.norm.pow 2) ht
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t hlt
    simp only [zero_add, norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hlt (sq_nonneg _)
  exact norm_le_zero_iff.mp (by nlinarith)

/-- The vertical derivative and `j - u` separate points on nearby fibres provided
the vertical Hessian and the differential of `j` have no common vertical kernel. -/
theorem ContDiffAt.exists_injOn_fderiv_of_quadratic_bound
    [FiniteDimensional ℝ F] {f : E × F → ℝ} {a : E × F}
    (hf : ContDiffAt ℝ 2 f a)
    {j u : E × F → H} (hj : HasStrictFDerivAt j (fderiv ℝ j a) a)
    (hi : ∀ w : F, fderiv ℝ (fun x ↦
        (fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ E F)) a (0, w) = 0 →
      fderiv ℝ j a (0, w) = 0 → w = 0)
    (hu : HasStrictFDerivAt u (fderiv ℝ u a) a) {C : ℝ}
    (hq : ∀ᶠ x in 𝓝 a, x.1 = a.1 → ‖u x - u a‖ ^ 2 ≤ C * (f x - f a)) :
    ∃ s ∈ 𝓝 a, Set.InjOn (fun x ↦ (x.1,
      (fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ E F), j x - u x)) s := by
  let D := fun x ↦ (fderiv ℝ f x).comp (ContinuousLinearMap.inr ℝ E F)
  have hD : ContDiffAt ℝ 1 D a :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const
  have hd := hD.hasStrictFDerivAt_fderiv one_ne_zero
  let P := ContinuousLinearMap.fst ℝ E F
  have : FiniteDimensional ℝ P.ker := by
    have hinj : Injective ((ContinuousLinearMap.snd ℝ E F).comp P.ker.subtypeL) := by
      intro x y he
      exact Subtype.ext (Prod.ext ((show x.val.1 = 0 from x.property).trans
        (show y.val.1 = 0 from y.property).symm) he)
    exact FiniteDimensional.of_injective
      ((ContinuousLinearMap.snd ℝ E F).comp P.ker.subtypeL).toLinearMap hinj
  refine (hd.prodMk (hj.sub hu)).exists_injOn_prodMk_of_injective P.toLinearMap ?_
  rintro ⟨v, w⟩ hv h
  change v = 0 at hv
  subst v
  change (fderiv ℝ D a (0, w), fderiv ℝ j a (0, w) - fderiv ℝ u a (0, w)) =
    (0, 0) at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  let γ := fun t : ℝ ↦ a + t • ((0, w) : E × F)
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ (t : ℝ) : HasDerivAt γ (0, w) t := by
    simpa [γ] using ((hasDerivAt_id' t).smul_const ((0, w) : E × F)).const_add a
  have ht : Tendsto γ (𝓝 0) (𝓝 a) := by simpa only [hγ0] using (hγ 0).continuousAt.tendsto
  have hvel := hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ 0) hγ0.symm
  have hh : HasDerivAt (fun t ↦ D (γ t) w) 0 0 := by
    have hg := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ 0) hγ0.symm
    simpa [h₁, Function.comp_def] using hg.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have hz : fderiv ℝ u a (0, w) = 0 := by
    apply hvel.eq_zero_of_norm_sq_le_of_hasDerivAt (f := f ∘ γ) (C := C) _ hh
    · filter_upwards [ht.eventually hq] with t ht'
      simpa only [Function.comp_apply, hγ0] using ht' (by simp [γ])
    · filter_upwards [ht.eventually (hf.eventually (by norm_num))] with t hft
      exact (hft.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  exact Prod.ext rfl (hi w h₁ ((sub_eq_zero.mp h₂).trans hz))

/-- The centred implicit function chart has a smooth inverse with injective derivative. -/
theorem ContDiffAt.exists_implicit_chart_of_surjective {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {f : X → Y} {a : X} {D : X →L[𝕜] Y} {r : WithTop ℕ∞}
    (h : ContDiffAt 𝕜 r f a) (hr : r ≠ 0) (hd : HasFDerivAt f D a) (hs : Surjective D)
    (hp : D.ker.ClosedComplemented) :
    ∃ e : OpenPartialHomeomorph X (Y × D.ker), a ∈ e.source ∧ (∀ x, (e x).1 = f x) ∧
      ContDiffAt 𝕜 r e.symm (e a) ∧ Injective (fderiv 𝕜 e.symm (e a)) := by
  have hd' := h.hasStrictFDerivAt hd hr
  let φ := hd'.implicitFunctionDataOfComplemented f D (LinearMap.range_eq_top.mpr hs) hp
  let e := hd'.implicitToOpenPartialHomeomorphOfComplemented f D (LinearMap.range_eq_top.mpr hs) hp
  have ha : a ∈ e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  refine ⟨e, ha, fun _ ↦ rfl, ?_, ?_⟩
  · have hs' : ContDiffAt 𝕜 r φ.rightFun φ.pt :=
      (Classical.choose hp).contDiff.contDiffAt.comp a (contDiffAt_id.sub contDiffAt_const)
    change ContDiffAt 𝕜 r φ.toOpenPartialHomeomorph.symm (φ.prodFun φ.pt)
    simpa only [ImplicitFunctionData.implicitFunction, Function.uncurry_curry] using
      (ImplicitFunctionData.contDiffAt_implicitFunction (φ := φ) h hs' hr)
  · have hg := φ.hasStrictFDerivAt.hasFDerivAt
    rw [← φ.toOpenPartialHomeomorph_coe] at hg
    have hg' := e.hasFDerivAt_symm (e.map_source ha) (by rw [e.left_inv ha]; exact hg :
      HasFDerivAt e
        ((φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
          φ.range_rightDeriv φ.isCompl_ker) : X →L[𝕜] Y × D.ker) (e.symm (e a)))
    rw [hg'.fderiv]
    exact (φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv
      φ.range_rightDeriv φ.isCompl_ker).symm.injective
