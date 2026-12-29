/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.IsometryEquivCongr
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.CompIsometry
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.CompMeasurableEquiv

/-!
# Antiunitary transport of Weyl operators

A real isometry of the potential space and an antiunitary of the fibre act on
the original vector-valued Lp space. Modulation gains the conjugation sign;
translations transform by the inverse real isometry.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace MeasureTheory.Lp

variable {V W F K : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Modulation under pullback of the real argument and antiunitary fibre transport. -/
theorem compLp_compMeasurePreserving_weyl (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K)
    (δ : W) (f : Lp F 2 (volume : Measure W)) :
    a.compLp 2 volume (compMeasurePreserving e e.measurePreserving (weyl F δ f)) =
      weyl K (-e.symm δ)
        (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)) := by
  apply Lp.ext
  filter_upwards [a.coeFn_compLp_compMeasurePreserving 2 volume e.measurePreserving
      (weyl F δ f),
    e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (coeFn_weyl δ f),
    coeFn_weyl (-e.symm δ)
      (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)),
    a.coeFn_compLp_compMeasurePreserving 2 volume e.measurePreserving f]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, h₄, map_smulₛₗ]
  congr 1
  have hi : ⟪δ, e x⟫ = ⟪e.symm δ, x⟫ := by
    simpa only [e.apply_symm_apply] using e.inner_map_map (e.symm δ) x
  change conj (cexp ((⟪δ, e x⟫ : ℂ) * I)) = cexp ((⟪-e.symm δ, x⟫ : ℂ) * I)
  rw [← exp_conj]
  simp only [map_mul, conj_ofReal, conj_I, inner_neg_left, ofReal_neg, hi]
  congr 1
  ring

/-- Translations under pullback of the real argument and antiunitary fibre transport. -/
theorem compLp_compMeasurePreserving_translate (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K)
    (v : W) (f : Lp F 2 (volume : Measure W)) :
    a.compLp 2 volume (compMeasurePreserving e e.measurePreserving (translate F v f)) =
      translate K (e.symm v)
        (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)) := by
  apply Lp.ext
  filter_upwards [a.coeFn_compLp_compMeasurePreserving 2 volume e.measurePreserving
      (translate F v f),
    e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (coeFn_translate v f),
    coeFn_translate (e.symm v)
      (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)),
    (measurePreserving_add_right (volume : Measure V) (-e.symm v)).quasiMeasurePreserving.ae_eq_comp
      (a.coeFn_compLp_compMeasurePreserving 2 volume e.measurePreserving f)]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃]
  simp only [Function.comp_apply, ← sub_eq_add_neg] at h₄
  rw [map_sub, e.apply_symm_apply] at h₄
  exact h₄.symm

section Fourier

open FourierTransform SchwartzMap

variable [CompleteSpace F] [CompleteSpace K]

/-- **Antiunitary fibre transport and the `L²` Fourier transform**: `𝓕 (a ∘ f) = a ∘ 𝓕⁻ f`.
The antiunitary conjugates the Fourier character; this is checked on Schwartz functions by
moving the semilinear map through the Fourier integral, and extended by density. -/
theorem fourier_compLp_conj (a : F ≃ₗᵢ⋆[ℂ] K) (f : Lp F 2 (volume : Measure V)) :
    𝓕 (a.compLp 2 volume f) = a.compLp 2 volume (𝓕⁻ f) := by
  let L : F →L⋆[ℂ] K := a.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (x : F) : L x = a x := rfl
  have hS (g : 𝓢(V, F)) :
      𝓕 (a.compLp 2 volume (g.toLp 2)) = a.compLp 2 volume (𝓕⁻ (g.toLp 2)) := by
    have hm : MemLp (fun x ↦ L (g x)) 2 (volume : Measure V) := L.comp_memLp' (g.memLp 2)
    have hi : Integrable (fun x ↦ L (g x)) (volume : Measure V) :=
      L.integrable_comp g.integrable
    have hcomp : a.compLp 2 volume (g.toLp 2) = hm.toLp _ := by
      apply Lp.ext
      filter_upwards [a.coeFn_compLp 2 volume (g.toLp 2), g.coeFn_toLp 2, hm.coeFn_toLp]
        with x hx hg hm'
      rw [hx, hg, hm']
      rfl
    rw [hcomp, SchwartzMap.toLp_fourierInv_eq]
    apply Lp.ext
    filter_upwards [hm.coeFn_fourier_toLp hi, a.coeFn_compLp 2 volume ((𝓕⁻ g).toLp 2),
      (𝓕⁻ g).coeFn_toLp 2] with ξ hξ₁ hξ₂ hξ₃
    have hint : Integrable (fun v : V ↦ 𝐞 ⟪v, ξ⟫ • g v) (volume : Measure V) := by
      simpa only [inner_neg_right, neg_neg] using
        (Real.fourierIntegral_convergent_iff (μ := (volume : Measure V)) (-ξ)).2 g.integrable
    rw [hξ₁, hξ₂, hξ₃, SchwartzMap.fourierInv_coe, Real.fourier_eq, Real.fourierInv_eq, ← hL,
      ← L.integral_comp_commSL RCLike.conj_smul hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Circle.smul_def, map_smulₛₗ]
    congr 1
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  refine DenseRange.induction_on (p := fun f : Lp F 2 (volume : Measure V) ↦
    𝓕 (a.compLp 2 volume f) = a.compLp 2 volume (𝓕⁻ f))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ fun g ↦ hS g
  exact isClosed_eq (continuous_fourier.comp (a.compLp 2 volume).continuous)
    ((a.compLp 2 volume).continuous.comp continuous_fourierInv)

/-- The `L²` Fourier transform intertwines the transport by `e` with the transport by `-e`:
`𝓕 (a ∘ f ∘ e) = a ∘ 𝓕 f ∘ (-e)`. -/
theorem fourier_compLp_compMeasurePreserving (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K)
    (f : Lp F 2 (volume : Measure W)) :
    𝓕 (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)) =
      a.compLp 2 volume (compMeasurePreserving ((LinearIsometryEquiv.neg ℝ).trans e)
        ((LinearIsometryEquiv.neg ℝ).trans e).measurePreserving (𝓕 f)) := by
  have hc : compMeasurePreserving (LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.neg ℝ).measurePreserving
        (compMeasurePreserving e e.measurePreserving f) =
      compMeasurePreserving ((LinearIsometryEquiv.neg ℝ).trans e)
        ((LinearIsometryEquiv.neg ℝ).trans e).measurePreserving f :=
    (compMeasurePreserving_comp_apply f e.measurePreserving
      (LinearIsometryEquiv.neg ℝ).measurePreserving).symm
  rw [fourier_compLp_conj, fourierInv_eq_fourier_compMeasurePreserving_neg, hc,
    fourier_compMeasurePreserving_linearIsometryEquiv]

omit [CompleteSpace F] [CompleteSpace K] in
/-- Multiplication operators under pullback of the real argument and antiunitary fibre
transport: the field is pulled back and conjugated, `x ↦ a ∘ T (e x) ∘ a⁻¹`. -/
theorem compLp_compMeasurePreserving_mulL (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K)
    (T : W →ᵇ (F →L[ℂ] F)) (f : Lp F 2 (volume : Measure W)) :
    a.compLp 2 volume (compMeasurePreserving e e.measurePreserving (mulL 2 volume T f)) =
      mulL 2 volume ((T.compContinuous ⟨e, e.continuous⟩).comp (a.arrowCongrSL a)
          (a.arrowCongrSL a).lipschitzWith)
        (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)) := by
  apply Lp.ext
  filter_upwards [a.coeFn_compLp_compMeasurePreserving 2 volume e.measurePreserving
      (mulL 2 volume T f),
    e.measurePreserving.quasiMeasurePreserving.ae_eq_comp (coeFn_mulL T f),
    coeFn_mulL ((T.compContinuous ⟨e, e.continuous⟩).comp (a.arrowCongrSL a)
        (a.arrowCongrSL a).lipschitzWith)
      (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)),
    a.coeFn_compLp_compMeasurePreserving 2 volume e.measurePreserving f]
    with x h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, h₄, BoundedContinuousFunction.comp_apply,
    BoundedContinuousFunction.compContinuous_apply,
    LinearIsometryEquiv.arrowCongrSL_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- **Fourier multipliers under pullback and antiunitary transport**: conjugating `g(E)` by
`f ↦ a ∘ f ∘ e` gives the multiplier of `ξ ↦ a ∘ g(-e ξ) ∘ a⁻¹`. -/
theorem compLp_compMeasurePreserving_fourierMultiplier (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K)
    (g : W →ᵇ (F →L[ℂ] F)) (f : Lp F 2 (volume : Measure W)) :
    a.compLp 2 volume
      (compMeasurePreserving e e.measurePreserving (fourierMultiplierStarAlgHom F g f)) =
      fourierMultiplierStarAlgHom K ((g.compContinuous ⟨(LinearIsometryEquiv.neg ℝ).trans e,
          ((LinearIsometryEquiv.neg ℝ).trans e).continuous⟩).comp (a.arrowCongrSL a)
          (a.arrowCongrSL a).lipschitzWith)
        (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)) := by
  have hinv (h : Lp F 2 (volume : Measure W)) :
      a.compLp 2 volume (compMeasurePreserving e e.measurePreserving (𝓕⁻ h)) =
        𝓕⁻ (a.compLp 2 volume (compMeasurePreserving ((LinearIsometryEquiv.neg ℝ).trans e)
          ((LinearIsometryEquiv.neg ℝ).trans e).measurePreserving h)) := by
    have key := fourier_compLp_compMeasurePreserving e a (𝓕⁻ h)
    rw [FourierTransform.fourier_fourierInv_eq] at key
    rw [← key, FourierTransform.fourierInv_fourier_eq]
  rw [fourierMultiplierStarAlgHom_apply, fourierMultiplierStarAlgHom_apply, hinv,
    compLp_compMeasurePreserving_mulL,
    fourier_compLp_compMeasurePreserving]

open scoped LineDeriv TemperedDistribution in
/-- **Tempered derivatives under pullback and antiunitary transport**: if the derivative of
`f ∈ L²` along `e m` is `g ∈ L²`, then the derivative of `a ∘ f ∘ e` along `m` is `a ∘ g ∘ e`.
With `E_m = -i ∂_m` this is `E_m (a ∘ f ∘ e) = -(a ∘ (E_{e m} f) ∘ e)`. -/
theorem lineDerivOp_compLp_compMeasurePreserving (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K)
    {f g : Lp F 2 (volume : Measure W)} (m : V)
    (h : ∂_{e m} (f : 𝓢'(W, F)) = (g : 𝓢'(W, F))) :
    ∂_{m} ((a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f) :
        Lp K 2 (volume : Measure V)) : 𝓢'(V, K)) =
      ((a.compLp 2 volume (compMeasurePreserving e e.measurePreserving g) :
        Lp K 2 (volume : Measure V)) : 𝓢'(V, K)) := by
  rw [lineDerivOp_toTemperedDistribution_eq_iff] at h ⊢
  rw [fourier_compLp_compMeasurePreserving, fourier_compLp_compMeasurePreserving]
  filter_upwards [a.coeFn_compLp_compMeasurePreserving 2 volume
      ((LinearIsometryEquiv.neg ℝ).trans e).measurePreserving (𝓕 g),
    a.coeFn_compLp_compMeasurePreserving 2 volume
      ((LinearIsometryEquiv.neg ℝ).trans e).measurePreserving (𝓕 f),
    ((LinearIsometryEquiv.neg ℝ).trans e).measurePreserving.quasiMeasurePreserving.ae_eq_comp h]
    with ξ h₁ h₂ h₃
  simp only [Function.comp_apply] at h₃
  rw [h₁, h₂, h₃, map_smulₛₗ]
  congr 1
  have hi : ⟪((LinearIsometryEquiv.neg ℝ).trans e) ξ, e m⟫ = -⟪ξ, m⟫ := by
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.coe_neg]
    exact inner_neg_left _ _
  rw [hi]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **Momentum symbols under pullback and antiunitary transport**: conjugating `g(E)` by
`f ↦ a ∘ f ∘ e` gives the momentum symbol `ξ ↦ a ∘ g(-e ξ) ∘ a⁻¹`. -/
theorem compLp_compMeasurePreserving_momentum (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K)
    (g : W →ᵇ (F →L[ℂ] F)) (f : Lp F 2 (volume : Measure W)) :
    a.compLp 2 volume (compMeasurePreserving e e.measurePreserving (momentum F g f)) =
      momentum K ((g.compContinuous ⟨(LinearIsometryEquiv.neg ℝ).trans e,
          ((LinearIsometryEquiv.neg ℝ).trans e).continuous⟩).comp (a.arrowCongrSL a)
          (a.arrowCongrSL a).lipschitzWith)
        (a.compLp 2 volume (compMeasurePreserving e e.measurePreserving f)) := by
  have hsym : ((g.compContinuous twoPiSMul).compContinuous
      ⟨(LinearIsometryEquiv.neg ℝ).trans e, ((LinearIsometryEquiv.neg ℝ).trans e).continuous⟩).comp
      (a.arrowCongrSL a) (a.arrowCongrSL a).lipschitzWith =
      ((g.compContinuous ⟨(LinearIsometryEquiv.neg ℝ).trans e,
        ((LinearIsometryEquiv.neg ℝ).trans e).continuous⟩).comp (a.arrowCongrSL a)
        (a.arrowCongrSL a).lipschitzWith).compContinuous twoPiSMul := by
    ext1 ξ
    simp only [BoundedContinuousFunction.comp_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    congr 2
    change (2 * Real.pi) • ((LinearIsometryEquiv.neg ℝ).trans e) ξ =
      ((LinearIsometryEquiv.neg ℝ).trans e) ((2 * Real.pi) • ξ)
    rw [LinearIsometryEquiv.map_smul]
  rw [momentum_apply, compLp_compMeasurePreserving_fourierMultiplier, momentum_apply, hsym]

/-- **Normal-form algebras under pullback and antiunitary transport**: if the antiunitary maps
grade `δ` of `C` into grade `-e⁻¹ δ` of `C'`, conjugation by `f ↦ a ∘ f ∘ e` maps the algebra of
`C` into the algebra of `C'`. The Weyl exponent changes to `-e⁻¹ δ`, the Gaussian symbol `g`
to `conj(g(-e ·))` and the Fock coefficient `Υ` to `a Υ a⁻¹`. -/
theorem arrowCongrSL_mem_subalgebra (e : V ≃ₗᵢ[ℝ] W) (a : F ≃ₗᵢ⋆[ℂ] K)
    {C : W → Submodule ℂ (F →L[ℂ] F)} [SetLike.GradedMonoid C]
    (hC : ∀ δ, ∀ Υ ∈ C δ, star Υ ∈ C (-δ))
    {C' : V → Submodule ℂ (K →L[ℂ] K)} [SetLike.GradedMonoid C']
    (hC' : ∀ δ, ∀ Υ ∈ C' δ, star Υ ∈ C' (-δ))
    (hCC : ∀ δ, ∀ Υ ∈ C δ, a.arrowCongrSL a Υ ∈ C' (-e.symm δ))
    {X : Lp F 2 (volume : Measure W) →L[ℂ] Lp F 2 (volume : Measure W)}
    (hX : X ∈ (weylPair W F).subalgebra C hC) :
    ((compMeasurableEquivₗᵢ ℂ e.toMeasurableEquiv e.measurePreserving).trans
        (a.compLp 2 volume)).arrowCongrSL
      ((compMeasurableEquivₗᵢ ℂ e.toMeasurableEquiv e.measurePreserving).trans
        (a.compLp 2 volume)) X ∈ (weylPair V K).subalgebra C' hC' := by
  set Φ := ((compMeasurableEquivₗᵢ ℂ e.toMeasurableEquiv e.measurePreserving).trans
    (a.compLp 2 volume)).arrowCongrSL
      ((compMeasurableEquivₗᵢ ℂ e.toMeasurableEquiv e.measurePreserving).trans
        (a.compLp 2 volume)) with hΦ
  have hW (δ : W) : Φ (weyl F δ) = weyl K (-e.symm δ) := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [hΦ, LinearIsometryEquiv.arrowCongrSL_apply]
    refine (compLp_compMeasurePreserving_weyl e a δ _).trans ?_
    exact congrArg (weyl K (-e.symm δ))
      (((compMeasurableEquivₗᵢ ℂ e.toMeasurableEquiv e.measurePreserving).trans
        (a.compLp 2 volume)).apply_symm_apply f)
  have hM (G : W →ᵇ (F →L[ℂ] F)) : Φ (momentum F G) =
      momentum K ((G.compContinuous ⟨(LinearIsometryEquiv.neg ℝ).trans e,
          ((LinearIsometryEquiv.neg ℝ).trans e).continuous⟩).comp (a.arrowCongrSL a)
          (a.arrowCongrSL a).lipschitzWith) := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [hΦ, LinearIsometryEquiv.arrowCongrSL_apply]
    refine (compLp_compMeasurePreserving_momentum e a G _).trans ?_
    exact congrArg _
      (((compMeasurableEquivₗᵢ ℂ e.toMeasurableEquiv e.measurePreserving).trans
        (a.compLp 2 volume)).apply_symm_apply f)
  refine (weylPair W F).subalgebra_induction
    (p := fun X ↦ Φ X ∈ (weylPair V K).subalgebra C' hC')
    (fun δ g Υ hg hΥ _ ↦ ?_) (fun x _ y _ hx hy ↦ ?_) (fun c x _ hx ↦ ?_) hX
  · have hsym : ((g • BoundedContinuousFunction.const W Υ).compContinuous
        ⟨(LinearIsometryEquiv.neg ℝ).trans e,
          ((LinearIsometryEquiv.neg ℝ).trans e).continuous⟩).comp
        (a.arrowCongrSL a) (a.arrowCongrSL a).lipschitzWith =
        star (g.compContinuous ⟨(LinearIsometryEquiv.neg ℝ).trans e,
          ((LinearIsometryEquiv.neg ℝ).trans e).continuous⟩) •
          BoundedContinuousFunction.const V (a.arrowCongrSL a Υ) := by
      ext1 ξ
      change a.arrowCongrSL a (g (((LinearIsometryEquiv.neg ℝ).trans e) ξ) • Υ) =
        star (g (((LinearIsometryEquiv.neg ℝ).trans e) ξ)) • a.arrowCongrSL a Υ
      rw [map_smulₛₗ]
      rfl
    change Φ (weyl F δ * momentum F (g • BoundedContinuousFunction.const W Υ)) ∈ _
    rw [LinearIsometryEquiv.arrowCongrSL_mul, hW, hM, hsym]
    exact WeylPair.W_mul_M_mem_subalgebra (weylPair V K) hC'
      ((hg.compContinuous_of_surjective
        (π := ((LinearIsometryEquiv.neg ℝ).trans e).toContinuousLinearEquiv.toContinuousLinearMap)
        ((LinearIsometryEquiv.neg ℝ).trans e).surjective).star) (hCC δ Υ hΥ)
  · rw [map_add]
    exact add_mem hx hy
  · rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hx

end Fourier

end MeasureTheory.Lp

section Grading

variable {V V' F K G G' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [AddCommGroup G] [AddCommGroup G']

/-- **Gauge gradings under antiunitary transport**: if the target gauge action is the transport
of the source action at pulled-back parameters, `u' b = a u(φ b) a⁻¹`, and
`⟪δ', d' b⟫ = -⟪δ, d (φ b)⟫`, then an operator of grade `δ` is transported to grade `δ'`.
The sign is the complex conjugation of the gauge phase. -/
theorem LinearIsometryEquiv.arrowCongrSL_mem_gaugeGrading (a : F ≃ₗᵢ⋆[ℂ] K)
    {u : G → F →L[ℂ] F} {u' : G' → K →L[ℂ] K} {d : G →+ V} {d' : G' →+ V'} {δ : V} {δ' : V'}
    (φ : G' → G) (hu : ∀ b, u' b = a.arrowCongrSL a (u (φ b)))
    (hd : ∀ b, ⟪δ', d' b⟫ = -⟪δ, d (φ b)⟫) {Υ : F →L[ℂ] F} (hΥ : Υ ∈ gaugeGrading u d δ) :
    a.arrowCongrSL a Υ ∈ gaugeGrading u' d' δ' := by
  intro b
  rw [hu, ← LinearIsometryEquiv.arrowCongrSL_mul, hΥ (φ b), map_smulₛₗ,
    LinearIsometryEquiv.arrowCongrSL_mul, hd, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

end Grading
