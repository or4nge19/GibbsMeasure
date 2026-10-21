/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.MultiplicationOperator
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier multipliers and translations on `L²`

Let `V` be a finite-dimensional real inner product space and `F` a complex Hilbert space. On
`L²(V; F)` this file adds to the Fourier transform `Lp.fourierTransformₗᵢ` of Mathlib:

* `MeasureTheory.Lp.translate v`: the translation `f ↦ f (· - v)`;
* `MeasureTheory.Lp.charField v`: the bounded continuous field `x ↦ 𝐞 ⟪v, x⟫ • 1`, whose
  multiplication operator is the modulation by the character `𝐞 ⟪v, ·⟫`;
* `MeasureTheory.Lp.fourierMultiplier g = 𝓕⁻ ∘ M_g ∘ 𝓕` for a bounded continuous operator
  field `g : V →ᵇ (F →L[ℂ] F)`, as a star-algebra homomorphism into the bounded operators.

## Main results

* `fourierInv_translate`: `𝓕⁻ (τ_v f) = 𝐞 ⟪v, ·⟫ • 𝓕⁻ f`, checked on Schwartz functions and
  extended by density (`ext_toLp`).
* `mulL_charField_eq`: the modulation is `𝓕⁻ ∘ τ_v ∘ 𝓕`.
* `fourierMultiplier_mul_mulL_charField`, **the Weyl rule**:
  `g(ξ)` multiplied in frequency, followed by modulation, satisfies
  `fourierMultiplier g * M_{𝐞 ⟪v, ·⟫} = M_{𝐞 ⟪v, ·⟫} * fourierMultiplier (g (· + v))`.
-/

@[expose] public section

open MeasureTheory BoundedContinuousFunction FourierTransform SchwartzMap Filter
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory.Lp

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- Two bounded operators on `L²(V; F)` agreeing on Schwartz functions are equal. -/
theorem ext_toLp {A B : Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2}
    (h : ∀ f : 𝓢(V, F), A (f.toLp 2) = B (f.toLp 2)) : A = B := by
  ext1 g
  exact congrFun ((SchwartzMap.denseRange_toLpCLM (E := V) (F := F) (p := 2)
    ENNReal.ofNat_ne_top).equalizer A.continuous B.continuous (funext h)) g

variable (F) in
/-- Translation `f ↦ f (· - v)` on `L²(V; F)`. -/
def translate (v : V) : Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2 :=
  (compMeasurePreservingₗᵢ ℂ (ContinuousMap.addRight (-v))
    (measurePreserving_add_right volume (-v))).toContinuousLinearMap

omit [CompleteSpace F] in
theorem coeFn_translate (v : V) (f : Lp (α := V) F 2) :
    translate F v f =ᵐ[volume] fun x ↦ f (x - v) := by
  filter_upwards [coeFn_compMeasurePreserving f (measurePreserving_add_right volume (-v))]
    with x hx
  refine hx.trans ?_
  simp [sub_eq_add_neg]

omit [CompleteSpace F] in
theorem translate_toLp (v : V) (f : 𝓢(V, F)) :
    translate F v (f.toLp 2) = (compSubConstCLM ℂ v f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translate v (f.toLp 2), (compSubConstCLM ℂ v f).coeFn_toLp 2,
    (measurePreserving_sub_right volume v).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp 2)] with x h₁ h₂ h₃
  rw [h₁, h₂, compSubConstCLM_apply]
  exact h₃

variable (F) in
/-- The character field `x ↦ 𝐞 ⟪v, x⟫ • 1`. -/
def charField (v : V) : V →ᵇ (F →L[ℂ] F) :=
  ofNormedAddCommGroup (fun x ↦ ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) • (1 : F →L[ℂ] F))
    (by fun_prop) ‖(1 : F →L[ℂ] F)‖ fun x ↦ by
      rw [norm_smul, Circle.norm_coe, one_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace F] in
@[simp]
theorem charField_apply (v x : V) :
    charField F v x = ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) • (1 : F →L[ℂ] F) := rfl

omit [CompleteSpace F] in
/-- The inverse Fourier transform of a translate of a Schwartz function. -/
theorem fourierInv_compSubConstCLM (v : V) (f : 𝓢(V, F)) (x : V) :
    𝓕⁻ (compSubConstCLM ℂ v f) x = ((Real.fourierChar ⟪v, x⟫ : Circle) : ℂ) • 𝓕⁻ f x := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    Real.fourierInv_eq]
  simp_rw [Circle.smul_def, compSubConstCLM_apply]
  rw [← integral_smul]
  have h := integral_sub_right_eq_self (μ := volume)
    (fun u ↦ ((Real.fourierChar ⟪u + v, x⟫ : Circle) : ℂ) • f u) v
  simp only [sub_add_cancel] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul, smul_smul, mul_comm]

/-- **Translation and modulation**: `𝓕⁻ (τ_v f) = 𝐞 ⟪v, ·⟫ • 𝓕⁻ f` on `L²(V; F)`. -/
theorem fourierInv_translate (v : V) (f : Lp (α := V) F 2) :
    𝓕⁻ (translate F v f) = mulL 2 volume (charField F v) (𝓕⁻ f) := by
  set Φ := (fourierTransformₗᵢ V F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := ext_toLp (A := Φ ∘L translate F v) (B := mulL 2 volume (charField F v) ∘L Φ)
    fun f ↦ by
    change 𝓕⁻ (translate F v (f.toLp 2)) = mulL 2 volume (charField F v) (𝓕⁻ (f.toLp 2))
    rw [translate_toLp, toLp_fourierInv_eq, toLp_fourierInv_eq]
    refine (Lp.ext ?_).symm
    filter_upwards [coeFn_mulL (charField F v) ((𝓕⁻ f).toLp 2), (𝓕⁻ f).coeFn_toLp 2,
      (𝓕⁻ (compSubConstCLM ℂ v f)).coeFn_toLp 2] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, fourierInv_compSubConstCLM, charField_apply,
      _root_.smul_apply, one_apply_eq_self]
  exact congrArg (· f) h

omit [CompleteSpace F] in
/-- The Fourier transform of a translate of a Schwartz function. -/
theorem fourier_compSubConstCLM (v : V) (f : 𝓢(V, F)) (x : V) :
    𝓕 (compSubConstCLM ℂ v f) x = ((Real.fourierChar ⟪-v, x⟫ : Circle) : ℂ) • 𝓕 f x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  simp_rw [Circle.smul_def, compSubConstCLM_apply]
  rw [← integral_smul]
  have h := integral_sub_right_eq_self (μ := volume)
    (fun u ↦ ((Real.fourierChar (-⟪u + v, x⟫) : Circle) : ℂ) • f u) v
  simp only [sub_add_cancel] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [inner_add_left, inner_neg_left, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul,
    smul_smul, mul_comm]

/-- **Translation and modulation**: `𝓕 (τ_v f) = 𝐞 ⟪-v, ·⟫ • 𝓕 f` on `L²(V; F)`. -/
theorem fourier_translate (v : V) (f : Lp (α := V) F 2) :
    𝓕 (translate F v f) = mulL 2 volume (charField F (-v)) (𝓕 f) := by
  set Φ := (fourierTransformₗᵢ V F).toContinuousLinearEquiv.toContinuousLinearMap
  have h := ext_toLp (A := Φ ∘L translate F v) (B := mulL 2 volume (charField F (-v)) ∘L Φ)
    fun f ↦ by
    change 𝓕 (translate F v (f.toLp 2)) = mulL 2 volume (charField F (-v)) (𝓕 (f.toLp 2))
    rw [translate_toLp, toLp_fourier_eq, toLp_fourier_eq]
    refine (Lp.ext ?_).symm
    filter_upwards [coeFn_mulL (charField F (-v)) ((𝓕 f).toLp 2), (𝓕 f).coeFn_toLp 2,
      (𝓕 (compSubConstCLM ℂ v f)).coeFn_toLp 2] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, fourier_compSubConstCLM, charField_apply, _root_.smul_apply,
      one_apply_eq_self]
  exact congrArg (· f) h

/-- The modulation by `𝐞 ⟪v, ·⟫` is `𝓕⁻ ∘ τ_v ∘ 𝓕`. -/
theorem mulL_charField_eq (v : V) (f : Lp (α := V) F 2) :
    mulL 2 volume (charField F v) f = 𝓕⁻ (translate F v (𝓕 f)) := by
  rw [fourierInv_translate, fourierInv_fourier_eq]

omit [CompleteSpace F] in
/-- **Translation of a multiplication operator**: `M_g ∘ τ_v = τ_v ∘ M_{g (· + v)}`. -/
theorem mulL_translate (g : V →ᵇ (F →L[ℂ] F)) (v : V) (f : Lp (α := V) F 2) :
    mulL 2 volume g (translate F v f) =
      translate F v (mulL 2 volume (g.compContinuous (ContinuousMap.addRight v)) f) := by
  have h := mulL_comp_compMeasurePreserving (p := 2) (φ := ContinuousMap.addRight (-v))
    (g.compContinuous (ContinuousMap.addRight v)) (measurePreserving_add_right volume (-v)) f
  have hg : (g.compContinuous (ContinuousMap.addRight v)).compContinuous
      (ContinuousMap.addRight (-v)) = g := by
    ext x
    simp
  rw [hg] at h
  exact h

variable (F) in
/-- The **Fourier multiplier** `𝓕⁻ ∘ M_g ∘ 𝓕` of a bounded continuous operator field `g`, as a
star-algebra homomorphism. -/
def fourierMultiplier :
    (V →ᵇ (F →L[ℂ] F)) →⋆ₐ[ℂ] (Lp (α := V) F 2 →L[ℂ] Lp (α := V) F 2) :=
  (fourierTransformₗᵢ V F).symm.conjStarAlgEquiv.toStarAlgHom.comp (mulStarAlgHom volume)

theorem fourierMultiplier_apply (g : V →ᵇ (F →L[ℂ] F)) (f : Lp (α := V) F 2) :
    fourierMultiplier F g f = 𝓕⁻ (mulL 2 volume g (𝓕 f)) := rfl

theorem norm_fourierMultiplier_le (g : V →ᵇ (F →L[ℂ] F)) : ‖fourierMultiplier F g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun f ↦ ?_
  rw [fourierMultiplier_apply]
  change ‖(fourierTransformₗᵢ V F).symm _‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine (norm_mulL_apply_le g _).trans ?_
  change _ * ‖fourierTransformₗᵢ V F f‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]

/-- The Fourier transform of a Schwartz function commutes with a bounded operator on the
values. -/
theorem fourier_postcompCLM (Υ : F →L[ℂ] F) (f : 𝓢(V, F)) (w : V) :
    𝓕 (f.postcompCLM Υ) w = Υ (𝓕 f w) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← ContinuousLinearMap.integral_comp_comm Υ
      ((Real.fourierIntegral_convergent_iff w).2 f.integrable)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [postcompCLM_apply, Circle.smul_def, map_smul]

/-- The Fourier transform on `L²` commutes with a constant operator field. -/
theorem fourier_mulL_const (Υ : F →L[ℂ] F) (f : Lp (α := V) F 2) :
    𝓕 (mulL 2 volume (const V Υ) f) = mulL 2 volume (const V Υ) (𝓕 f) := by
  set Φ := (fourierTransformₗᵢ V F).toContinuousLinearEquiv.toContinuousLinearMap
  have hc : ∀ g : 𝓢(V, F), mulL 2 volume (const V Υ) (g.toLp 2) = (g.postcompCLM Υ).toLp 2 :=
    fun g ↦ Lp.ext <| by
      filter_upwards [coeFn_mulL (const V Υ) (g.toLp 2), g.coeFn_toLp 2,
        (g.postcompCLM Υ).coeFn_toLp 2] with x h₁ h₂ h₃
      rw [h₁, h₃, h₂, const_apply, postcompCLM_apply]
  have h := ext_toLp (A := Φ ∘L mulL 2 volume (const V Υ)) (B := mulL 2 volume (const V Υ) ∘L Φ)
    fun g ↦ by
    change 𝓕 (mulL 2 volume (const V Υ) (g.toLp 2)) = mulL 2 volume (const V Υ) (𝓕 (g.toLp 2))
    rw [hc, toLp_fourier_eq, toLp_fourier_eq, hc]
    congr 1
    ext w
    exact fourier_postcompCLM Υ g w
  exact congrArg (· f) h

/-- A constant operator field is its own Fourier multiplier. -/
theorem fourierMultiplier_const (Υ : F →L[ℂ] F) :
    fourierMultiplier F (const V Υ) = mulL 2 volume (const V Υ) := by
  ext1 f
  rw [fourierMultiplier_apply, ← fourier_mulL_const, fourierInv_fourier_eq]

/-- **Translations are Fourier multipliers**: `τ_v = 𝓕⁻ ∘ M_{𝐞 ⟪-v, ·⟫} ∘ 𝓕`. -/
theorem translate_eq_fourierMultiplier (v : V) :
    translate F v = fourierMultiplier F (charField F (-v)) := by
  ext1 f
  rw [fourierMultiplier_apply, ← fourier_translate, fourierInv_fourier_eq]

/-- **The Weyl rule**: a Fourier multiplier followed by the modulation `𝐞 ⟪v, ·⟫` equals the
modulation followed by the translated multiplier. -/
theorem fourierMultiplier_mul_mulL_charField (g : V →ᵇ (F →L[ℂ] F)) (v : V) :
    fourierMultiplier F g * mulL 2 volume (charField F v) =
      mulL 2 volume (charField F v) *
        fourierMultiplier F (g.compContinuous (ContinuousMap.addRight v)) := by
  ext1 f
  simp only [mul_apply_eq_comp, fourierMultiplier_apply, mulL_charField_eq,
    fourier_fourierInv_eq, mulL_translate]

end MeasureTheory.Lp
