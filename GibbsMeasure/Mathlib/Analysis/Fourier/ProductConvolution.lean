/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Convolution.Young
public import GibbsMeasure.Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.Inversion

/-!
# The Fourier transform of a product is a convolution

For a Schwartz operator field `a : V → (F →L[ℂ] F)` on a finite-dimensional real inner product
space and a Schwartz `u : V → F`,

  `𝓕 (a u) ξ = ∫ η, 𝓕 a (ξ - η) (𝓕 u η)`
  (`SchwartzMap.fourier_pairing_apply_eq_integral`):

expand `𝓕 a`, exchange the integrals (Fubini), and invert `𝓕 u`. On `L²(V; F)` this extends to
**multiplication by `a` is convolution by `𝓕 a` in frequency**: for every `f ∈ L²`,
`𝓕 (a f) = 𝓕 f ⋆ 𝓕 a` (`MeasureTheory.Lp.fourier_mulL_eq_convolutionL`), both sides being bounded
operators of `f` (the right by Young's inequality, `MeasureTheory.Lp.convolutionL`) which agree on
Schwartz functions (`MeasureTheory.Lp.ext_toLp`).

## Searches

Mathlib `d13f23b7` has the Fourier transform of a convolution of integrable functions
(`Real.fourier_bilin_convolution_eq`, `SchwartzMap.fourier_convolution`) but not the dual
statement (the Fourier transform of a product), and no convolution form of a multiplication
operator on `L²`. The carrier's `Lp.mulL`, `Lp.fourierTransformₗᵢ` uses and `Lp.ext_toLp`
(`Mathlib/Analysis/Fourier/LpSpace.lean`) are consumed.
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform BoundedContinuousFunction
open scoped RealInnerProductSpace Convolution

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **The Fourier transform of a product is the convolution of the Fourier transforms**: for
Schwartz `a : V → (F →L[ℂ] F)` and `u : V → F`, `𝓕 (a u) ξ = ∫ η, 𝓕 a (ξ - η) (𝓕 u η)`. -/
theorem SchwartzMap.fourier_pairing_apply_eq_integral (a : 𝓢(V, F →L[ℂ] F)) (u : 𝓢(V, F))
    (ξ : V) :
    𝓕 (fun x ↦ a x (u x)) ξ = ∫ η, 𝓕 (a : V → F →L[ℂ] F) (ξ - η) (𝓕 (u : V → F) η) := by
  set û : V → F := 𝓕 (u : V → F)
  set â : V → F →L[ℂ] F := 𝓕 (a : V → F →L[ℂ] F)
  have hûe : û = ((𝓕 u : 𝓢(V, F)) : V → F) := (SchwartzMap.fourier_coe u).symm
  have hâe : â = ((𝓕 a : 𝓢(V, F →L[ℂ] F)) : V → F →L[ℂ] F) := (SchwartzMap.fourier_coe a).symm
  have hû : Integrable û := by rw [hûe]; exact (𝓕 u).integrable
  have hûc : Continuous û := by rw [hûe]; exact (𝓕 u).continuous
  set Φ : V → V → F := fun η y ↦ 𝐞 (-⟪y, ξ - η⟫) • a y (û η)
  have hint : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine (hû.norm.mul_prod a.integrable.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have ha : Continuous a := a.continuous
      simp only [Φ, Function.uncurry_def]
      fun_prop
    · simp only [Function.uncurry_def, Φ, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
      rw [mul_comm]
      exact (a p.2).le_opNorm (û p.1)
  have h1 : ∀ η, â (ξ - η) (û η) = ∫ y, Φ η y := fun η ↦ by
    rw [show â (ξ - η) = ∫ v, 𝐞 (-⟪v, ξ - η⟫) • a v from Real.fourier_eq _ _,
      ContinuousLinearMap.integral_apply ((Real.fourierIntegral_convergent_iff (ξ - η)).2
        a.integrable)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Φ, Circle.smul_def, FunLike.coe_smul, Pi.smul_apply]
  simp_rw [h1]
  rw [integral_integral_swap hint, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hinv : ∫ η, 𝐞 ⟪η, y⟫ • û η = u y := by
    have h0 : (𝓕⁻ (𝓕 u : 𝓢(V, F)) : 𝓢(V, F)) = u := fourierInv_fourier_eq u
    have h : (𝓕⁻ (𝓕 u : 𝓢(V, F)) : 𝓢(V, F)) y = u y := by rw [h0]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h
    rw [← h, hûe]
  have hsplit : ∀ η, Φ η y = ((𝐞 (-⟪y, ξ⟫) : Circle) : ℂ) • a y (𝐞 ⟪η, y⟫ • û η) := fun η ↦ by
    simp only [Φ, map_smul, smul_smul, Circle.smul_def, inner_sub_right, real_inner_comm y η]
    congr 1
    rw [sub_eq_add_neg, neg_add, neg_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
  simp_rw [hsplit]
  have hint2 : Integrable (fun η ↦ 𝐞 ⟪η, y⟫ • û η) :=
    hû.norm.mono' (by fun_prop) (ae_of_all _ fun η ↦ by
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
  rw [integral_smul, ContinuousLinearMap.integral_comp_comm _ hint2, hinv, Circle.smul_def]

namespace MeasureTheory.Lp

/-- The Fourier transform of a Schwartz operator field is integrable. -/
theorem integrable_fourier_schwartz (a : 𝓢(V, F →L[ℂ] F)) :
    Integrable (𝓕 (a : V → F →L[ℂ] F)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 a).integrable

/-- **Multiplication becomes convolution under the Fourier transform**: for a Schwartz operator
field `a` and `f ∈ L²(V; F)`, `𝓕 (a f) = 𝓕 f ⋆ 𝓕 a`, i.e.
`𝓕 (a f) ξ = ∫ η, 𝓕 a (ξ - η) (𝓕 f η)`. -/
theorem fourier_mulL_eq_convolutionL (a : 𝓢(V, F →L[ℂ] F)) (f : Lp (α := V) F 2) :
    𝓕 (mulL 2 volume a.toBoundedContinuousFunction f) =
      convolutionL (ContinuousLinearMap.apply ℂ F) (𝓕 (a : V → F →L[ℂ] F))
        (integrable_fourier_schwartz a) (𝓕 f) := by
  set Φ := (fourierTransformₗᵢ V F).toContinuousLinearEquiv.toContinuousLinearMap
  have h := ext_toLp (A := Φ ∘L mulL 2 volume a.toBoundedContinuousFunction)
    (B := convolutionL (ContinuousLinearMap.apply ℂ F) (𝓕 (a : V → F →L[ℂ] F))
      (integrable_fourier_schwartz a) ∘L Φ) fun ψ ↦ by
    set w : 𝓢(V, F) := SchwartzMap.pairing (ContinuousLinearMap.id ℂ (F →L[ℂ] F)) a ψ
    have hw : mulL 2 volume a.toBoundedContinuousFunction (ψ.toLp 2) = w.toLp 2 :=
      Lp.ext <| by
        filter_upwards [coeFn_mulL a.toBoundedContinuousFunction (ψ.toLp 2), ψ.coeFn_toLp 2,
          w.coeFn_toLp 2] with x h₁ h₂ h₃
        rw [h₁, h₃, h₂]
        simp [w]
    change 𝓕 (mulL 2 volume a.toBoundedContinuousFunction (ψ.toLp 2)) =
      convolutionL (ContinuousLinearMap.apply ℂ F) (𝓕 (a : V → F →L[ℂ] F))
        (integrable_fourier_schwartz a) (𝓕 (ψ.toLp 2))
    rw [hw, toLp_fourier_eq, toLp_fourier_eq]
    refine Lp.ext ?_
    have hc := convolution_congr (ContinuousLinearMap.apply ℂ F) ((𝓕 ψ).coeFn_toLp 2)
      (ae_eq_refl (𝓕 (a : V → F →L[ℂ] F))) (μ := volume)
    filter_upwards [(𝓕 w).coeFn_toLp 2, coeFn_convolutionL (ContinuousLinearMap.apply ℂ F)
      (𝓕 (a : V → F →L[ℂ] F)) (integrable_fourier_schwartz a) ((𝓕 ψ).toLp 2)] with ξ h₁ h₂
    rw [h₁, h₂, hc, convolution_def, SchwartzMap.fourier_coe]
    simp only [w, SchwartzMap.pairing_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.apply_apply]
    rw [SchwartzMap.fourier_pairing_apply_eq_integral, SchwartzMap.fourier_coe]
  exact congrArg (· f) h

end MeasureTheory.Lp
