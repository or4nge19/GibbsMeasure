/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.Differential

/-!
# The differential of a covariant relative logarithm

A covariant unit-valued function of a field sends a gauge tangent to the corresponding
endpoint difference. The statement allows a continuous linear inclusion of the actual
Lie algebra, and differentiates the relative chart on its genuine differentiability domain.
-/

@[expose] public section

open NormedSpace Filter Topology

namespace LatticeGauge

variable {X ι A E B : Type*} [AddCommGroup X] [Finite X] [Finite ι] [CStarAlgebra A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Differentiating covariance in any linearly embedded Lie algebra chart. The ambient
regularity premise is the one needed to compare curves with the same tangent; covariance
is required only on the germ of the exponential gauge curve. -/
theorem fderiv_relativeLog_gaugeTransform (e : ι → X)
    (W : LatticeLink X ι → Aˣ) (F : (LatticeLink X ι → Aˣ) → Aˣ) (x y : X)
    (embed : E →L[ℂ] LatticeLink X ι → A) (read : A →L[ℂ] B) (lam : X → A) (Z : E)
    (hZ : ∀ b, embed Z b = lam b.site - (W b : A) * lam (b.target e) * (↑(W b)⁻¹ : A))
    (hf : DifferentiableAt ℂ (fun a : LatticeLink X ι → A ↦ (F (expField a * W) : A)) 0)
    (hF : ∀ᶠ t : ℂ in 𝓝 0,
      F (gaugeTransform LatticeLink.site (LatticeLink.target e)
          (fun z ↦ expUnit (t • (Complex.I • lam z))) W) =
        expUnit (t • (Complex.I • lam x)) * F W * (expUnit (t • (Complex.I • lam y)))⁻¹) :
    fderiv ℂ (fun a : E ↦ read ((-Complex.I) •
      seriesLog ℂ ((F (expField (embed a) * W) * (F W)⁻¹ : Aˣ) : A))) 0 Z =
        read (lam x - (F W : A) * lam y * (↑(F W)⁻¹ : A)) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite ι
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let V := fun t : ℂ ↦ gaugeTransform LatticeLink.site (LatticeLink.target e)
    (fun z ↦ expUnit (t • (Complex.I • lam z))) W
  let f := fun U : LatticeLink X ι → Aˣ ↦
    (-Complex.I) • seriesLog ℂ ((F U * (F W)⁻¹ : Aˣ) : A)
  let g := fun a : LatticeLink X ι → A ↦ f (expField a * W)
  have h0 : expField (0 : LatticeLink X ι → A) * W = W := by
    rw [expField_zero, one_mul]
  have hg : DifferentiableAt ℂ g 0 := by
    have hv : (F (expField 0 * W) : A) * (↑(F W)⁻¹ : A) = 1 := by
      rw [h0, Units.mul_inv]
    have hl := (seriesLog_spec (B := A)).2.2.1
    rw [← hv] at hl
    have hl := hl.comp (0 : LatticeLink X ι → A) (hf.hasFDerivAt.mul_const' (↑(F W)⁻¹ : A))
    exact (hl.fun_const_smul (-Complex.I)).differentiableAt
  have hscale := (hasFDerivAt_id (𝕜 := ℂ)
    (0 : LatticeLink X ι → A)).fun_const_smul (-Complex.I)
  have hraw : HasFDerivAt
      (fun a : LatticeLink X ι → A ↦ f (fun b ↦ (isUnit_exp (a b)).unit * W b))
      ((fderiv ℂ g 0).comp ((-Complex.I) • ContinuousLinearMap.id ℂ _)) 0 := by
    have h : HasFDerivAt g (fderiv ℂ g 0)
        ((-Complex.I) • (0 : LatticeLink X ι → A)) := by
      simpa only [smul_zero] using hg.hasFDerivAt
    have h := h.comp (0 : LatticeLink X ι → A) hscale
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ congrArg f ?_)
    funext b
    apply Units.ext
    simp only [Pi.mul_apply, Units.val_mul, IsUnit.unit_spec, coe_expField,
      Pi.smul_apply, smul_smul]
    simp
  have hV0 : V 0 = W := by
    funext b
    simp [V, expUnit_zero]
  have hV (b : LatticeLink X ι) : HasDerivAt (fun t : ℂ ↦ (V t b : A))
      ((Complex.I • embed Z b) * (W b : A)) 0 := by
    have hs := hasDerivAt_exp_smul_const (𝕂 := ℂ) (Complex.I • lam b.site) (0 : ℂ)
    have ht := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-(Complex.I • lam (b.target e))) (0 : ℂ)
    simp only [zero_smul, exp_zero, one_mul] at hs ht
    have h := (hs.mul_const (W b : A)).fun_mul ht
    simp only [zero_smul, exp_zero, mul_one] at h
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [V, gaugeTransform, Units.val_mul, coe_expUnit, coe_expUnit_inv,
        smul_neg]
    · rw [hZ b]
      simp only [smul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_neg, one_mul,
        mul_assoc, Units.inv_mul, mul_one]
      abel
  have hcurve := hraw.comp_hasDerivAt_units_exp_mul W hV0 hV
  have hcurve' : HasDerivAt (fun t : ℂ ↦ f (V t)) (fderiv ℂ g 0 (embed Z)) 0 := by
    change HasDerivAt _ ((fderiv ℂ g 0)
      ((-Complex.I) • (fun j ↦ Complex.I • embed Z j))) 0 at hcurve
    have heq : (-Complex.I) • (fun j ↦ Complex.I • embed Z j) = embed Z := by
      ext j
      simp [smul_smul]
    simpa only [heq] using hcurve
  have hs := hasDerivAt_exp_smul_const (𝕂 := ℂ) (Complex.I • lam x) (0 : ℂ)
  have ht := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-(Complex.I • lam y)) (0 : ℂ)
  simp only [zero_smul, exp_zero, one_mul] at hs ht
  have hprod := ((hs.mul_const (F W : A)).fun_mul ht).mul_const (↑(F W)⁻¹ : A)
  simp only [zero_smul, exp_zero, one_mul, mul_one] at hprod
  have hprod0 : exp ((0 : ℂ) • (Complex.I • lam x)) * (F W : A) *
      exp ((0 : ℂ) • (-(Complex.I • lam y))) * (↑(F W)⁻¹ : A) = 1 := by
    simp only [zero_smul, exp_zero, one_mul, mul_one, Units.mul_inv]
  have hlog := ((seriesLog_spec (B := A)).2.2.1.comp_hasDerivAt_of_eq 0
    hprod hprod0.symm).const_smul (-Complex.I)
  have hlog' : HasDerivAt (fun t : ℂ ↦ f (V t))
      (lam x - (F W : A) * lam y * (↑(F W)⁻¹ : A)) 0 := by
    refine (hlog.congr_of_eventuallyEq (hF.mono fun t ht ↦ ?_)).congr_deriv ?_
    · simp only [f, V, ht, Units.val_mul, coe_expUnit, coe_expUnit_inv,
        Function.comp_def, neg_smul, smul_neg, Pi.smul_apply]
    · simp only [ContinuousLinearMap.id_apply, add_mul, smul_add, smul_mul_assoc,
        mul_smul_comm, smul_neg, smul_smul, mul_neg, neg_mul, Complex.I_mul_I,
        neg_neg, one_smul, mul_assoc]
      simp only [mul_one, Units.mul_inv]
      abel
  have he := hcurve'.unique hlog'
  have hnative : HasFDerivAt (g ∘ embed) ((fderiv ℂ g 0).comp embed) 0 := by
    have hge : HasFDerivAt g (fderiv ℂ g 0) (embed 0) := by
      simpa only [map_zero] using hg.hasFDerivAt
    exact hge.comp 0 embed.hasFDerivAt
  have hread := read.hasFDerivAt.comp 0 hnative
  change fderiv ℂ (read ∘ (g ∘ embed)) 0 Z = _
  rw [hread.fderiv]
  exact congrArg read he

end LatticeGauge
