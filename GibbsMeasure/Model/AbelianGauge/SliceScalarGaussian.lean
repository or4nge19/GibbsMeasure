/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceScalarTransfer
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianHilbertSchmidt
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianRoot
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel.Symmetry

/-!
# Scalar Gaussian slab operators

A full-link Gaussian scalar insertion is the Gram operator of the normalized CFC
Gaussian root followed by the magnetic multiplier. Rectangular magnetic matrices,
arbitrary electric characters and every configuration sector are retained.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain
open scoped InnerProductSpace ENNReal

namespace AbelianGauge

variable {Y I J : Type*} [AddCommGroup Y] [Fintype Y]
  [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {n : ℕ} {e' : Fin n → Y} {r : ℝ}
  [DecidableEq (CubicalCell Y (Fin n) (0 + 1))]

/-- Scalar Gaussian slabs are the actual normalized projected heat between magnetic
multipliers. The character is written in Fourier convention; its parameter is arbitrary. -/
theorem transferOp_sliceInsIntegrand_gaussian (hr : 0 < r)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    {B : Matrix (CubicalCell Y (Fin n) (0 + 1)) (CubicalCell Y (Fin n) (0 + 1)) ℝ}
    (hB : B.PosDef) (ξ : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)))
    {N : Configuration e' r (0 + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    let h := fun E : CubicalCell Y (Fin n) (0 + 1) → ℝ ↦
      Matrix.gaussianKernel B 0 E *
        ((Real.fourierChar (inner ℝ (WithLp.toLp 2 (-E)) ξ) : Circle) : ℂ)
    let Ψ := fun (x : Configuration e' r (0 + 1)) a x' ↦ Matrix.of fun i i' ↦
      cfibreDensity e' r (0 + 1)
        (fun E ↦ h E * (Matrix.diagonal fun l ↦
          phaseCharacter r (ζ l) (fun v ↦ (a v : AddCircle r))) i i')
        (x' - x - realShift e' r (0 + 1) (coboundary e' 0 a))
    let L := (WithLp.linearEquiv 2 ℝ (CubicalCell Y (Fin n) (0 + 1) → ℝ)).toLinearMap
    let G := Lp.twistedOp volume (fun z : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)) ↦
      Matrix.gaussianKernel B 0 z.ofLp) (sliceElectric e' I hr L) ξ
    let P := sliceGaugeProjection e' r 0 I hr ζ
    transferOp (Z := Configuration e' r (0 + 1))
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume
      (sliceInsIntegrand e' r N b b' Ψ) =
        ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) •
          (sliceMagneticOpStar (k := 0) hr b' hN hNC ∘L (G ∘L P) ∘L
            sliceMagneticOp (k := 0) hr b hN hNC) := by
  classical
  intro h Ψ L G P
  have hh : Measurable h :=
    ((EuclideanSpace.continuous_gaussianKernel B 0).measurable.comp
      (MeasurableEquiv.toLp 2 (CubicalCell Y (Fin n) (0 + 1) → ℝ)).measurable).mul (by
        fun_prop)
  obtain ⟨D, hD⟩ := Matrix.norm_gaussianKernel_le hB
    (0 : CubicalCell Y (Fin n) (0 + 1) → ℂ)
  let ε : ℝ := 1 / (8 * (1 + ∑ i, ∑ j, |B i j|))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hdom (E) : ‖h E‖ ≤ D * Real.exp (-(ε * ∑ b, E b ^ 2)) := by
    simp only [h, norm_mul, Circle.norm_coe, mul_one]
    refine (hD E).trans_eq ?_
    congr 2
    simp only [dotProduct, ← sq]
    dsimp [ε]
    ring
  have base := transferOp_sliceInsIntegrand_scalar hr ζ hh hε hdom hN hNC b b'
  have heq : G = ContinuousLinearMap.weakIntegral volume (fun u ↦ h (-u) •
      (sliceTranslation I hr (realShift e' r (0 + 1) u)).val) := by
    have hWi := Lp.weakIntegrable_smul_twist
      (c := fun s : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)) ↦
        ((Real.fourierChar (inner ℝ s ξ) : Circle) : ℂ))
      (EuclideanSpace.integrable_gaussianKernel hB 0)
      (norm_sliceElectric_le (e := e') (I := I) (L := L) hr)
      (stronglyMeasurable_inner_sliceElectric (e := e') (I := I) (L := L) hr)
      (by fun_prop) (fun w ↦ Lp.norm_fourierChar_coe_le _)
    have hp := PiLp.volume_preserving_toLp (ι := CubicalCell Y (Fin n) (0 + 1))
    change ContinuousLinearMap.weakIntegral _ _ = _
    refine ((congrArg (fun μ ↦ ContinuousLinearMap.weakIntegral μ _) hp.map_eq.symm).trans
      (ContinuousLinearMap.weakIntegral_map
        (MeasurableEquiv.toLp 2 (CubicalCell Y (Fin n) (0 + 1) → ℝ)).measurable.aemeasurable
        (by simpa only [hp.map_eq] using hWi))).trans ?_
    congr 1
    funext u
    have heven : Matrix.gaussianKernel B 0 (-u) = Matrix.gaussianKernel B 0 u := by
      simpa only [neg_zero] using Matrix.gaussianKernel_neg_neg B
        (0 : CubicalCell Y (Fin n) (0 + 1) → ℂ) u
    have hhneg : h (-u) = Matrix.gaussianKernel B 0 u *
        ((Real.fourierChar (inner ℝ (WithLp.toLp 2 u) ξ) : Circle) : ℂ) := by
      simp only [h, neg_neg, heven]
    exact (congrArg (fun a : ℂ ↦ a •
      (sliceTranslation I hr (realShift e' r (0 + 1) u)).val) hhneg).symm
  exact base.trans (congrArg (fun A ↦
    ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) •
      (sliceMagneticOpStar (k := 0) hr b' hN hNC ∘L (A ∘L P) ∘L
        sliceMagneticOp (k := 0) hr b hN hNC)) heq.symm)

/-- The scalar Gaussian slab is the Gram operator of the actual normalized CFC
root followed by the magnetic matrix. Its two boundary mode spaces may differ. -/
theorem transferOp_sliceInsIntegrand_gaussian_eq_adjoint_mul (hr : 0 < r)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    {B : Matrix (CubicalCell Y (Fin n) (0 + 1)) (CubicalCell Y (Fin n) (0 + 1)) ℝ}
    (hB : B.PosDef) (ξ : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)))
    {N : Configuration e' r (0 + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b : CubicalCell Y (Fin n) 2 → ℝ) :
    let h := fun E : CubicalCell Y (Fin n) (0 + 1) → ℝ ↦
      Matrix.gaussianKernel B 0 E *
        ((Real.fourierChar (inner ℝ (WithLp.toLp 2 (-E)) ξ) : Circle) : ℂ)
    let Ψ := fun (x : Configuration e' r (0 + 1)) a x' ↦ Matrix.of fun i i' ↦
      cfibreDensity e' r (0 + 1)
        (fun E ↦ h E * (Matrix.diagonal fun l ↦
          phaseCharacter r (ζ l) (fun v ↦ (a v : AddCircle r))) i i')
        (x' - x - realShift e' r (0 + 1) (coboundary e' 0 a))
    let T := sliceGaussianRoot (e := e') (k := 0) hr B ξ ζ ∘L
      sliceMagneticOp (k := 0) hr b hN hNC
    transferOp (Z := Configuration e' r (0 + 1))
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume
      (sliceInsIntegrand e' r N b b Ψ) = ContinuousLinearMap.adjoint T ∘L T := by
  classical
  intro h Ψ T
  let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) I))
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  let L := (WithLp.linearEquiv 2 ℝ (CubicalCell Y (Fin n) (0 + 1) → ℝ)).toLinearMap
  let G := Lp.twistedOp volume (fun z : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)) ↦
    Matrix.gaussianKernel B 0 z.ofLp) (sliceElectric e' I hr L) ξ
  let P := sliceGaugeProjection e' r 0 I hr ζ
  let K : H →L[ℂ] H :=
    ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) • (G ∘L P)
  have hK : K.IsPositive :=
    (isPositive_twistedOp_sliceElectric_comp_sliceGaugeProjection hr L hB ξ ζ).smul_of_nonneg
      (by exact_mod_cast (pow_pos hr (Fintype.card (CubicalCell Y (Fin n) 0))).le)
  have hroot : ContinuousLinearMap.adjoint (CFC.sqrt K) = CFC.sqrt K :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg K)).star_eq
  have hsquare : CFC.sqrt K ∘L CFC.sqrt K = K :=
    CFC.sqrt_mul_sqrt_self K (ContinuousLinearMap.nonneg_iff_isPositive.mpr hK)
  have hM : ContinuousLinearMap.adjoint (sliceMagneticOp (k := 0) hr b hN hNC) =
      sliceMagneticOpStar (k := 0) hr b hN hNC := by
    have := sigmaFinite_volume_configuration (e := e') (k := 0 + 1) hr
    exact Lp.adjoint_fibreMatrixMul _ _
  let M := sliceMagneticOp (k := 0) hr b hN hNC
  let Mstar := sliceMagneticOpStar (k := 0) hr b hN hNC
  have hTadj : ContinuousLinearMap.adjoint T = Mstar ∘L CFC.sqrt K :=
    (ContinuousLinearMap.adjoint_comp _ _).trans
      (congrArg₂ (fun A B ↦ A ∘L B) hM hroot)
  have hGram : ContinuousLinearMap.adjoint T ∘L T = Mstar ∘L K ∘L M := by
    calc
      _ = (Mstar ∘L CFC.sqrt K) ∘L (CFC.sqrt K ∘L M) :=
        congrArg (fun A ↦ A ∘L T) hTadj
      _ = (Mstar ∘L (CFC.sqrt K ∘L CFC.sqrt K)) ∘L M := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = Mstar ∘L K ∘L M := congrArg (fun A ↦ Mstar ∘L A ∘L M) hsquare
  have base := transferOp_sliceInsIntegrand_gaussian
    (e' := e') (N := N) hr ζ hB ξ hN hNC b b
  have hscale :
      ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) •
        (Mstar ∘L (G ∘L P) ∘L M) = Mstar ∘L K ∘L M := by
    simp only [K, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  exact base.trans (hscale.trans hGram.symm)

end AbelianGauge
