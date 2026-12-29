/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceProjectedHeat
public import GibbsMeasure.Model.AbelianGauge.SliceMagneticBasis

/-!
# Hilbert–Schmidt projected Gaussian transfers

Strictly positive electric covariance and the magnetic Gaussian make the actual
projected transfer Hilbert–Schmidt on all configuration sectors. The native CFC root
retains the gauge-volume square root. This supplies the analytic input to the mixed
trace; its functional identification remains the C10-MT obligation.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

variable {X ι I J : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
  {e : ι → X} {r : ℝ} {k : ℕ}

/-- Projecting an integrable translation density with bounded fibre sums and then
applying the magnetic multiplier gives a Hilbert–Schmidt map on all flux sectors. -/
theorem tsum_enorm_weakIntegral_sliceMagneticOp_sq_ne_top (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ)
    {h : (CubicalCell X ι (k + 1) → ℝ) → ℂ} (hh : Measurable h)
    (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfd : ∀ c, fibreDensity e r (k + 1) (fun x ↦ ‖h x‖ₑ) c ≤ M)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) {κ : Type*}
    (v : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J))) :
    let T := ContinuousLinearMap.weakIntegral volume (fun u ↦ h u •
      (sliceTranslation I hr (realShift e r (k + 1) u)).val) ∘L
        sliceGaugeProjection e r k I hr ζ ∘L sliceMagneticOp hr b hN hNC
    ∑' j, ‖T (v j)‖ₑ ^ 2 ≠ ∞ := by
  intro T
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  have := measurableNeg_configuration (e := e) (k := k + 1) hr
  have := isNegInvariant_volume (e := e) (k := k + 1) hr
  let f := fun x ↦ cfibreDensity e r (k + 1) h (-x)
  let K := fun i ↦ gaugeAverage e r k (ζ i) f
  have hfin (c) := ne_top_of_le_ne_top hM (hfd c)
  have hf : Measurable f := (measurable_cfibreDensity hr.ne' hh hfin).comp measurable_neg
  have hK (i) : Measurable (K i) := measurable_gaugeAverage hr (ζ i) hf
  have hKb (i c) : ‖K i c‖ₑ ≤ M := enorm_gaugeAverage_le hr (ζ i)
    (fun x ↦ (enorm_cfibreDensity_le hr.ne' h (-x)).trans (hfd (-x))) c
  have hKi (i) : ∫⁻ c, ‖K i c‖ₑ ≤ ∫⁻ x, ‖h x‖ₑ := by
    refine (lintegral_enorm_gaugeAverage_le hr (ζ i) hf).trans ?_
    rw [lintegral_neg_eq_self (fun x ↦ ‖cfibreDensity e r (k + 1) h x‖ₑ)]
    exact (lintegral_mono fun c ↦ enorm_cfibreDensity_le hr.ne' h c).trans_eq
      (lintegral_fibreDensity hr hh.enorm)
  have hK2 (i) : MemLp (K i) 2 := memLp_gaugeAverage_cfibreDensity hr (ζ i) hh hint hM hfd
  have hrow (p : Configuration e r (k + 1) × I) :=
    memLp_sliceConvolutionKernel_row hr hK2 p
  have hkernel := (hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection
    hr ζ hh hint hM hfd).comp_fibreMatrixMul (ae_of_all _ hrow)
      (fun c ↦ Matrix.of (magneticWeight e r k b N c)) (memLp_top_magneticWeight b hN hNC)
  have hkernel' : HasL2Kernel T (fun p ↦ K p.1.2 (p.1.1 - p.2.1) *
      magneticWeight e r k b N p.2.1 p.1.2 p.2.2) := by
    refine HasL2Kernel.congr_kernel (funext fun p ↦ ?_) hkernel
    rw [Finset.sum_eq_single p.1.2 (fun l _ hl ↦ by
      rw [ite_eq_right (Ne.symm hl), zero_mul]) (by simp), ite_eq_left rfl]
    rfl
  have hL2 := memLp_translationKernel_mul_magnetic hr hK (ENNReal.mul_ne_top hM hint)
    hKb hKi b hN ENNReal.ofReal_ne_top (fun c i j ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hNC c i j))
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel hkernel' hL2 v

open scoped Classical in
/-- Every strictly positive full-link covariance gives a Hilbert–Schmidt electric
Gaussian followed by the magnetic multiplier, including all magnetic flux sectors. -/
theorem tsum_enorm_twistedOp_sliceMagneticOp_sq_ne_top (hr : 0 < r)
    [DecidableEq (CubicalCell X ι (k + 1))]
    {B : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ}
    (hB : B.PosDef) (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) {κ : Type*}
    (v : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J))) :
    let L := (WithLp.linearEquiv 2 ℝ (CubicalCell X ι (k + 1) → ℝ)).toLinearMap
    let T := Lp.twistedOp volume (fun w : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
      Matrix.gaussianKernel B 0 w.ofLp) (sliceElectric e I hr L) ξ ∘L
        sliceGaugeProjection e r k I hr ζ ∘L sliceMagneticOp hr b hN hNC
    ∑' j, ‖T (v j)‖ₑ ^ 2 ≠ ∞ := by
  classical
  intro L T
  let H := fun A : CubicalCell X ι (k + 1) → ℝ ↦ Matrix.gaussianKernel B 0 A *
    ((Real.fourierChar (inner ℝ (WithLp.toLp 2 A) ξ) : Circle) : ℂ)
  have hH : Measurable H :=
    ((EuclideanSpace.continuous_gaussianKernel B 0).measurable.comp
      (MeasurableEquiv.toLp 2 (CubicalCell X ι (k + 1) → ℝ)).measurable).mul (by fun_prop)
  obtain ⟨D, hD⟩ := Matrix.norm_gaussianKernel_le hB (0 : CubicalCell X ι (k + 1) → ℂ)
  let ε : ℝ := 1 / (8 * (1 + ∑ i, ∑ j, |B i j|))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hbound (A : CubicalCell X ι (k + 1) → ℝ) :
      ‖H A‖ ≤ D * Real.exp (-(ε * ∑ c, A c ^ 2)) := by
    simp only [H, norm_mul, Circle.norm_coe, mul_one]
    refine (hD A).trans_eq ?_
    congr 2
    simp only [dotProduct, ← sq]
    dsimp [ε]
    ring
  obtain ⟨M, hM, hfd, hint⟩ := exists_fibreDensity_ofReal_mul_exp_neg_mul_le (e := e) hr D hε
  have hle (c) := fibreDensity_mono (e := e) hr.ne'
    (fun A ↦ ENNReal.ofReal_le_ofReal (hbound A)) c
  simp only [ofReal_norm] at hle
  have hHi : ∫⁻ A, ‖H A‖ₑ ≠ ∞ := by
    rw [← lintegral_fibreDensity hr hH.enorm]
    exact ne_top_of_le_ne_top hint (lintegral_mono hle)
  have hHS := tsum_enorm_weakIntegral_sliceMagneticOp_sq_ne_top hr ζ hH hHi hM
    (fun c ↦ (hle c).trans (hfd c)) b hN hNC v
  have heq : Lp.twistedOp volume (fun w : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
      Matrix.gaussianKernel B 0 w.ofLp) (sliceElectric e I hr L) ξ =
      ContinuousLinearMap.weakIntegral volume (fun A ↦ H A •
        (sliceTranslation I hr (realShift e r (k + 1) A)).val) := by
    have hWi := Lp.weakIntegrable_smul_twist
      (c := fun s : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
        ((Real.fourierChar (inner ℝ s ξ) : Circle) : ℂ))
      (EuclideanSpace.integrable_gaussianKernel hB 0)
      (norm_sliceElectric_le (e := e) (I := I) (L := L) hr)
      (stronglyMeasurable_inner_sliceElectric (e := e) (I := I) (L := L) hr)
      (by fun_prop) (fun w ↦ Lp.norm_fourierChar_coe_le _)
    have hp := PiLp.volume_preserving_toLp (ι := CubicalCell X ι (k + 1))
    change ContinuousLinearMap.weakIntegral _ _ = _
    exact (congrArg (fun μ ↦ ContinuousLinearMap.weakIntegral μ _) hp.map_eq.symm).trans
      (ContinuousLinearMap.weakIntegral_map
        (MeasurableEquiv.toLp 2 (CubicalCell X ι (k + 1) → ℝ)).measurable.aemeasurable
        (by simpa only [hp.map_eq] using hWi))
  exact (congrArg (fun A ↦ ∑' j, ‖(A ∘L sliceGaugeProjection e r k I hr ζ ∘L
    sliceMagneticOp hr b hN hNC) (v j)‖ₑ ^ 2) heq).trans_ne hHS

open scoped Classical in
/-- The constructed normalized CFC Gaussian root followed by the magnetic multiplier
is Hilbert–Schmidt. The root is the genuine operator square root, with r^(v/2). -/
theorem tsum_enorm_sqrt_gaussian_sliceMagneticOp_sq_ne_top (hr : 0 < r)
    [DecidableEq (CubicalCell X ι (k + 1))]
    {B : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ}
    (hB : B.PosDef) (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) {κ : Type*}
    (v : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J))) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let L := (WithLp.linearEquiv 2 ℝ (CubicalCell X ι (k + 1) → ℝ)).toLinearMap
    let G := fun A ↦ Lp.twistedOp volume
      (fun w : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦ Matrix.gaussianKernel A 0 w.ofLp)
      (sliceElectric e I hr L) ξ
    let P : H →L[ℂ] H := sliceGaugeProjection e r k I hr ζ
    let K : H →L[ℂ] H := ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) • (G B ∘L P)
    let T := CFC.sqrt K ∘L sliceMagneticOp hr b hN hNC
    ∑' j, ‖T (v j)‖ₑ ^ 2 ≠ ∞ := by
  classical
  intro H L G P K T
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  let d : ℂ := ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ)
  let S := (G ((1 / 2 : ℝ) • B) ∘L P) ∘L sliceMagneticOp hr b hN hNC
  have hS : ∑' j, ‖S (v j)‖ₑ ^ 2 ≠ ∞ :=
    tsum_enorm_twistedOp_sliceMagneticOp_sq_ne_top hr (hB.smul one_half_pos) ξ ζ b hN hNC v
  have hroot : CFC.sqrt K = d • (G ((1 / 2 : ℝ) • B) ∘L P) :=
    sqrt_normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection hr L hB ξ ζ
  have hT : T = (d • ContinuousLinearMap.id ℂ H) ∘L S := by
    change CFC.sqrt K ∘L _ = _
    rw [hroot]
    rfl
  rw [hT]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hS)
    (ContinuousLinearMap.tsum_enorm_comp_apply_sq_le _ S v)

end AbelianGauge
