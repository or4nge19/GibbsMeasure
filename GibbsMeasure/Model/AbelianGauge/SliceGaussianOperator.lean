/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceConvolution
public import GibbsMeasure.Model.AbelianGauge.SliceTrace
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel

/-!
# Gaussian electric operators with magnetic weights

A positive definite quadratic form on all slice links gives a bounded integrable quotient
kernel after gauge projection. Multiplication by a magnetic weight makes the full kernel
square integrable. The heat parameters may vary with the links, as required by the changed
local variances in the C10-MT item of `Divergences.md`; the source variance trace is separate.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Complex
open scoped ENNReal

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  {e : ι → X} {r : ℝ} {k : ℕ}

/-- Gaussian domination gives a uniform bound on absolute periodisation and a finite
covering-space integral, for every measurable scalar density. -/
theorem exists_fibreDensity_norm_le_of_le_exp_neg_mul (hr : 0 < r)
    {h : (CubicalCell X ι k → ℝ) → ℂ} (hh : Measurable h) {C ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ A, ‖h A‖ ≤ C * Real.exp (-(ε * ∑ b, A b ^ 2))) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      (∀ c, fibreDensity e r k (fun A ↦ ‖h A‖ₑ) c ≤ M) ∧
      ∫⁻ A, ‖h A‖ₑ ≠ ∞ := by
  obtain ⟨M, hM, hfd, hint⟩ := exists_fibreDensity_ofReal_mul_exp_neg_mul_le (e := e) hr C hε
  have hle c := fibreDensity_mono (e := e) hr.ne'
    (fun A ↦ ENNReal.ofReal_le_ofReal (hdom A)) c
  simp only [ofReal_norm] at hle
  refine ⟨M, hM, fun c ↦ (hle c).trans (hfd c), ?_⟩
  rw [← lintegral_fibreDensity hr hh.enorm]
  exact ne_top_of_le_ne_top hint (lintegral_mono hle)

open scoped Classical in
/-- A nondegenerate Gaussian with an arbitrary real Bloch twist has a uniformly bounded
absolute fibre density. Its covering-space absolute integral is finite. -/
theorem exists_fibreDensity_norm_gaussianKernel_mul_character_le (hr : 0 < r)
    {Q : Matrix (CubicalCell X ι k) (CubicalCell X ι k) ℝ} (hQ : Q.PosDef)
    (β : CubicalCell X ι k → ℝ) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      (∀ c, fibreDensity e r k (fun A ↦
        ‖Matrix.gaussianKernel Q 0 A * cexp ((-(∑ b, β b * A b) : ℝ) * Complex.I)‖ₑ) c ≤ M) ∧
      ∫⁻ A, ‖Matrix.gaussianKernel Q 0 A *
        cexp ((-(∑ b, β b * A b) : ℝ) * Complex.I)‖ₑ ≠ ∞ := by
  classical
  obtain ⟨C, hC⟩ := Matrix.norm_gaussianKernel_le hQ (0 : CubicalCell X ι k → ℂ)
  let ε : ℝ := 1 / (8 * (1 + ∑ i, ∑ j, |Q i j|))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hdom A : ‖Matrix.gaussianKernel Q 0 A *
      cexp ((-(∑ b, β b * A b) : ℝ) * Complex.I)‖ ≤ C * Real.exp (-(ε * ∑ b, A b ^ 2)) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    convert hC A using 1
    congr 2
    simp only [dotProduct, ← sq]
    dsimp [ε]
    ring
  have hh : Measurable fun A : CubicalCell X ι k → ℝ ↦
      Matrix.gaussianKernel Q 0 A * cexp ((-(∑ b, β b * A b) : ℝ) * Complex.I) := by
    exact ((EuclideanSpace.continuous_gaussianKernel Q 0).measurable.comp
      (MeasurableEquiv.toLp 2 (CubicalCell X ι k → ℝ)).measurable).mul (by fun_prop)
  exact exists_fibreDensity_norm_le_of_le_exp_neg_mul hr hh hε hdom

/-- A gauge-projected translation integral followed by a magnetic multiplier has a
square-integrable kernel on the full product of slice spaces. The density hypotheses
hold for all positive definite Gaussian heat matrices by
`exists_fibreDensity_norm_gaussianKernel_mul_character_le`. -/
theorem hasL2Kernel_gaugeAverage_cfibreDensity_mul_magneticWeight
    {I J : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ)
    {h : (CubicalCell X ι (k + 1) → ℝ) → ℂ} (hh : Measurable h)
    (hint : ∫⁻ A, ‖h A‖ₑ ≠ ∞) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfd : ∀ c, fibreDensity e r (k + 1) (fun A ↦ ‖h A‖ₑ) c ≤ M)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    let κ := fun i ↦ gaugeAverage e r k (ζ i) (fun x ↦ cfibreDensity e r (k + 1) h (-x))
    let K := fun p : (Configuration e r (k + 1) × I) ×
        (Configuration e r (k + 1) × J) ↦
      κ p.1.2 (p.1.1 - p.2.1) * magneticWeight e r k b N p.2.1 p.1.2 p.2.2
    HasL2Kernel ((ContinuousLinearMap.weakIntegral volume (fun u ↦ h u •
        (sliceTranslation I hr (realShift e r (k + 1) u) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
            Lp ℂ 2 (sliceMeasure e r (k + 1) I))) ∘L
      sliceGaugeProjection e r k I hr ζ) ∘L
        Lp.fibreMatrixMul volume (fun c ↦ Matrix.of (magneticWeight e r k b N c))
          (memLp_top_magneticWeight b hN hNC)) K ∧
      MemLp K 2 ((sliceMeasure e r (k + 1) I).prod (sliceMeasure e r (k + 1) J)) := by
  intro κ K
  have := measurableNeg_configuration (e := e) (k := k + 1) hr
  have hfin c : fibreDensity e r (k + 1) (fun A ↦ ‖h A‖ₑ) c ≠ ∞ :=
    ne_top_of_le_ne_top hM (hfd c)
  have hκm i : Measurable (κ i) := measurable_gaugeAverage hr (ζ i)
    ((measurable_cfibreDensity hr.ne' hh hfin).comp measurable_neg)
  have hκK i c : ‖κ i c‖ₑ ≤ M := enorm_gaugeAverage_le hr (ζ i)
    (fun x ↦ (enorm_cfibreDensity_le hr.ne' h (-x)).trans (hfd (-x))) c
  have hκ1 i : ∫⁻ c, ‖κ i c‖ₑ ≤ ∫⁻ A, ‖h A‖ₑ := by
    refine (lintegral_enorm_gaugeAverage_le hr (ζ i)
      ((measurable_cfibreDensity hr.ne' hh hfin).comp measurable_neg)).trans ?_
    have := isNegInvariant_volume (e := e) (k := k + 1) hr
    change (∫⁻ c, ‖cfibreDensity e r (k + 1) h (-c)‖ₑ) ≤ _
    rw [lintegral_neg_eq_self (fun x ↦ ‖cfibreDensity e r (k + 1) h x‖ₑ)]
    exact (lintegral_mono fun c ↦ enorm_cfibreDensity_le hr.ne' h c).trans_eq
      (lintegral_fibreDensity hr hh.enorm)
  constructor
  · have hker := (hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection hr
        ζ hh hint hM hfd).comp_fibreMatrixMul
      (ae_of_all _ fun p ↦ memLp_sliceConvolutionKernel_row hr
        (fun i ↦ memLp_gaugeAverage_cfibreDensity hr (ζ i) hh hint hM hfd) p)
      (fun c ↦ Matrix.of (magneticWeight e r k b N c)) (memLp_top_magneticWeight b hN hNC)
    refine HasL2Kernel.congr_kernel (funext fun p ↦ ?_) hker
    rw [Finset.sum_eq_single p.1.2
      (fun i _ hi ↦ by rw [ite_eq_right (Ne.symm hi), zero_mul]) (by simp), ite_eq_left rfl]
    rfl
  · exact memLp_translationKernel_mul_magnetic hr hκm (ENNReal.mul_ne_top hM hint) hκK hκ1
      b hN ENNReal.ofReal_ne_top fun c i j ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hNC c i j)

open scoped Classical in
/-- The Gaussian electric factor with the local variances of P5, followed by the magnetic
multiplier, is Hilbert–Schmidt. The factor `r^(v/2)` is retained, with `v` the number of
gauge parameters. This proves the analytic finiteness assertion; identification with the
positive square root of `K_{β,S}` and the source variance trace remain in C10-MT. -/
theorem tsum_enorm_local_variance_slice_magneticWeight_sq_ne_top
    {I J κ : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (S : Finset (CubicalCell X ι (k + 1)))
    (β : CubicalCell X ι (k + 1) → ℝ) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (basis : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J))) :
    let Q : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ :=
      Matrix.diagonal fun σ ↦ if σ ∈ S then 1 / 8 else 1 / 4
    let h := fun A ↦ Matrix.gaussianKernel Q 0 A * cexp ((-(∑ σ, β σ * A σ) : ℝ) * Complex.I)
    let T := (((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ)) •
      ((ContinuousLinearMap.weakIntegral volume (fun u ↦ h u •
          (sliceTranslation I hr (realShift e r (k + 1) u) :
            Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
              Lp ℂ 2 (sliceMeasure e r (k + 1) I))) ∘L
        sliceGaugeProjection e r k I hr ζ) ∘L
          Lp.fibreMatrixMul volume (fun c ↦ Matrix.of (magneticWeight e r k b N c))
            (memLp_top_magneticWeight b hN hNC))
    ∑' a, ‖T (basis a)‖ₑ ^ 2 ≠ ∞ := by
  classical
  intro Q h T
  have hQ : Q.PosDef := Matrix.posDef_diagonal_iff.2 fun σ ↦ by
    split_ifs <;> norm_num
  have hh : Measurable h :=
    ((EuclideanSpace.continuous_gaussianKernel Q 0).measurable.comp
      (MeasurableEquiv.toLp 2 (CubicalCell X ι (k + 1) → ℝ)).measurable).mul (by fun_prop)
  obtain ⟨M, hM, hfd, hint⟩ :=
    exists_fibreDensity_norm_gaussianKernel_mul_character_le hr hQ β
  obtain ⟨hker, hL2⟩ := hasL2Kernel_gaugeAverage_cfibreDensity_mul_magneticWeight hr ζ
    hh hint hM hfd b hN hNC
  let a : ℂ := ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ)
  have := sigmaFinite_sliceMeasure (I := I) (e := e) (k := k + 1) hr
  have := sigmaFinite_sliceMeasure (I := J) (e := e) (k := k + 1) hr
  let K := fun p : (Configuration e r (k + 1) × I) ×
      (Configuration e r (k + 1) × J) ↦
    gaugeAverage e r k (ζ p.1.2) (fun x ↦ cfibreDensity e r (k + 1) h (-x))
      (p.1.1 - p.2.1) * magneticWeight e r k b N p.2.1 p.1.2 p.2.2
  have hscaled : HasL2Kernel T (fun p ↦ a * K p) := by
    intro f
    dsimp only [T]
    rw [_root_.smul_apply]
    refine (Lp.coeFn_smul a _).trans ?_
    filter_upwards [hker f] with p hp
    change a * _ = _
    rw [hp, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun q ↦ (mul_assoc _ _ _).symm)
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel hscaled (hL2.const_mul a) basis

end AbelianGauge
