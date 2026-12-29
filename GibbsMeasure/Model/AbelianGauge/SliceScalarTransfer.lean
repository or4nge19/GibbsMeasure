/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceGaussianOperator
public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Linear

/-!
# Scalar electric insertions in slice transfers

A scalar electric density and the existing charge character construct a gauge-projected
convolution between the magnetic multipliers. The gauge volume is retained explicitly.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain Matrix
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- Integrating a charge character against a periodised scalar density retains the
full gauge volume. No integrability premise is needed for this normalization identity. -/
theorem integral_cfibreDensity_mul_phaseCharacter_eq_gaugeAverage
    {Y ι : Type*} [AddCommGroup Y] [Fintype Y] [LinearOrder ι] [Fintype ι]
    {e' : ι → Y} {r : ℝ} {k : ℕ}
    (hr : r ≠ 0) (ζ : CubicalCell Y ι k → ℤ)
    (h : (CubicalCell Y ι (k + 1) → ℝ) → ℂ)
    (c : Configuration e' r (k + 1)) :
    ∫ α, cfibreDensity e' r (k + 1)
        (fun E ↦ h E * phaseCharacter r ζ (fun v ↦ (α v : AddCircle r)))
        (c - realShift e' r (k + 1) (coboundary e' k α))
        ∂(Measure.pi fun _ : CubicalCell Y ι k ↦ boxMeasure₁ r) =
      ((r ^ Fintype.card (CubicalCell Y ι k) : ℝ) : ℂ) *
        gaugeAverage e' r k ζ (cfibreDensity e' r (k + 1) h) c := by
  have hpos : (r ^ Fintype.card (CubicalCell Y ι k)) ≠ 0 := pow_ne_zero _ hr
  rw [gaugeAverage, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos,
    Complex.ofReal_one, one_mul, volume_pi, Measure.restrict_pi_pi]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  dsimp only
  rw [show (fun E ↦ h E * phaseCharacter r ζ (fun v ↦ (α v : AddCircle r))) =
    (fun E ↦ phaseCharacter r ζ (fun v ↦ (α v : AddCircle r)) * h E) by
      funext E; exact mul_comm _ _]
  rw [cfibreDensity_const_mul hr, phaseCharacter_coe]

/-- Gaussian domination makes a periodised density integrable over one gauge box,
including a density that depends measurably on its lower slice and gauge parameter. -/
theorem integrable_cfibreDensity_sub_realShift
    {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ}
    (hr : 0 < r)
    {h : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ) →
      (CubicalCell Y (Fin n) (0 + 1) → ℝ) → ℂ}
    (hh : Measurable (Function.uncurry h)) {C ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ p E, ‖h p E‖ ≤ C * Real.exp (-(ε * ∑ b, E b ^ 2)))
    (x x' : Configuration e' r (0 + 1)) :
    Integrable (fun α ↦ cfibreDensity e' r (0 + 1) (h (x, α))
      (x' - x - realShift e' r (0 + 1) (coboundary e' 0 α)))
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) := by
  have : IsFiniteMeasure (boxMeasure₁ r) := isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨M, hM, hfd, -⟩ :=
    exists_fibreDensity_ofReal_mul_exp_neg_mul_le (e := e') (k := 0 + 1) hr C hε
  have hle p c := fibreDensity_mono (e := e') (k := 0 + 1) hr.ne'
    (fun E ↦ ENNReal.ofReal_le_ofReal (hdom p E)) c
  simp only [ofReal_norm] at hle
  have hm := (measurable_cfibreDensity_sub_realShift hr hh fun p c ↦
    ne_top_of_le_ne_top hM ((hle p c).trans (hfd c))).comp
      (f := fun α : CubicalCell Y (Fin n) 0 → ℝ ↦ ((x, α), x'))
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  exact ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded_enorm hM
    (ae_of_all _ fun α ↦ (enorm_cfibreDensity_le hr.ne' _ _).trans
      ((hle (x, α) _).trans (hfd _)))⟩

variable {Y I J : Type*} [AddCommGroup Y] [Fintype Y]
  [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {n : ℕ} {e' : Fin n → Y} {r : ℝ}

/-- A scalar link-plane density gives the actual projected convolution between the
magnetic factors. Gaussian domination supplies all periodisation and kernel bounds. -/
theorem transferOp_sliceInsIntegrand_scalar (hr : 0 < r)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    {h : (CubicalCell Y (Fin n) (0 + 1) → ℝ) → ℂ} (hh : Measurable h)
    {C ε : ℝ} (hε : 0 < ε)
    (hdom : ∀ E, ‖h E‖ ≤ C * Real.exp (-(ε * ∑ b, E b ^ 2)))
    {N : Configuration e' r (0 + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    let ν := Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r
    let Ψ := fun (x : Configuration e' r (0 + 1)) a x' ↦ Matrix.of fun i i' ↦
      cfibreDensity e' r (0 + 1)
        (fun E ↦ h E * (Matrix.diagonal fun l ↦
          phaseCharacter r (ζ l) (fun v ↦ (a v : AddCircle r))) i i')
        (x' - x - realShift e' r (0 + 1) (coboundary e' 0 a))
    let G := ContinuousLinearMap.weakIntegral volume (fun u ↦ h (-u) •
      (sliceTranslation I hr (realShift e' r (0 + 1) u)).val)
    transferOp (Z := Configuration e' r (0 + 1)) ν volume
        (sliceInsIntegrand e' r N b b' Ψ) =
      ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) •
        (sliceMagneticOpStar (k := 0) (N := N) hr b' hN hNC ∘L
          (G ∘L sliceGaugeProjection e' r 0 I hr ζ) ∘L
            sliceMagneticOp (k := 0) (N := N) hr b hN hNC) := by
  intro ν Ψ G
  have := sigmaFinite_volume_configuration (e := e') (k := 0 + 1) hr
  have : IsFiniteMeasure (boxMeasure₁ r) := isFiniteMeasure_restrict.2 (by simp)
  let h' := fun E ↦ h (-E)
  have hh' : Measurable h' := hh.comp measurable_neg
  have hdom' (E) : ‖h' E‖ ≤ C * Real.exp (-(ε * ∑ b, E b ^ 2)) := by
    simpa only [h', Pi.neg_apply, neg_sq] using hdom (-E)
  obtain ⟨M', hM', hfd', hHi⟩ :=
    exists_fibreDensity_norm_le_of_le_exp_neg_mul (e := e') (k := 0 + 1) hr hh' hε hdom'
  have hK := hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection
    hr ζ hh' hHi hM' hfd'
  have hrow := fun p ↦ memLp_sliceConvolutionKernel_row hr
    (fun i ↦ memLp_gaugeAverage_cfibreDensity hr (ζ i) hh' hHi hM' hfd') p
  have hsand := hK.fibreMatrixMul_sandwich (ae_of_all _ hrow)
    (fun c ↦ (Matrix.of (magneticWeight e' r 0 b' N c))ᴴ)
    (fun i j ↦ (memLp_top_magneticWeight b' hN hNC j i).star)
    (fun c ↦ Matrix.of (magneticWeight e' r 0 b N c))
    (memLp_top_magneticWeight b hN hNC)
  let H := fun (p : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ))
      i i' E ↦ h E * (Matrix.diagonal fun l ↦
        phaseCharacter r (ζ l) (fun v ↦ (p.2 v : AddCircle r))) i i'
  have hHb (p i i' E) : ‖H p i i' E‖ ≤ C * Real.exp (-(ε * ∑ b, E b ^ 2)) := by
    dsimp [H]
    by_cases hi : i = i'
    · simp only [hi, Matrix.diagonal_apply_eq, norm_mul, norm_phaseCharacter, mul_one]
      exact hdom E
    · simp only [Matrix.diagonal_apply_ne _ hi, mul_zero, norm_zero]
      exact (norm_nonneg (h E)).trans (hdom E)
  have hHm (i i') : Measurable (Function.uncurry fun p E ↦ H p i i' E) := by
    by_cases hi : i = i'
    · simp only [H, hi, Matrix.diagonal_apply_eq]
      exact (hh.comp measurable_snd).mul ((measurable_phaseCharacter (ζ i')).comp
        (measurable_pi_iff.2 fun v ↦ AddCircle.measurable_mk'.comp
          ((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst))))
    · simp only [H, Matrix.diagonal_apply_ne _ hi, mul_zero]
      exact measurable_const
  have hΨint (x x' i i') : Integrable (fun a ↦ Ψ x a x' i i') ν :=
    integrable_cfibreDensity_sub_realShift hr (hHm i i') hε
      (fun p E ↦ hHb p i i' E) x x'
  have hg := measurable_sliceInsIntegrand_cfibreDensity_apply hr hN b b' hHm hε hHb
  have h2 := lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top
    hr hNC b b' hε hHb
  have htransfer := hasL2Kernel_transferOp (Z := Configuration e' r (0 + 1)) hg h2
  let a : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ)
  have hfun (c : Configuration e' r (0 + 1)) :
      cfibreDensity e' r (0 + 1) h' (-c) = cfibreDensity e' r (0 + 1) h c := by
    rw [cfibreDensity_neg hr.ne']
    simp only [h', neg_neg]
  have havg (x x' i i') :
      (∫ α, Ψ x α x' i i' ∂ν) =
        a * if i = i' then gaugeAverage e' r 0 (ζ i)
          (fun c ↦ cfibreDensity e' r (0 + 1) h' (-c)) (x' - x) else 0 := by
    simp only [Ψ, Matrix.of_apply]
    by_cases hi : i = i'
    · subst i'
      simp only [Matrix.diagonal_apply_eq, hfun, ite_true]
      exact integral_cfibreDensity_mul_phaseCharacter_eq_gaugeAverage hr.ne' (ζ i) h (x' - x)
    · simp only [Matrix.diagonal_apply_ne _ hi, mul_zero, hi, ite_false]
      have hz : cfibreDensity e' r (0 + 1) (fun _ ↦ (0 : ℂ)) = 0 := by
        funext c
        simpa only [zero_mul, Pi.zero_apply] using
          cfibreDensity_const_mul (e := e') (k := 0 + 1)
          hr.ne' (0 : ℂ) h c
      simp only [hz, Pi.zero_apply, integral_zero]
  have hk (p : (Configuration e' r (0 + 1) × J) ×
      (Configuration e' r (0 + 1) × J)) :
      a * (∑ i, ∑ i', star (magneticWeight e' r 0 b' N p.1.1 i p.1.2) *
        (if i = i' then gaugeAverage e' r 0 (ζ i)
          (fun c ↦ cfibreDensity e' r (0 + 1) h' (-c)) (p.1.1 - p.2.1) else 0) *
        magneticWeight e' r 0 b N p.2.1 i' p.2.2) =
      transferKernel ν (sliceInsIntegrand e' r N b b' Ψ) p := by
    simp only [transferKernel, sliceInsIntegrand, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [integral_finsetSum _ fun i' _ ↦ (integrable_finsetSum _ fun i _ ↦
      (hΨint p.2.1 p.1.1 i i').const_mul _).mul_const _]
    simp only [integral_mul_const]
    simp_rw [integral_finsetSum _ fun i _ ↦ (hΨint p.2.1 p.1.1 i _).const_mul _,
      integral_const_mul, havg]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun i' _ ↦ by ring)
  have hkernel := HasL2Kernel.congr_kernel (funext hk) (hsand.smul a)
  have key := htransfer.unique hkernel
  simpa only [sliceMagneticOp, sliceMagneticOpStar, a, G, h'] using key

end AbelianGauge
