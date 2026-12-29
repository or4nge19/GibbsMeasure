/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceScalarTransfer

/-!
# Bounded electric observables in the slice trace

The existing configuration disintegration and path trace apply to arbitrary bounded
measurable electric observables, independently on each slab. No local lift, support box
or free column is needed for an observable of the actual curvature.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- A common unitary change of row coordinates preserves the actual slice weight,
provided the link-plane matrices change in the same coordinates. -/
theorem sliceInsTransferWeight_unitary
    {T Y I J : Type*} [AddCommGroup T] [AddCommGroup Y]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {n steps : ℕ} {τ : T} {e' : Fin n → Y} {r : ℝ}
    (e : Fin (steps + 2) ≃ T) (N : Configuration e' r 1 → Matrix I J ℂ)
    (s : T → Configuration e' r 1) (Φ : Fin (steps + 2) → Matrix I I ℂ)
    (U : unitaryGroup I ℂ) :
    sliceInsTransferWeight τ e' r e (fun c ↦ (U : Matrix I I ℂ)ᴴ * N c) s
      (fun i ↦ (U : Matrix I I ℂ)ᴴ * Φ i * (U : Matrix I I ℂ)) =
        sliceInsTransferWeight τ e' r e N s Φ := by
  have hU : (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.property
  have hletter (i : Fin (steps + 2)) :
      ((U : Matrix I I ℂ)ᴴ * N (s (e i + τ)))ᴴ *
        ((U : Matrix I I ℂ)ᴴ * Φ i * (U : Matrix I I ℂ)) *
        ((U : Matrix I I ℂ)ᴴ * N (s (e i))) =
      (N (s (e i + τ)))ᴴ * Φ i * N (s (e i)) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix I I ℂ), hU, Matrix.one_mul,
      ← Matrix.mul_assoc (U : Matrix I I ℂ), hU, Matrix.one_mul]
  unfold sliceInsTransferWeight
  simp only [hletter]


/-- Every bounded measurable electric observable gives its actual scalar transfer trace.
The electric Gaussian is unnormalized, so the Fourier constants remain in the operators. -/
theorem integral_exp_mul_sliceTransferWeight_mul_prod_eq_trace
    {T Y I J : Type*} [AddCommGroup T] [Fintype T] [AddCommGroup Y] [Fintype Y]
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {n steps : ℕ} {τ : T} {e' : Fin n → Y} {r : ℝ} (hr : 0 < r)
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    {N : Configuration e' r (0 + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (f : T → (CubicalCell Y (Fin n) (0 + 1) → ℝ) → ℂ)
    (hf : ∀ t, Measurable (f t)) {C : ℝ} (hbound : ∀ t E, ‖f t E‖ ≤ C)
    {κ : Type*} [Countable κ]
    (v : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r (0 + 1) J))) :
    let h := fun t E ↦ (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * f t E
    let Ψ := fun t (x : Configuration e' r (0 + 1)) a x' ↦ Matrix.of fun i i' ↦
      cfibreDensity e' r (0 + 1)
        (fun E ↦ h t E * (Matrix.diagonal fun l ↦
          phaseCharacter r (ζ l) (fun z ↦ (a z : AddCircle r))) i i')
        (x' - x - realShift e' r (0 + 1) (coboundary e' 0 a))
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ e') r 1 c σ ^ 2) / 2) : ℂ) *
        sliceTransferWeight τ e' r e ζ N (fun t ↦ configurationSlice τ e' r 1 t c)
          (fun t ↦ temporalPhase τ e' r t c) *
        ∏ t, f t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) =
      ∑' j, ⟪v j, (List.ofFn fun i ↦ transferOp
        (Z := Configuration e' r (0 + 1))
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume
        (sliceInsIntegrand e' r N 0 0 (Ψ (e i)))).prod (v j)⟫_ℂ := by
  classical
  intro h Ψ
  have hC : 0 ≤ C := (norm_nonneg (f (e 0) 0)).trans (hbound (e 0) 0)
  let Φ := fun t (p : (Configuration e' r (0 + 1) × Configuration e' r (0 + 1)) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) E ↦
    f t E • Matrix.diagonal fun i ↦ phaseCharacter r (ζ i) p.2
  have hΦm (t i i') : Measurable (Function.uncurry fun p E ↦ Φ t p E i i') := by
    by_cases hi : i = i'
    · simp only [Φ, hi, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
      exact ((hf t).comp measurable_snd).mul
        ((measurable_phaseCharacter (ζ i')).comp (measurable_snd.comp measurable_fst))
    · simp only [Φ, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hi, mul_zero]
      exact measurable_const
  have hentry (t p E i i') :
      ‖(Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * Φ t p E i i'‖ ≤
        C * Real.exp (-((1 / 2 : ℝ) * ∑ b, E b ^ 2)) := by
    by_cases hi : i = i'
    · simp only [Φ, hi, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
        norm_mul, norm_phaseCharacter, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hbound t E) (Real.exp_pos _).le).trans_eq (by
        rw [mul_comm]
        congr 2
        ring)
    · simp only [Φ, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hi,
        mul_zero, norm_zero]
      exact mul_nonneg hC (Real.exp_pos _).le
  have hdom (t p E) :
      ∑ i, ∑ i', ‖(Real.exp (-(∑ b, (E b + temporalSlice t
        (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) b) ^ 2) / 2) : ℂ) * Φ t p E i i'‖ ≤
        ((Fintype.card I : ℝ) ^ 2 * C) *
          Real.exp (-((1 / 2 : ℝ) * ∑ b, E b ^ 2)) := by
    simp only [temporalSlice, Pi.zero_apply, add_zero]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦
      hentry t p E i i').trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have unfoldIntegral := integral_exp_mul_sliceInsTransferWeight_eq_integral_of_le
    (τ := τ) hr e hN hNC (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) hΦm
    (mul_nonneg (sq_nonneg _) hC) (by norm_num : (0 : ℝ) < 1 / 2) hdom
  have hh (t) : Measurable (h t) :=
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun b _ ↦
        (measurable_pi_apply b).pow_const 2).neg.div_const 2))).mul (hf t)
  let H := fun t (p : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ))
      i i' E ↦ h t E * (Matrix.diagonal fun l ↦
        phaseCharacter r (ζ l) (fun z ↦ (p.2 z : AddCircle r))) i i'
  have hHm (t i i') : Measurable (Function.uncurry fun p E ↦ H t p i i' E) := by
    by_cases hi : i = i'
    · simp only [H, hi, Matrix.diagonal_apply_eq]
      exact ((hh t).comp measurable_snd).mul ((measurable_phaseCharacter (ζ i')).comp
        (measurable_pi_iff.2 fun z ↦ AddCircle.measurable_mk'.comp
          ((measurable_pi_apply z).comp (measurable_snd.comp measurable_fst))))
    · simp only [H, Matrix.diagonal_apply_ne _ hi, mul_zero]
      exact measurable_const
  have hHb (t p i i' E) : ‖H t p i i' E‖ ≤
      C * Real.exp (-((1 / 2 : ℝ) * ∑ b, E b ^ 2)) := by
    simpa only [H, h, Φ, Matrix.smul_apply, smul_eq_mul, mul_assoc] using
      hentry t ((p.1, p.1), fun z ↦ (p.2 z : AddCircle r)) E i i'
  have hg (t i i') := measurable_sliceInsIntegrand_cfibreDensity_apply
    hr hN 0 0 (hHm t) (by norm_num : (0 : ℝ) < 1 / 2) (hHb t) i i'
  have h2 (t) := lintegral_transferAbsKernel_sliceInsIntegrand_cfibreDensity_sq_ne_top
    hr hNC 0 0 (by norm_num : (0 : ℝ) < 1 / 2) (hHb t)
  have pathTrace := tsum_inner_list_prod_transferOp_sliceInsIntegrand_eq
    hr e he N (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) Ψ hg h2 v
  simp only [spatialSlice, Pi.zero_apply] at pathTrace
  refine Eq.trans ?_ (unfoldIntegral.trans ?_)
  · apply integral_congr_ae
    filter_upwards [] with c
    simp only [Pi.zero_apply, add_zero]
    dsimp only [Φ]
    rw [sliceInsTransferWeight_smul]
    have hprod : (∏ i, f (e i)
        (temporalSlice (e i) (fieldStrength (timeSteps τ e') r 1 c))) =
        ∏ t, f t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) :=
      Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
    rw [hprod]
    simp only [sliceTransferWeight]
    ring
  · refine Eq.trans ?_ pathTrace.symm
    apply integral_congr_ae
    filter_upwards [] with p
    simp only [spatialSlice, temporalSlice, Pi.zero_apply, add_zero]
    apply congrArg (fun z : ℂ ↦
      ((∏ t, Real.exp (-(∑ σ, fieldStrength e' r 1 (p.1 t) σ ^ 2) / 2) : ℝ) : ℂ) * z)
    apply congrArg (sliceInsTransferWeight τ e' r e N p.1)
    funext i
    ext j j'
    dsimp only [Ψ, Matrix.of_apply]
    congr 1
    funext E
    simp only [Φ, h, Matrix.smul_apply, smul_eq_mul, mul_assoc]

end AbelianGauge
