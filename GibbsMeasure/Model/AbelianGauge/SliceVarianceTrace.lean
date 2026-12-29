/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceScalarGaussian
public import GibbsMeasure.Model.AbelianGauge.SliceScalarTrace
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianRoot
public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryTrace
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.FourierKernel.Diagonal

/-!
# Electric variance observables and Gaussian Gram traces

The selected-link variance correction has its exact Fourier normalization and
constructs the Gram operator of the normalized projected Gaussian root.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain Complex ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- The actual electric character and selected-link variance correction give the
quarter/half Gaussian density, with the full unnormalized Fourier scalar. -/
theorem exp_mul_variance_correction_eq_gaussian
    {Y : Type*} [Fintype Y] {n : ℕ}
    [DecidableEq (CubicalCell Y (Fin n) (0 + 1))]
    (S : Finset (CubicalCell Y (Fin n) (0 + 1)))
    (β E : CubicalCell Y (Fin n) (0 + 1) → ℝ) :
    (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) *
        (Complex.exp ((∑ b, β b * E b : ℝ) * I) *
          ((∏ b ∈ S, Real.sqrt 2 * Real.exp (-E b ^ 2 / 2) : ℝ) : ℂ)) =
      ((Real.sqrt (2 * Real.pi) ^
        Fintype.card (CubicalCell Y (Fin n) (0 + 1)) : ℝ) : ℂ) *
        (Matrix.gaussianKernel (diagonal fun b ↦ if b ∈ S then (1 / 4 : ℝ) else 1 / 2)
          0 E * ((Real.fourierChar (inner ℝ (WithLp.toLp 2 (-E))
            (WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β b)) : Circle) : ℂ)) := by
  classical
  have hphase : ((Real.fourierChar (inner ℝ (WithLp.toLp 2 (-E))
      (WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β b)) : Circle) : ℂ) =
        Complex.exp ((∑ b, β b * E b : ℝ) * I) := by
    rw [EuclideanSpace.inner_toLp_toLp, Real.fourierChar_apply]
    congr 1
    simp only [dotProduct, Pi.star_apply, star_trivial, Pi.neg_apply]
    rw [show (∑ b, -(2 * Real.pi)⁻¹ * β b * -E b) =
        (2 * Real.pi)⁻¹ * ∑ b, β b * E b by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring]
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hgauss := exp_neg_sum_sq_add_eq
    (0 : CubicalCell Y (Fin n) (0 + 1) → ℝ) E
  simp only [Pi.zero_apply, add_zero] at hgauss
  rw [hphase, gaussianKernel_diagonal_quarter_half, hgauss]
  push_cast
  ring

/-- One unnormalized electric variance insertion is the exact Gram operator of
`sqrt(K_beta,S) M`, including the Fourier scalar and the gauge-volume factor. -/
theorem transferOp_sliceInsIntegrand_variance_eq_adjoint_mul
    {Y I J : Type*} [AddCommGroup Y] [Fintype Y]
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {n : ℕ} {e : Fin n → Y} {r : ℝ}
    [DecidableEq (CubicalCell Y (Fin n) (0 + 1))] (hr : 0 < r)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (S : Finset (CubicalCell Y (Fin n) (0 + 1)))
    (β : CubicalCell Y (Fin n) (0 + 1) → ℝ)
    {N : Configuration e r (0 + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    let h := fun E : CubicalCell Y (Fin n) (0 + 1) → ℝ ↦
      (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) *
        (Complex.exp ((∑ b, β b * E b : ℝ) * Complex.I) *
          ((∏ b ∈ S, Real.sqrt 2 * Real.exp (-E b ^ 2 / 2) : ℝ) : ℂ))
    let Ψ := fun (x : Configuration e r (0 + 1)) a x' ↦ Matrix.of fun i i' ↦
      cfibreDensity e r (0 + 1)
        (fun E ↦ h E * (Matrix.diagonal fun l ↦
          phaseCharacter r (ζ l) (fun v ↦ (a v : AddCircle r))) i i')
        (x' - x - realShift e r (0 + 1) (coboundary e 0 a))
    let B := diagonal fun b ↦ if b ∈ S then (1 / 4 : ℝ) else 1 / 2
    let ξ := WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β b
    let T := sliceGaussianRoot (e := e) hr B ξ ζ ∘L sliceMagneticOp hr 0 hN hNC
    transferOp (Z := Configuration e r (0 + 1))
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume
      (sliceInsIntegrand e r N 0 0 Ψ) =
        ((Real.sqrt (2 * Real.pi) ^
          Fintype.card (CubicalCell Y (Fin n) (0 + 1)) : ℝ) : ℂ) • (adjoint T ∘L T) := by
  classical
  intro h Ψ B ξ T
  let a : ℂ := ((Real.sqrt (2 * Real.pi) ^
    Fintype.card (CubicalCell Y (Fin n) (0 + 1)) : ℝ) : ℂ)
  let g := fun E : CubicalCell Y (Fin n) (0 + 1) → ℝ ↦
    Matrix.gaussianKernel B 0 E * ((Real.fourierChar
      (inner ℝ (WithLp.toLp 2 (-E)) ξ) : Circle) : ℂ)
  let Ψg := fun (x : Configuration e r (0 + 1)) α x' ↦ Matrix.of fun i i' ↦
    cfibreDensity e r (0 + 1)
      (fun E ↦ g E * (Matrix.diagonal fun l ↦
        phaseCharacter r (ζ l) (fun v ↦ (α v : AddCircle r))) i i')
      (x' - x - realShift e r (0 + 1) (coboundary e 0 α))
  have hB : B.PosDef := Matrix.PosDef.diagonal fun b ↦ by
    split_ifs <;> norm_num
  have hΨ : Ψ = fun x α x' ↦ a • Ψg x α x' := by
    funext x α x'
    ext i i'
    simp only [Ψ, Ψg, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← cfibreDensity_const_mul hr.ne']
    congr 1
    funext E
    dsimp only [h, g]
    rw [exp_mul_variance_correction_eq_gaussian S β E]
    exact mul_assoc _ _ _
  have hintegrand : sliceInsIntegrand e r N 0 0 Ψ = fun x α x' ↦
      a • sliceInsIntegrand e r N 0 0 Ψg x α x' := by
    rw [hΨ]
    funext x α x'
    simp only [sliceInsIntegrand, Matrix.mul_smul, Matrix.smul_mul]
  have base := transferOp_sliceInsIntegrand_gaussian_eq_adjoint_mul
    (e' := e) hr ζ hB ξ hN hNC 0
  exact (congrArg (transferOp (Z := Configuration e r (0 + 1))
    (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume) hintegrand).trans
      ((transferOp_smul _ _ a _).trans (congrArg
        (fun A : Lp ℂ 2 (sliceMeasure e r (0 + 1) J) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e r (0 + 1) J) ↦ a • A) base))

/-- The actual bounded electric variance observable gives the positive Gram moment
of the same normalized transfer. This is the scalar slice-weight identity; identifying
the original Pauli functional and its crossing boundary spaces is a separate step. -/
theorem integral_sliceTransferWeight_variance_eq_trace
    {T Y I J : Type*} [AddCommGroup T] [Fintype T] [AddCommGroup Y] [Fintype Y]
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {n steps : ℕ} {τ : T} {e' : Fin n → Y} {r : ℝ}
    [DecidableEq (CubicalCell Y (Fin n) (0 + 1))] (hr : 0 < r)
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (S : Finset (CubicalCell Y (Fin n) (0 + 1)))
    (β : CubicalCell Y (Fin n) (0 + 1) → ℝ)
    {N : Configuration e' r (0 + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) {κ : Type*} [Countable κ]
    (v : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r (0 + 1) J))) :
    let B := diagonal fun b ↦ if b ∈ S then (1 / 4 : ℝ) else 1 / 2
    let ξ := WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β b
    let A := sliceGaussianRoot (e := e') hr B ξ ζ ∘L sliceMagneticOp hr 0 hN hNC
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ e') r 1 c σ ^ 2) / 2) : ℂ) *
        sliceTransferWeight τ e' r e ζ N (fun t ↦ configurationSlice τ e' r 1 t c)
          (fun t ↦ temporalPhase τ e' r t c) *
        ∏ t, (Complex.exp ((∑ b, β b *
          temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b : ℝ) * Complex.I) *
            ((∏ b ∈ S, Real.sqrt 2 * Real.exp
              (-temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b ^ 2 / 2) : ℝ) : ℂ)) =
      (((Real.sqrt (2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) (0 + 1))) ^
        (steps + 2) : ℝ) : ℂ) *
          ∑' j, ⟪v j, ((adjoint A ∘L A) ^ (steps + 2)) (v j)⟫_ℂ := by
  classical
  intro B ξ A
  let f := fun E : CubicalCell Y (Fin n) (0 + 1) → ℝ ↦
    Complex.exp ((∑ b, β b * E b : ℝ) * Complex.I) *
      ((∏ b ∈ S, Real.sqrt 2 * Real.exp (-E b ^ 2 / 2) : ℝ) : ℂ)
  let h := fun E : CubicalCell Y (Fin n) (0 + 1) → ℝ ↦
    (Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * f E
  let Ψ := fun (x : Configuration e' r (0 + 1)) α x' ↦ Matrix.of fun i i' ↦
    cfibreDensity e' r (0 + 1)
      (fun E ↦ h E * (Matrix.diagonal fun l ↦
        phaseCharacter r (ζ l) (fun z ↦ (α z : AddCircle r))) i i')
      (x' - x - realShift e' r (0 + 1) (coboundary e' 0 α))
  let a : ℂ := ((Real.sqrt (2 * Real.pi) ^
    Fintype.card (CubicalCell Y (Fin n) (0 + 1)) : ℝ) : ℂ)
  have hf : Measurable f := by fun_prop
  have hb (E) : ‖f E‖ ≤ (2 : ℝ) ^ ((S.card : ℝ) / 2) := by
    have hpos : 0 ≤ ∏ b ∈ S, Real.sqrt 2 * Real.exp (-E b ^ 2 / 2) :=
      Finset.prod_nonneg fun b _ ↦ mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_pos _).le
    simp only [f, norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hpos]
    exact ProbabilityTheory.prod_sqrt_two_mul_exp_neg_sq_div_two_le S E
  have base := integral_exp_mul_sliceTransferWeight_mul_prod_eq_trace
    (τ := τ) (e' := e') (N := N) hr e he ζ hN hNC (fun _ ↦ f) (fun _ ↦ hf) (fun _ ↦ hb) v
  have hstep : transferOp (Z := Configuration e' r (0 + 1))
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume
        (sliceInsIntegrand e' r N 0 0 Ψ) = a • (adjoint A ∘L A) :=
    transferOp_sliceInsIntegrand_variance_eq_adjoint_mul (e := e') (N := N) hr ζ S β hN hNC
  have hword : (List.ofFn fun _ : Fin (steps + 2) ↦ transferOp
      (Z := Configuration e' r (0 + 1))
      (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume
        (sliceInsIntegrand e' r N 0 0 Ψ)).prod =
      a ^ (steps + 2) • ((adjoint A ∘L A) ^ (steps + 2)) := by
    simp only [hstep, List.ofFn_const, List.prod_replicate, smul_pow]
  refine base.trans ?_
  change (∑' j, ⟪v j, (List.ofFn fun _ : Fin (steps + 2) ↦ transferOp
    (Z := Configuration e' r (0 + 1))
    (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) volume
      (sliceInsIntegrand e' r N 0 0 Ψ)).prod (v j)⟫_ℂ) = _
  refine (congrArg (fun W : Lp ℂ 2 (sliceMeasure e' r (0 + 1) J) →L[ℂ]
    Lp ℂ 2 (sliceMeasure e' r (0 + 1) J) ↦ ∑' j, ⟪v j, W (v j)⟫_ℂ) hword).trans ?_
  simp only [_root_.smul_apply, inner_smul_right, tsum_mul_left, a, Complex.ofReal_pow]

/-- The scalar variance trace restricts to the rectangular boundary transfer when
the magnetic rows and columns are supported there. The full Gaussian proves all
Hilbert--Schmidt bounds; neither boundary basis needs a countability premise.
This is a reduction to magnetic support, not the original Pauli source statement. -/
theorem integral_sliceTransferWeight_variance_eq_boundary_trace
    {T Y I J K : Type*} [AddCommGroup T] [Fintype T] [AddCommGroup Y] [Fintype Y]
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {n steps : ℕ} {τ : T} {e' : Fin n → Y} {r : ℝ}
    [DecidableEq (CubicalCell Y (Fin n) (0 + 1))] (hr : 0 < r)
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (embL : J ↪ I) (embS : K ↪ I) (ζ : I → CubicalCell Y (Fin n) 0 → ℤ)
    (S : Finset (CubicalCell Y (Fin n) (0 + 1)))
    (β : CubicalCell Y (Fin n) (0 + 1) → ℝ)
    {N : Configuration e' r (0 + 1) → Matrix I I ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (hrows : ∀ c i j, i ∉ Set.range embL → N c i j = 0)
    (hcols : ∀ c i j, j ∉ Set.range embS → N c i j = 0)
    {κ : Type*} (v : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r (0 + 1) K))) :
    let B := diagonal fun b ↦ if b ∈ S then (1 / 4 : ℝ) else 1 / 2
    let ξ := WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β b
    let A := sliceGaussianRoot (e := e') hr B ξ (ζ ∘ embL) ∘L sliceMagneticOp hr 0
      (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j))
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ e') r 1 c σ ^ 2) / 2) : ℂ) *
        sliceTransferWeight τ e' r e ζ N (fun t ↦ configurationSlice τ e' r 1 t c)
          (fun t ↦ temporalPhase τ e' r t c) *
        ∏ t, (Complex.exp ((∑ b, β b *
          temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b : ℝ) * Complex.I) *
            ((∏ b ∈ S, Real.sqrt 2 * Real.exp
              (-temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b ^ 2 / 2) : ℝ) : ℂ)) =
      (((Real.sqrt (2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) (0 + 1))) ^
        (steps + 2) : ℝ) : ℂ) *
          ∑' j, ⟪v j, ((adjoint A ∘L A) ^ (steps + 2)) (v j)⟫_ℂ := by
  intro B ξ A
  refine (exists_countable_hilbertBasis_slice (e := e') (r := r)
    (k := 0 + 1) (I := I) hr).elim fun η hη ↦ ?_
  refine hη.elim fun hη hbI ↦ ?_
  let : Countable η := hη
  refine hbI.elim fun vI ↦ ?_
  refine (exists_countable_hilbertBasis_slice (e := e') (r := r)
    (k := 0 + 1) (I := J) hr).elim fun θ hθ ↦ ?_
  refine hθ.elim fun _ hbL ↦ ?_
  refine hbL.elim fun vL ↦ ?_
  have hB : B.PosDef := Matrix.PosDef.diagonal fun b ↦ by
    split_ifs <;> norm_num
  have hraw := integral_sliceTransferWeight_variance_eq_trace
    (τ := τ) (e' := e') (N := N) hr e he ζ S β hN hNC vI
  have hcomp := tsum_inner_gaussian_boundary_moment (e := e') (N := N)
    hr embL embS ζ hB ξ 0 hN hNC hrows hcols vI vL v (steps + 1)
  exact hraw.trans (congrArg (fun z : ℂ ↦
    (((Real.sqrt (2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) (0 + 1))) ^
      (steps + 2) : ℝ) : ℂ) * z) hcomp.2.2)

end AbelianGauge
