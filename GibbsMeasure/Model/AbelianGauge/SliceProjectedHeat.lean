/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceHeatOperator

/-!
# Positive square roots of projected slice heat

The twisted slice Gaussians have their continuous-functional-calculus square roots.
Real scalar structures are taken from the complex operator algebra so the CFC is the
native complex Hilbert-space calculus. Projection commutes with every integrable electric
operator. The normalized projected square root retains `r^(v/2)`, and the full-link
local-variance instance is computed without an assumed positivity result. The printed
mixed and variance traces remain owed in C10-MT.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain
open scoped InnerProductSpace

namespace AbelianGauge

/-- The adjoint electric translation reverses its Euclidean parameter. -/
theorem adjoint_sliceElectric
    {X ι K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Finite K] [Fintype S]
    {e : ι → X} {r : ℝ} {k : ℕ} (hr : 0 < r)
    (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι k → ℝ) (x : EuclideanSpace ℝ S) :
    ContinuousLinearMap.adjoint (sliceElectric e K hr L x) = sliceElectric e K hr L (-x) := by
  have he : realShift e r k (L (-x)) = -realShift e r k (L x) :=
    (congrArg (realShift e r k) (L.map_neg x)).trans ((realShift e r k).map_neg (L x))
  exact (adjoint_sliceTranslation (e := e) (I := K) hr _).trans
    (congrArg (fun y : Configuration e r k ↦ (sliceTranslation K hr y).val) he.symm)

/-- The CFC square root of a twisted slice Gaussian halves its matrix parameter. -/
theorem sqrt_twistedOp_sliceElectric_gaussianKernel
    {X ι K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Finite K]
    [Fintype S] [DecidableEq S] {e : ι → X} {r : ℝ} {k : ℕ}
    (hr : 0 < r) (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι k → ℝ)
    {B : Matrix S S ℝ} (hB : B.PosDef) (ξ : EuclideanSpace ℝ S) :
    let H := Lp ℂ 2 (sliceMeasure e r k K)
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let T : EuclideanSpace ℝ S → H →L[ℂ] H := sliceElectric e K hr L
    CFC.sqrt (Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel B 0 v.ofLp) T ξ) =
      Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel ((1 / 2 : ℝ) • B) 0 v.ofLp) T ξ := by
  intro H T
  have hs (x) : ContinuousLinearMap.adjoint (T x) = T (-x) := adjoint_sliceElectric hr L x
  have hhalf : ((1 / 2 : ℝ) • B).PosDef := hB.smul one_half_pos
  have hp := Lp.twistedOp_gaussianKernel_add
    (sliceElectric_add (e := e) (I := K) (L := L) hr)
    (norm_sliceElectric_le (e := e) (I := K) (L := L) hr)
    (stronglyMeasurable_inner_sliceElectric (e := e) (I := K) (L := L) hr)
    hhalf hhalf (0 : S → ℂ) 0 ξ
  simp only [← add_smul, add_halves, one_smul, add_zero] at hp
  apply CFC.sqrt_unique
  · simpa only [ContinuousLinearMap.mul_def] using hp.symm
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (Lp.isPositive_twistedOp_gaussianKernel
        (sliceElectric_add (e := e) (I := K) (L := L) hr)
        (norm_sliceElectric_le (e := e) (I := K) (L := L) hr)
        (stronglyMeasurable_inner_sliceElectric (e := e) (I := K) (L := L) hr)
        hs hhalf ξ)

/-- Slice translations commute with the actual gauge projection. -/
theorem sliceTranslation_comp_sliceGaugeProjection
    {X ι K : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K] [DecidableEq K]
    {e : ι → X} {r : ℝ} {k : ℕ} (hr : 0 < r)
    (ζ : K → CubicalCell X ι k → ℤ) (y : Configuration e r (k + 1)) :
    ((sliceTranslation K hr y).val : Lp ℂ 2 (sliceMeasure e r (k + 1) K) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) K)) ∘L sliceGaugeProjection e r k K hr ζ =
      sliceGaugeProjection e r k K hr ζ ∘L ((sliceTranslation K hr y).val :
        Lp ℂ 2 (sliceMeasure e r (k + 1) K) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e r (k + 1) K)) := by
  let τ (x : Configuration e r (k + 1)) : Lp ℂ 2 (sliceMeasure e r (k + 1) K) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) K) := (sliceTranslation K hr x).val
  let A := fun a : CubicalCell X ι k → ℝ ↦ Lp.fibreMatrix (μ :=
    (volume : Measure (Configuration e r (k + 1)))) (Matrix.diagonal fun i ↦
      (((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) * gaugeCharacter r (ζ i) a) ∘L
        τ (-realShift e r (k + 1) (coboundary e k a))
  have hA : ContinuousLinearMap.WeakIntegrable A
      (volume.restrict (Set.univ.pi fun _ : CubicalCell X ι k ↦ Set.Ico (0 : ℝ) r)) :=
    weakIntegrable_fibreMatrix_diagonal_sliceTranslation (e := e) (I := K) hr
      (measurable_neg_realShift_coboundary (e := e) hr)
      (fun i ↦ integrable_inv_mul_gaugeCharacter hr (ζ i))
  have hc (a : CubicalCell X ι k → ℝ) : τ y ∘L A a = A a ∘L τ y := by
    let g := -realShift e r (k + 1) (coboundary e k a)
    let M := Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e r (k + 1))))
      (Matrix.diagonal fun i ↦
        (((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) * gaugeCharacter r (ζ i) a)
    change τ y ∘L (M ∘L τ g) = (M ∘L τ g) ∘L τ y
    calc τ y ∘L (M ∘L τ g) = (τ y ∘L M) ∘L τ g :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (M ∘L τ y) ∘L τ g := congrArg (fun T ↦ T ∘L τ g)
          (sliceTranslation_comp_fibreMatrix hr y _)
      _ = M ∘L (τ y ∘L τ g) := ContinuousLinearMap.comp_assoc _ _ _
      _ = M ∘L τ (y + g) := congrArg (fun T ↦ M ∘L T) (sliceTranslation_comp hr y g)
      _ = M ∘L τ (g + y) := congrArg (fun z ↦ M ∘L τ z) (add_comm y g)
      _ = M ∘L (τ g ∘L τ y) :=
          congrArg (fun T ↦ M ∘L T) (sliceTranslation_comp hr g y).symm
      _ = (M ∘L τ g) ∘L τ y := (ContinuousLinearMap.comp_assoc _ _ _).symm
  change τ y ∘L ContinuousLinearMap.weakIntegral _ A =
    ContinuousLinearMap.weakIntegral _ A ∘L τ y
  rw [ContinuousLinearMap.comp_weakIntegral hA, ContinuousLinearMap.weakIntegral_comp hA]
  congr 1
  exact funext hc

/-- Every integrable twisted electric operator commutes with the actual gauge projection. -/
theorem twistedOp_sliceElectric_comp_sliceGaugeProjection
    {X ι K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K] [DecidableEq K]
    [Fintype S] {e : ι → X} {r : ℝ} {k : ℕ} (hr : 0 < r)
    (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ)
    (ζ : K → CubicalCell X ι k → ℤ)
    {h : EuclideanSpace ℝ S → ℂ} (hh : Integrable h) (ξ : EuclideanSpace ℝ S) :
    Lp.twistedOp volume h (sliceElectric e K hr L) ξ ∘L
        sliceGaugeProjection e r k K hr ζ =
      sliceGaugeProjection e r k K hr ζ ∘L
        Lp.twistedOp volume h (sliceElectric e K hr L) ξ :=
  Lp.twistedOp_comp_eq_comp_twistedOp hh
    (norm_sliceElectric_le hr) (stronglyMeasurable_inner_sliceElectric hr)
    (fun x ↦ sliceTranslation_comp_sliceGaugeProjection hr ζ
      (realShift e r (k + 1) (L x))) ξ

/-- A strictly positive electric Gaussian followed by the gauge projection is positive.
The character is arbitrary, and all configuration sectors are retained. -/
theorem isPositive_twistedOp_sliceElectric_comp_sliceGaugeProjection
    {X ι K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K] [DecidableEq K]
    [Fintype S] [DecidableEq S] {e : ι → X} {r : ℝ} {k : ℕ}
    (hr : 0 < r) (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ)
    {B : Matrix S S ℝ} (hB : B.PosDef) (ξ : EuclideanSpace ℝ S)
    (ζ : K → CubicalCell X ι k → ℤ) :
    (Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
      Matrix.gaussianKernel B 0 v.ofLp) (sliceElectric e K hr L) ξ ∘L
        sliceGaugeProjection e r k K hr ζ).IsPositive := by
  let G := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
    Matrix.gaussianKernel B 0 v.ofLp) (sliceElectric e K hr L) ξ
  let P := sliceGaugeProjection e r k K hr ζ
  have hG : G.IsPositive := Lp.isPositive_twistedOp_gaussianKernel
    (sliceElectric_add (e := e) (I := K) (L := L) hr)
    (norm_sliceElectric_le (e := e) (I := K) (L := L) hr)
    (stronglyMeasurable_inner_sliceElectric (e := e) (I := K) (L := L) hr)
    (adjoint_sliceElectric hr L) hB ξ
  have hGP : Commute G P := twistedOp_sliceElectric_comp_sliceGaugeProjection hr L ζ
    (EuclideanSpace.integrable_gaussianKernel hB (0 : S → ℂ)) ξ
  have heq : P ∘L G ∘L ContinuousLinearMap.adjoint P = G ∘L P := by
    change P * G * ContinuousLinearMap.adjoint P = G * P
    have hstar : ContinuousLinearMap.adjoint P = P := adjoint_sliceGaugeProjection hr ζ
    have hP : P * P = P := isIdempotentElem_sliceGaugeProjection hr ζ
    exact (congrArg (fun A ↦ P * G * A) hstar).trans
      ((congrArg (fun A ↦ A * P) hGP.eq.symm).trans
        ((mul_assoc G P P).trans (congrArg (fun A ↦ G * A) hP)))
  exact heq ▸ hG.conj_adjoint P

open scoped ComplexOrder in
/-- The normalized projected Gaussian has its genuine CFC square root. The gauge
volume is `r^v`, and the square root retains `r^(v/2)` and the actual gauge projection. -/
theorem sqrt_normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection
    {X ι K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K] [DecidableEq K]
    [Fintype S] [DecidableEq S] {e : ι → X} {r : ℝ} {k : ℕ}
    (hr : 0 < r) (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ)
    {B : Matrix S S ℝ} (hB : B.PosDef) (ξ : EuclideanSpace ℝ S)
    (ζ : K → CubicalCell X ι k → ℤ) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) K))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let T : EuclideanSpace ℝ S → H →L[ℂ] H := sliceElectric e K hr L
    let P : H →L[ℂ] H := sliceGaugeProjection e r k K hr ζ
    CFC.sqrt (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) •
      (Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
        Matrix.gaussianKernel B 0 v.ofLp) T ξ ∘L P)) =
      ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ) •
        (Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
          Matrix.gaussianKernel ((1 / 2 : ℝ) • B) 0 v.ofLp) T ξ ∘L P) := by
  intro H T P
  let U := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
    Matrix.gaussianKernel ((1 / 2 : ℝ) • B) 0 v.ofLp) T ξ
  let G := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S ↦
    Matrix.gaussianKernel B 0 v.ofLp) T ξ
  let d : ℝ := r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2)
  have hd : d * d = r ^ Fintype.card (CubicalCell X ι k) := by
    dsimp [d]
    rw [← Real.rpow_add hr, add_halves, Real.rpow_natCast]
  have hd₀ : (0 : ℂ) ≤ (d : ℂ) := by
    exact_mod_cast Real.rpow_nonneg hr.le ((Fintype.card (CubicalCell X ι k) : ℝ) / 2)
  have hs (x) : ContinuousLinearMap.adjoint (T x) = T (-x) := adjoint_sliceElectric hr L x
  have hhalf : ((1 / 2 : ℝ) • B).PosDef := hB.smul one_half_pos
  have hU : U * U = G := by
    have hp := Lp.twistedOp_gaussianKernel_add
      (sliceElectric_add (e := e) (I := K) (L := L) hr)
      (norm_sliceElectric_le (e := e) (I := K) (L := L) hr)
      (stronglyMeasurable_inner_sliceElectric (e := e) (I := K) (L := L) hr)
      hhalf hhalf (0 : S → ℂ) 0 ξ
    simpa only [← add_smul, add_halves, one_smul, add_zero,
      ContinuousLinearMap.mul_def] using hp.symm
  have hUP : Commute U P := twistedOp_sliceElectric_comp_sliceGaugeProjection hr L ζ
    (EuclideanSpace.integrable_gaussianKernel hhalf (0 : S → ℂ)) ξ
  have hP : P * P = P := isIdempotentElem_sliceGaugeProjection hr ζ
  have hU₀ : 0 ≤ U := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (Lp.isPositive_twistedOp_gaussianKernel
      (sliceElectric_add (e := e) (I := K) (L := L) hr)
      (norm_sliceElectric_le (e := e) (I := K) (L := L) hr)
      (stronglyMeasurable_inner_sliceElectric (e := e) (I := K) (L := L) hr) hs hhalf ξ)
  have hUP₀ : (U * P).IsPositive := by
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp hU₀).conj_adjoint P
    have hstar : ContinuousLinearMap.adjoint P = P := adjoint_sliceGaugeProjection hr ζ
    have heq : P ∘L U ∘L ContinuousLinearMap.adjoint P = U * P := by
      change P * U * ContinuousLinearMap.adjoint P = U * P
      exact (congrArg (fun A ↦ P * U * A) hstar).trans
        ((congrArg (fun A ↦ A * P) hUP.eq.symm).trans
          ((mul_assoc U P P).trans (congrArg (fun A ↦ U * A) hP)))
    exact heq ▸ hp
  apply CFC.sqrt_unique
  · change ((d : ℂ) • (U * P)) * ((d : ℂ) • (U * P)) = _
    rw [smul_mul_smul_comm]
    have hmul : (U * P) * (U * P) = (U * U) * (P * P) := by
      calc (U * P) * (U * P) = U * (P * U) * P := by simp only [mul_assoc]
        _ = U * (U * P) * P := congrArg (fun A ↦ U * A * P) hUP.eq.symm
        _ = (U * U) * (P * P) := by simp only [mul_assoc]
    have hdd : (d : ℂ) * (d : ℂ) =
        ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) :=
      (Complex.ofReal_mul d d).symm.trans (congrArg Complex.ofReal hd)
    exact congrArg₂ (fun c Q ↦ c • Q) hdd (hmul.trans (congrArg₂ (· * ·) hU hP))
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (hUP₀.smul_of_nonneg hd₀)

open scoped Classical in
/-- The full-link local-variance square root has the source variances: one quarter on
`S` and one half off `S` before taking the root, one eighth and one quarter afterwards.
The electric character, gauge projection and `r^(v/2)` are retained. -/
theorem sqrt_local_variance_sliceElectric_comp_sliceGaugeProjection
    {X ι K : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K] [DecidableEq K]
    {e : ι → X} {r : ℝ} {k : ℕ}
    (hr : 0 < r) (S : Finset (CubicalCell X ι (k + 1)))
    (β : CubicalCell X ι (k + 1) → ℝ)
    (ζ : K → CubicalCell X ι k → ℤ) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) K))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let Q : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ :=
      Matrix.diagonal fun b ↦ if b ∈ S then 1 / 4 else 1 / 2
    let Q' : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ :=
      Matrix.diagonal fun b ↦ if b ∈ S then 1 / 8 else 1 / 4
    let L := (WithLp.linearEquiv 2 ℝ (CubicalCell X ι (k + 1) → ℝ)).toLinearMap
    let T : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) → H →L[ℂ] H :=
      sliceElectric e K hr L
    let ξ := -(2 * Real.pi)⁻¹ • WithLp.toLp 2 β
    let P : H →L[ℂ] H := sliceGaugeProjection e r k K hr ζ
    CFC.sqrt (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) •
      (Lp.twistedOp volume (fun v : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
        Matrix.gaussianKernel Q 0 v.ofLp) T ξ ∘L P)) =
      ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ) •
        (Lp.twistedOp volume (fun v : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
          Matrix.gaussianKernel Q' 0 v.ofLp) T ξ ∘L P) := by
  classical
  intro H Q Q' L T ξ P
  have hQ : Q.PosDef := Matrix.posDef_diagonal_iff.2 fun b ↦ by
    split_ifs <;> norm_num
  have hhalf : (1 / 2 : ℝ) • Q = Q' := by
    ext b c
    simp only [Q, Q', Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have key := sqrt_normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection
    (e := e) hr L hQ ξ ζ
  simpa only [hhalf] using key

end AbelianGauge
