/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryCompression
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianHilbertSchmidt

/-!
# Normalized projected Gaussian roots on slice fibres

The existing CFC square root, with its gauge-volume normalization, is named once
so that boundary restriction and trace arguments need not elaborate its construction
at every occurrence. No positivity or support conclusion is stored in the data.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ContinuousLinearMap RandomField
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

variable {X ι I : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
  {e : ι → X} {r : ℝ} {k : ℕ} [DecidableEq (CubicalCell X ι (k + 1))]

/-- The native CFC root of full-link Gaussian heat projected to the charged slice.
The normalization inside the square root is `r^card(cells_k)`. -/
def sliceGaussianRoot (hr : 0 < r)
    (B : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ)
    (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I) := by
  let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  let L := (WithLp.linearEquiv 2 ℝ (CubicalCell X ι (k + 1) → ℝ)).toLinearMap
  let G := Lp.twistedOp volume
    (fun z : EuclideanSpace ℝ (CubicalCell X ι (k + 1)) ↦
      Matrix.gaussianKernel B 0 z.ofLp) (sliceElectric e I hr L) ξ
  exact CFC.sqrt (((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ) •
    (G ∘L sliceGaugeProjection e r k I hr ζ))

/-- Gaussian roots restrict along every inclusion of finite charged fibres. -/
theorem sliceGaussianRoot_comp_fibreEmbedding
    {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype J] [DecidableEq J] (hr : 0 < r) (emb : J ↪ I)
    {B : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ}
    (hB : B.PosDef) (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) :
    sliceGaussianRoot (e := e) hr B ξ ζ ∘L Lp.fibreEmbedding emb =
      Lp.fibreEmbedding emb ∘L sliceGaussianRoot (e := e) hr B ξ (ζ ∘ emb) := by
  exact sqrt_normalized_sliceHeat_comp_fibreEmbedding hr emb
    (WithLp.linearEquiv 2 ℝ (CubicalCell X ι (k + 1) → ℝ)).toLinearMap hB ξ ζ

/-- A positive full-link Gaussian root regularizes every bounded rectangular
magnetic multiplier on the original quotient measure, on every charge sector. -/
theorem tsum_enorm_sliceGaussianRoot_comp_sliceMagneticOp_sq_ne_top
    {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J]
    (hr : 0 < r)
    {B : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ}
    (hB : B.PosDef) (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (ζ : I → CubicalCell X ι k → ℤ) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) {κ : Type*}
    (v : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J))) :
    ∑' i, ‖(sliceGaussianRoot hr B ξ ζ ∘L sliceMagneticOp hr b hN hNC) (v i)‖ₑ ^ 2 ≠ ∞ := by
  exact tsum_enorm_sqrt_gaussian_sliceMagneticOp_sq_ne_top hr hB ξ ζ b hN hNC v

end AbelianGauge
