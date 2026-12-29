/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryInsertion

/-!
# Square roots on included slice fibres

The native positive square root of the normalized projected electric Gaussian
intertwines zero extension of finite slice fibres. Both quotient measures, electric
twists and gauge-volume factors are retained. These compression ingredients are used by
`integral_mixedTrace_pauli_boundary` in `SliceMixedTraceBoundary` to prove the source
mixed trace. The source variance identity is `integral_varianceTrace_pauli_boundary`
in `SliceVarianceTracePauli`; the final coordinate estimate and P5 remain separate obligations.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain Matrix AffineSignedPerm
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- The CFC square root of normalized projected slice heat restricts to the same
Gaussian and restricted occupation charges, retaining the factor `r^(v/2)`. -/
theorem sqrt_normalized_sliceHeat_comp_fibreEmbedding
    {X ι I J S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [DecidableEq J]
    [Fintype S] [DecidableEq S] {e : ι → X} {r : ℝ} {k : ℕ}
    (hr : 0 < r) (emb : J ↪ I)
    (L : EuclideanSpace ℝ S →ₗ[ℝ] CubicalCell X ι (k + 1) → ℝ)
    {B : Matrix S S ℝ} (hB : B.PosDef) (ξ : EuclideanSpace ℝ S)
    (ζ : I → CubicalCell X ι k → ℤ) :
    let HI := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    let HJ := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) J))
    letI : Algebra ℝ (HI →L[ℂ] HI) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (HI →L[ℂ] HI) :=
      (Algebra.restrictScalars ℝ ℂ (HI →L[ℂ] HI)).toModule
    letI : IsScalarTower ℝ (HI →L[ℂ] HI) (HI →L[ℂ] HI) :=
      IsScalarTower.right (R := ℝ) (A := (HI →L[ℂ] HI))
    letI : SMulCommClass ℝ (HI →L[ℂ] HI) (HI →L[ℂ] HI) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (HI →L[ℂ] HI)) (M := (HI →L[ℂ] HI))
    letI : Algebra ℝ (HJ →L[ℂ] HJ) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (HJ →L[ℂ] HJ) :=
      (Algebra.restrictScalars ℝ ℂ (HJ →L[ℂ] HJ)).toModule
    letI : IsScalarTower ℝ (HJ →L[ℂ] HJ) (HJ →L[ℂ] HJ) :=
      IsScalarTower.right (R := ℝ) (A := (HJ →L[ℂ] HJ))
    letI : SMulCommClass ℝ (HJ →L[ℂ] HJ) (HJ →L[ℂ] HJ) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (HJ →L[ℂ] HJ)) (M := (HJ →L[ℂ] HJ))
    let H := fun v : EuclideanSpace ℝ S ↦ Matrix.gaussianKernel B 0 v.ofLp
    let GI := Lp.twistedOp volume H (sliceElectric e I hr L) ξ
    let GJ := Lp.twistedOp volume H (sliceElectric e J hr L) ξ
    let PI := sliceGaugeProjection e r k I hr ζ
    let PJ := sliceGaugeProjection e r k J hr (ζ ∘ emb)
    let a : ℂ := ((r ^ Fintype.card (CubicalCell X ι k) : ℝ) : ℂ)
    CFC.sqrt (a • (GI ∘L PI)) ∘L Lp.fibreEmbedding emb =
      Lp.fibreEmbedding emb ∘L CFC.sqrt (a • (GJ ∘L PJ)) := by
  intro HI HJ H GI GJ PI PJ a
  let : Algebra ℝ (HI →L[ℂ] HI) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (HI →L[ℂ] HI) :=
    (Algebra.restrictScalars ℝ ℂ (HI →L[ℂ] HI)).toModule
  let : IsScalarTower ℝ (HI →L[ℂ] HI) (HI →L[ℂ] HI) :=
    IsScalarTower.right (R := ℝ) (A := (HI →L[ℂ] HI))
  let : SMulCommClass ℝ (HI →L[ℂ] HI) (HI →L[ℂ] HI) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (HI →L[ℂ] HI)) (M := (HI →L[ℂ] HI))
  let : Algebra ℝ (HJ →L[ℂ] HJ) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (HJ →L[ℂ] HJ) :=
    (Algebra.restrictScalars ℝ ℂ (HJ →L[ℂ] HJ)).toModule
  let : IsScalarTower ℝ (HJ →L[ℂ] HJ) (HJ →L[ℂ] HJ) :=
    IsScalarTower.right (R := ℝ) (A := (HJ →L[ℂ] HJ))
  let : SMulCommClass ℝ (HJ →L[ℂ] HJ) (HJ →L[ℂ] HJ) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (HJ →L[ℂ] HJ)) (M := (HJ →L[ℂ] HJ))
  let inc : HJ →L[ℂ] HI := Lp.fibreEmbedding (𝕜 := ℂ)
    (μ := (volume : Measure (Configuration e r (k + 1)))) emb
  let h := fun v : EuclideanSpace ℝ S ↦
    Matrix.gaussianKernel ((1 / 2 : ℝ) • B) 0 v.ofLp
  let b : ℂ := ((r ^ ((Fintype.card (CubicalCell X ι k) : ℝ) / 2) : ℝ) : ℂ)
  let UI := Lp.twistedOp volume h (sliceElectric e I hr L) ξ
  let UJ := Lp.twistedOp volume h (sliceElectric e J hr L) ξ
  have hI : CFC.sqrt (a • (GI ∘L PI)) = b • (UI ∘L PI) :=
    sqrt_normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection hr L hB ξ ζ
  have hJ : CFC.sqrt (a • (GJ ∘L PJ)) = b • (UJ ∘L PJ) :=
    sqrt_normalized_twistedOp_sliceElectric_comp_sliceGaugeProjection hr L hB ξ (ζ ∘ emb)
  have hhalf : ((1 / 2 : ℝ) • B).PosDef := hB.smul one_half_pos
  have hc : (b • (UI ∘L PI)) ∘L inc =
      inc ∘L (b • (UJ ∘L PJ)) := by
    ext g : 1
    change b • UI (PI (inc g)) =
      inc (b • UJ (PJ g))
    have hp := DFunLike.congr_fun (sliceGaugeProjection_comp_fibreEmbedding hr emb ζ) g
    have hg := DFunLike.congr_fun (twistedOp_sliceElectric_comp_fibreEmbedding hr emb L
      (EuclideanSpace.integrable_gaussianKernel hhalf (0 : S → ℂ)) ξ) (PJ g)
    exact (congrArg (fun z ↦ b • UI z) hp).trans
      ((congrArg (b • ·) hg).trans ((inc).map_smul b _).symm)
  ext g : 1
  exact (DFunLike.congr_fun hI (inc g)).trans
    ((DFunLike.congr_fun hc g).trans
      (congrArg inc (DFunLike.congr_fun hJ g).symm))

open scoped Classical in
/-- The CFC square root of the source local-variance operator restricts to the native
link-crossing slice space. The mask, electric character, slab charges and `r^v` agree.
The strictly positive covariance is constructed for every mask, including the empty mask. -/
theorem sqrt_slab_sliceHeat_comp_boundary
    {Y spin : Type*} [AddCommGroup Y] [Fintype Y] [Fintype spin] {n : ℕ}
    (e : Fin n → Y) {r : ℝ} (hr : 0 < r)
    (S : Finset (CubicalCell Y (Fin n) (0 + 1)))
    (β : CubicalCell Y (Fin n) (0 + 1) → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSpace (Finset {z : SlabIndex spin n Y ×ₗ Fin 2 //
      (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0})]
    [MeasurableSingletonClass (Finset {z : SlabIndex spin n Y ×ₗ Fin 2 //
      (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0})] :
    let K := SlabIndex spin n Y ×ₗ Fin 2
    let P := fun z : K ↦ (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0
    let I := Finset K
    let J := Finset {z // P z}
    let HI := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) I))
    let HJ := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) J))
    letI : Algebra ℝ (HI →L[ℂ] HI) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (HI →L[ℂ] HI) :=
      (Algebra.restrictScalars ℝ ℂ (HI →L[ℂ] HI)).toModule
    letI : IsScalarTower ℝ (HI →L[ℂ] HI) (HI →L[ℂ] HI) :=
      IsScalarTower.right (R := ℝ) (A := (HI →L[ℂ] HI))
    letI : SMulCommClass ℝ (HI →L[ℂ] HI) (HI →L[ℂ] HI) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (HI →L[ℂ] HI)) (M := (HI →L[ℂ] HI))
    letI : Algebra ℝ (HJ →L[ℂ] HJ) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (HJ →L[ℂ] HJ) :=
      (Algebra.restrictScalars ℝ ℂ (HJ →L[ℂ] HJ)).toModule
    letI : IsScalarTower ℝ (HJ →L[ℂ] HJ) (HJ →L[ℂ] HJ) :=
      IsScalarTower.right (R := ℝ) (A := (HJ →L[ℂ] HJ))
    letI : SMulCommClass ℝ (HJ →L[ℂ] HJ) (HJ →L[ℂ] HJ) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (HJ →L[ℂ] HJ)) (M := (HJ →L[ℂ] HJ))
    let inc := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin (n + 1))
    let L := (WithLp.linearEquiv 2 ℝ (CubicalCell Y (Fin n) (0 + 1) → ℝ)).toLinearMap
    let B : Matrix (CubicalCell Y (Fin n) (0 + 1)) (CubicalCell Y (Fin n) (0 + 1)) ℝ :=
      Matrix.diagonal fun b ↦ if b ∈ S then 1 / 4 else 1 / 2
    let ξ := -(2 * Real.pi)⁻¹ • WithLp.toLp 2 β
    let H := fun v : EuclideanSpace ℝ (CubicalCell Y (Fin n) (0 + 1)) ↦
      Matrix.gaussianKernel B 0 v.ofLp
    let GI := Lp.twistedOp volume H (sliceElectric e I hr L) ξ
    let GJ := Lp.twistedOp volume H (sliceElectric e J hr L) ξ
    let PI := sliceGaugeProjection e r 0 I hr (slabCharge spin)
    let PJ := sliceGaugeProjection e r 0 J hr (slabCharge spin ∘ inc)
    let a : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ)
    CFC.sqrt (a • (GI ∘L PI)) ∘L Lp.fibreEmbedding inc =
      Lp.fibreEmbedding inc ∘L CFC.sqrt (a • (GJ ∘L PJ)) := by
  intro K P I J HI HJ inc L B ξ H GI GJ PI PJ a
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.2 fun b ↦ by
    split_ifs <;> norm_num
  exact sqrt_normalized_sliceHeat_comp_fibreEmbedding (I := I) (J := J)
    (e := e) (k := 0) hr inc L hB ξ (slabCharge spin)

end AbelianGauge
