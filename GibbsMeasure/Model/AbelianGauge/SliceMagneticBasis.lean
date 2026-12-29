/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ProdCount.Composition

/-!
# Magnetic multipliers under boundary basis changes

The existing magnetic multiplier transports by constant occupation phases. Its adjoint
and the background translation give the same conversion on both sides of a slice.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell ExteriorAlgebra

namespace AbelianGauge

variable {X ι K J : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [Fintype K] [DecidableEq K] [Fintype J]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  {e : ι → X} {r : ℝ} {k : ℕ}

omit [DecidableEq K] in
/-- The separately named conjugate magnetic multiplier is the Hilbert adjoint. -/
theorem adjoint_sliceMagneticOp (hr : 0 < r)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix (Finset K) J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    ContinuousLinearMap.adjoint (sliceMagneticOp hr b hN hNC) =
      sliceMagneticOpStar hr b hN hNC := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  exact Lp.adjoint_fibreMatrixMul _ _

/-- Unitary occupation phases construct a measurable amplitude with the same entry bound,
and transport its magnetic multiplier by the corresponding constant fibre operator. -/
theorem exists_sliceMagneticOp_fockWeight_mul (hr : 0 < r)
    {N : Configuration e r (k + 1) → Matrix (Finset K) J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (d : K → ℂ) (hd : ∀ m, d m ∈ unitary ℂ) :
    let N' := fun c ↦ fockWeight d * N c
    ∃ (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤ C),
      ∀ b : CubicalCell X ι (k + 1 + 1) → ℝ,
        sliceMagneticOp hr b hN' hNC' =
          Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e r (k + 1))))
            (fockWeight d) ∘L sliceMagneticOp hr b hN hNC := by
  intro N'
  have hN' (i j) : Measurable fun c ↦ N' c i j := by
    simp only [N', fockWeight, Matrix.diagonal_mul]
    exact (hN i j).const_mul _
  have hNC' (c i j) : ‖N' c i j‖ ≤ C := by
    have hprod : ‖∏ m ∈ i, d m‖ = 1 := by
      rw [norm_prod]
      simp only [CStarRing.norm_of_mem_unitary (hd _), Finset.prod_const_one]
    simpa only [N', fockWeight, Matrix.diagonal_mul, norm_mul, hprod, one_mul] using hNC c i j
  refine ⟨hN', hNC', fun b ↦ ?_⟩
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  let μ := (volume : Measure (Configuration e r (k + 1)))
  let w := fun c ↦ Matrix.of (magneticWeight e r k b N c)
  have hw := memLp_top_magneticWeight b hN hNC
  have hfield : (fun c ↦ Matrix.of (magneticWeight e r k b N' c)) =
      fun c ↦ fockWeight d * w c := by
    funext c
    ext i j
    simp only [magneticWeight, N', w, Matrix.of_apply, fockWeight, Matrix.diagonal_mul]
    ring
  have hcomp := Lp.fibreMatrixMul_mul (μ := μ) (fun _ ↦ fockWeight d) w
    (fun i j ↦ memLp_top_const _) hw
  rw [Lp.fibreMatrixMul_const] at hcomp
  change Lp.fibreMatrixMul μ _ _ = _
  refine (Lp.fibreMatrixMul_congr _ _ _ _ fun i j ↦ ae_of_all _ fun c ↦ ?_).trans hcomp
  exact congrArg (fun m ↦ m i j) (congrFun hfield c)

/-- The same crossing basis change transports both actual magnetic factors around any
slice operator. The spatial background translation is retained for every flux sector. -/
theorem exists_sliceInsertionSandwich_conj_fockWeight (hr : 0 < r)
    {N : Configuration e r (k + 1) → Matrix (Finset K) J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (d : K → ℂ) (hd : ∀ m, d m ∈ unitary ℂ) :
    let N' := fun c ↦ (fockWeight d)ᴴ * N c
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
    let D : H →L[ℂ] H := Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e r (k + 1)))) (fockWeight d)
    ∃ (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤ C),
      ∀ (b b' : CubicalCell X ι (k + 1 + 1) → ℝ)
        (η : Configuration e r (k + 1)) (T : H →L[ℂ] H),
        sliceInsertionSandwich hr b b' hN hNC η (D * T * star D) =
          sliceInsertionSandwich hr b b' hN' hNC' η T := by
  intro N' H D
  have hex := exists_sliceMagneticOp_fockWeight_mul hr hN hNC
    (star d) (fun m ↦ Unitary.star_mem (hd m))
  dsimp only at hex
  rw [← conjTranspose_fockWeight] at hex
  obtain ⟨hN', hNC', hMag⟩ := hex
  have hstar : star D = Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e r (k + 1)))) (fockWeight d)ᴴ :=
    Lp.adjoint_fibreMatrix (fockWeight d)
  refine ⟨hN', hNC', fun b b' η T ↦ ?_⟩
  have hm (b) : sliceMagneticOp hr b hN' hNC' = star D ∘L
      sliceMagneticOp hr b hN hNC := by
    exact (hMag b).trans (congrArg (fun A ↦ A ∘L sliceMagneticOp hr b hN hNC) hstar.symm)
  have hms (b) : sliceMagneticOpStar hr b hN' hNC' =
      sliceMagneticOpStar hr b hN hNC ∘L D := by
    let Hout := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) J))
    exact (adjoint_sliceMagneticOp hr b hN' hNC').symm.trans
      ((congrArg (fun A : Hout →L[ℂ] H ↦ ContinuousLinearMap.adjoint A) (hm b)).trans
        ((ContinuousLinearMap.adjoint_comp _ _).trans
          (congrArg₂ (fun A B ↦ A ∘L B)
            (adjoint_sliceMagneticOp hr b hN hNC) (ContinuousLinearMap.adjoint_adjoint D))))
  have ht (y : Configuration e r (k + 1)) :
      (sliceTranslation (Finset K) hr y).val ∘L D =
        D ∘L (sliceTranslation (Finset K) hr y).val :=
    sliceTranslation_comp_fibreMatrix hr y (fockWeight d)
  have hts (y : Configuration e r (k + 1)) :
      star D ∘L (sliceTranslation (Finset K) hr y).val =
        (sliceTranslation (Finset K) hr y).val ∘L star D := by
    let τ : H →L[ℂ] H := (sliceTranslation (Finset K) hr y).val
    exact (congrArg (fun A : H →L[ℂ] H ↦ A ∘L τ) hstar).trans
      ((sliceTranslation_comp_fibreMatrix hr y (fockWeight d)ᴴ).symm.trans
        (congrArg (fun A : H →L[ℂ] H ↦ τ ∘L A) hstar.symm))
  let Hout := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) J))
  have halg (A B U V : H →L[ℂ] H) (M : Hout →L[ℂ] H) (M' : H →L[ℂ] Hout)
      (hUA : U ∘L A = A ∘L U) (hBV : B ∘L V = V ∘L B) :
      M' ∘L (U ∘L (A ∘L T ∘L B) ∘L V) ∘L M =
        (M' ∘L A) ∘L (U ∘L T ∘L V) ∘L (B ∘L M) := by
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc U A, hUA]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc B V, hBV]
    simp only [ContinuousLinearMap.comp_assoc]
  have ha := halg D (star D) (sliceTranslation (Finset K) hr η).val
    (sliceTranslation (Finset K) hr (-η)).val
    (sliceMagneticOp hr b hN hNC) (sliceMagneticOpStar hr b' hN hNC) (ht η) (hts (-η))
  have hb := congrArg₂ (fun (A : H →L[ℂ] Hout) (B : Hout →L[ℂ] H) ↦
      A ∘L ((sliceTranslation (Finset K) hr η).val ∘L T ∘L
        (sliceTranslation (Finset K) hr (-η)).val) ∘L B) (hms b') (hm b)
  exact ha.trans hb.symm

end AbelianGauge
