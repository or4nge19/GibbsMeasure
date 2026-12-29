/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceGaussianRoot

/-!
# Cyclic traces on included slice fibres

Gaussian transfer maps on the original quotient measure are Hilbert–Schmidt on
rectangular boundary fibres. Their ordered cyclic words have the same trace as
their extensions by zero. The local insertion restriction is a separate input to
the general finite-fibre reduction below.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ContinuousLinearMap RandomField
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-- Reduction of Gaussian cyclic trace compression to the support of the magnetic
matrix and restriction of the bounded insertions. The Hilbert–Schmidt hypotheses
are proved from the full-link Gaussian; no such premise is imposed on the magnetic
multiplier. This is not a source statement. -/
theorem tsum_inner_gaussian_boundary_cycle
    {X ι I J K : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [DecidableEq J]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K]
    {e : ι → X} {r : ℝ} {k n : ℕ} [DecidableEq (CubicalCell X ι (k + 1))]
    (hr : 0 < r) (embL : J ↪ I) (embS : K ↪ I)
    (ζ : I → CubicalCell X ι k → ℤ)
    (B : Fin (n + 2) → Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ)
    (hB : ∀ j, (B j).PosDef)
    (ξ : Fin (n + 2) → EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I I ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (hrows : ∀ c i j, i ∉ Set.range embL → N c i j = 0)
    (hcols : ∀ c i j, j ∉ Set.range embS → N c i j = 0)
    (β : Fin (n + 2) → CubicalCell X ι (k + 1 + 1) →₀ ℝ)
    (A : Fin (n + 2) → Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    (a : Fin (n + 2) → Lp ℂ 2 (sliceMeasure e r (k + 1) J) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r (k + 1) J))
    (hA : ∀ j, A j ∘L Lp.fibreEmbedding embL = Lp.fibreEmbedding embL ∘L a j)
    {η θ ν : Type*}
    (vI : HilbertBasis η ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) I)))
    (vL : HilbertBasis θ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J)))
    (vS : HilbertBasis ν ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) K))) :
    let HI := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    let HL := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) J))
    let HS := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) K))
    let rootAll : Fin (n + 2) → HI →L[ℂ] HI := fun j ↦
      sliceGaussianRoot hr (B j) (ξ j) ζ
    let rootLink : Fin (n + 2) → HL →L[ℂ] HL := fun j ↦
      sliceGaussianRoot hr (B j) (ξ j) (ζ ∘ embL)
    let MI : HI →L[ℂ] HI := sliceMagneticOp hr b hN hNC
    let ML : HS →L[ℂ] HL := sliceMagneticOp hr b
      (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j))
    let UI := fun j : Fin (n + 2) ↦ Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) I)
      (fun p ↦ char (β j) (fieldStrength e r (k + 1) p.1))
      (memLp_top_char_fieldStrength (β j) _)
    let US := fun j : Fin (n + 2) ↦ Lp.mulOfMemLpTop 2 (sliceMeasure e r (k + 1) K)
      (fun p ↦ char (β j) (fieldStrength e r (k + 1) p.1))
      (memLp_top_char_fieldStrength (β j) _)
    let WI : Fin (n + 2) → HI →L[ℂ] HI := fun j ↦
      rootAll j ∘L A j ∘L rootAll j ∘L MI ∘L UI j ∘L adjoint MI
    let WL : Fin (n + 2) → HL →L[ℂ] HL := fun j ↦
      rootLink j ∘L a j ∘L rootLink j ∘L ML ∘L US j ∘L adjoint ML
    (∀ j, ∑' i, ‖(rootLink j ∘L ML) (vS i)‖ₑ ^ 2 ≠ ∞) ∧
      (∀ j, ∑' i, ‖WL j (vL i)‖ₑ ^ 2 ≠ ∞) ∧
      (∑' i, ⟪vI i, (List.ofFn WI).prod (vI i)⟫_ℂ) =
        ∑' i, ⟪vL i, (List.ofFn WL).prod (vL i)⟫_ℂ := by
  intro HI HL HS rootAll rootLink MI ML UI US WI WL
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  let jl : HL →L[ℂ] HI := Lp.fibreEmbedding embL
  let js : HS →L[ℂ] HI := Lp.fibreEmbedding embS
  let isom : HL →ₗᵢ[ℂ] HI :=
    { toLinearMap := jl.toLinearMap, norm_map' := Lp.norm_fibreEmbedding embL }
  have hM : MI = jl ∘L ML ∘L adjoint js :=
    (fibreEmbedding_comp_sliceMagneticOp_comp_adjoint hr embL embS b hN hNC hrows hcols).symm
  have hR (j) : rootAll j ∘L jl = jl ∘L rootLink j :=
    sliceGaussianRoot_comp_fibreEmbedding hr embL (hB j) (ξ j) ζ
  have hU (j) : UI j ∘L js = js ∘L US j :=
    mul_char_fieldStrength_comp_fibreEmbedding hr embS (β j)
  have hT (j) : ∑' i, ‖(rootLink j ∘L ML) (vS i)‖ₑ ^ 2 ≠ ∞ :=
    tsum_enorm_sliceGaussianRoot_comp_sliceMagneticOp_sq_ne_top hr (hB j) (ξ j)
      (ζ ∘ embL) b
      (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j)) vS
  have hW (j) : ∑' i, ‖WL j (vL i)‖ₑ ^ 2 ≠ ∞ := by
    have ht : ∑' i, ‖((rootLink j ∘L a j) ∘L (rootLink j ∘L ML)) (vS i)‖ₑ ^ 2 ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (hT j))
        (tsum_enorm_comp_apply_sq_le (rootLink j ∘L a j) (rootLink j ∘L ML) vS)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ht)
      (tsum_enorm_apply_comp_sq_le ((rootLink j ∘L a j) ∘L (rootLink j ∘L ML))
        (US j ∘L adjoint ML) vL vS)
  let isomS : HS →ₗᵢ[ℂ] HI :=
    { toLinearMap := js.toLinearMap, norm_map' := Lp.norm_fibreEmbedding embS }
  have hword (j) : WI j = jl ∘L WL j ∘L adjoint jl :=
    sandwich_comp_of_isometry_intertwine isom isomS (rootAll j) (A j) (UI j) MI
      (rootLink j) (a j) (US j) ML hM (hR j) (hA j) (hU j)
  refine ⟨hT, hW, ?_⟩
  have hw : (List.ofFn WI) = List.ofFn fun j ↦ jl ∘L WL j ∘L adjoint jl :=
    congrArg List.ofFn (funext hword)
  exact (congrArg (fun word : List (HI →L[ℂ] HI) ↦
    ∑' i, ⟪vI i, word.prod (vI i)⟫_ℂ) hw).trans
      (tsum_inner_list_ofFn_prod_isometry_comp_adjoint vL vI isom WL (hW 0) (hW 1))

/-- A supported magnetic matrix gives rectangular Gaussian transfers whose every
positive Gram moment has unchanged trace on the included boundary fibres. This is
an analytic compression lemma; the slab support and source integral are separate. -/
theorem tsum_inner_gaussian_boundary_moment
    {X ι I J K : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] [DecidableEq I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [DecidableEq J]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K]
    {e : ι → X} {r : ℝ} {k : ℕ} [DecidableEq (CubicalCell X ι (k + 1))]
    (hr : 0 < r) (embL : J ↪ I) (embS : K ↪ I)
    (ζ : I → CubicalCell X ι k → ℤ)
    {B : Matrix (CubicalCell X ι (k + 1)) (CubicalCell X ι (k + 1)) ℝ}
    (hB : B.PosDef) (ξ : EuclideanSpace ℝ (CubicalCell X ι (k + 1)))
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I I ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (hrows : ∀ c i j, i ∉ Set.range embL → N c i j = 0)
    (hcols : ∀ c i j, j ∉ Set.range embS → N c i j = 0)
    {η θ ν : Type*}
    (vI : HilbertBasis η ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) I)))
    (vL : HilbertBasis θ ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) J)))
    (vS : HilbertBasis ν ℂ (Lp ℂ 2 (sliceMeasure e r (k + 1) K))) (n : ℕ) :
    let HI := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) I))
    let HL := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) J))
    let HS := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) K))
    let TI : HI →L[ℂ] HI :=
      sliceGaussianRoot hr B ξ ζ ∘L sliceMagneticOp hr b hN hNC
    let TL : HS →L[ℂ] HL :=
      sliceGaussianRoot hr B ξ (ζ ∘ embL) ∘L sliceMagneticOp hr b
        (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j))
    (∑' i, ‖TL (vS i)‖ₑ ^ 2 ≠ ∞) ∧
      TI = Lp.fibreEmbedding embL ∘L TL ∘L adjoint (Lp.fibreEmbedding embS) ∧
      (∑' i, ⟪vI i, ((adjoint TI ∘L TI) ^ (n + 1)) (vI i)⟫_ℂ) =
        ∑' i, ⟪vS i, ((adjoint TL ∘L TL) ^ (n + 1)) (vS i)⟫_ℂ := by
  intro HI HL HS TI TL
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  let jl : HL →L[ℂ] HI := Lp.fibreEmbedding embL
  let js : HS →L[ℂ] HI := Lp.fibreEmbedding embS
  let isomL : HL →ₗᵢ[ℂ] HI :=
    { toLinearMap := jl.toLinearMap, norm_map' := Lp.norm_fibreEmbedding embL }
  let isomS : HS →ₗᵢ[ℂ] HI :=
    { toLinearMap := js.toLinearMap, norm_map' := Lp.norm_fibreEmbedding embS }
  let MI : HI →L[ℂ] HI := sliceMagneticOp hr b hN hNC
  let ML : HS →L[ℂ] HL := sliceMagneticOp hr b
    (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j))
  have hM : MI = jl ∘L ML ∘L adjoint js :=
    (fibreEmbedding_comp_sliceMagneticOp_comp_adjoint hr embL embS b hN hNC hrows hcols).symm
  have hR : sliceGaussianRoot hr B ξ ζ ∘L jl =
      jl ∘L sliceGaussianRoot hr B ξ (ζ ∘ embL) :=
    sliceGaussianRoot_comp_fibreEmbedding hr embL hB ξ ζ
  have hT : ∑' i, ‖TL (vS i)‖ₑ ^ 2 ≠ ∞ :=
    tsum_enorm_sliceGaussianRoot_comp_sliceMagneticOp_sq_ne_top hr hB ξ
      (ζ ∘ embL) b
      (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j)) vS
  have hzero : TI = jl ∘L TL ∘L adjoint js := by
    change sliceGaussianRoot hr B ξ ζ ∘L MI = _
    simp only [hM, ← ContinuousLinearMap.comp_assoc, hR, TL, ML]
  refine ⟨hT, hzero, ?_⟩
  exact (congrArg (fun Z : HI →L[ℂ] HI ↦
    ∑' i, ⟪vI i, ((adjoint Z ∘L Z) ^ (n + 1)) (vI i)⟫_ℂ) hzero).trans
      (tsum_inner_adjoint_comp_pow_isometry_comp_adjoint vS vI vL isomS isomL TL hT n)

end AbelianGauge
