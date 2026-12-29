/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceSourceBackground

/-!
# Common crossing matrix in a flat boundary sector

The occupation basis change and flat background transport act on the same half-slab
matrix. Their composition gives one trivial-background magnetic multiplier on both
sides of every inserted operator, for every time and every unitary occupation phase.
This discharges the common-matrix identification in the reduction of
`QED3/QED3.tex` (31a47c5):3169–3184; the complete trace remains owed in C10-MT.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm

namespace AbelianGauge

open scoped Classical in
/-- Flat background transport commutes with every unitary occupation basis change.
Both amplitude bounds are constructed. The same trivial-background crossing matrix
works for every time and every inserted operator, retaining both magnetic shifts. -/
theorem exists_sliceInsertionSandwich_slabBackground_conj_fockWeight_eq
    {T Y spin : Type*} [AddCommGroup T] [DecidableEq T] [AddCommGroup Y]
    [DecidableEq Y] [Fintype Y] [Fintype spin] [DecidableEq spin] {n : ℕ}
    (τ : T) (e' : Fin n → Y) {r : ℝ} (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ)
    {bgs : CubicalCell Y (Fin n) 1 → Circle} {t₀ : T}
    {β₀ : Configuration (timeSteps τ e') r 1}
    (hflat : fieldStrength (timeSteps τ e') r 1 β₀ = 0)
    (hbg : linkField β₀ = slabBackground bgs t₀)
    (d : SlabIndex spin n Y ×ₗ Fin 2 → ℂ) (hd : ∀ z, d z ∈ unitary ℂ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))] :
    let N : Configuration e' r (0 + 1) →
        Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
          (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ := slabMatrix τ e' γ w ρ mass ev bgs
    let N₀ : Configuration e' r (0 + 1) →
        Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
          (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ := slabMatrix τ e' γ w ρ mass ev 1
    let N' := fun c : Configuration e' r (0 + 1) ↦ (fockWeight d)ᴴ * N c
    let N₀' := fun c : Configuration e' r (0 + 1) ↦ (fockWeight d)ᴴ * N₀ c
    ∃ (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤
        (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).choose)
      (hN₀' : ∀ i j, Measurable fun c ↦ N₀' c i j)
      (hNC₀' : ∀ c i j, ‖N₀' c i j‖ ≤
        (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev 1).choose),
      let H := Lp ℂ 2 (sliceMeasure e' r (0 + 1)
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)))
      ∀ (time : T) (b b' : CubicalCell Y (Fin n) 2 → ℝ) (A : H →L[ℂ] H),
      let η := configurationSlice τ e' r (0 + 1) time β₀
      let V := sliceTranslationEquiv (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr η
      let conj : (H →L[ℂ] H) → H →L[ℂ] H := by
        with_reducible_and_instances exact fun B ↦ V.conjStarAlgEquiv B
      sliceInsertionSandwich (k := 0) hr b b' hN' hNC' η A =
        conj (ContinuousLinearMap.adjoint (sliceMagneticOp (k := 0) hr b' hN₀' hNC₀') ∘L
          A ∘L sliceMagneticOp (k := 0) hr b hN₀' hNC₀') := by
  intro N N₀ N' N₀'
  have hN : ∀ i j, Measurable fun c : Configuration e' r (0 + 1) ↦ N c i j := by
    with_reducible_and_instances
      exact measurable_slabMatrix_apply (r := r) τ e' γ w ρ mass ev bgs
  have hNC : ∀ c i j, ‖N c i j‖ ≤
      (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).choose := by
    with_reducible_and_instances
      exact (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).choose_spec
  have hN₀ : ∀ i j, Measurable fun c : Configuration e' r (0 + 1) ↦ N₀ c i j := by
    with_reducible_and_instances
      exact measurable_slabMatrix_apply (r := r) τ e' γ w ρ mass ev 1
  have hNC₀ : ∀ c i j, ‖N₀ c i j‖ ≤
      (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev 1).choose := by
    with_reducible_and_instances
      exact (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev 1).choose_spec
  with_reducible_and_instances
    have hs := exists_sliceInsertionSandwich_conj_fockWeight
      (N := N) (k := 0) hr hN hNC d hd
  refine hs.imp fun hN' hs ↦ ?_
  refine hs.imp fun hNC' hs ↦ ?_
  with_reducible_and_instances
    have hm := exists_sliceMagneticOp_fockWeight_mul (N := N₀) (k := 0) hr hN₀ hNC₀
      (star d) (fun z ↦ Unitary.star_mem (hd z))
  dsimp only at hm
  rw [← conjTranspose_fockWeight] at hm
  refine hm.imp fun hN₀' hm ↦ ?_
  refine hm.imp fun hNC₀' hm ↦ ?_
  intro H time b b' A η V conj
  let D : H →L[ℂ] H := Lp.fibreMatrix (E := ℂ)
    (μ := (volume : Measure (Configuration e' r (0 + 1)))) (fockWeight d)
  have hD : star D = Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e' r (0 + 1)))) (fockWeight d)ᴴ :=
    Lp.adjoint_fibreMatrix (fockWeight d)
  have hM (c) : sliceMagneticOp (k := 0) hr c hN₀' hNC₀' =
      star D ∘L sliceMagneticOp (k := 0) hr c hN₀ hNC₀ :=
    (hm c).trans (congrArg
      (fun Z ↦ Z ∘L sliceMagneticOp (k := 0) hr c hN₀ hNC₀) hD.symm)
  with_reducible_and_instances
    have hb :=
      exists_sliceInsertionSandwich_slabBackground_eq τ e' hr γ w ρ mass ev hflat hbg
  refine hb.elim fun C₁ hb ↦ hb.elim fun C₂ hb ↦ ?_
  refine hb.elim fun hN₁ hb ↦ hb.elim fun hNC₁ hb ↦ ?_
  refine hb.elim fun hN₂ hb ↦ hb.elim fun hNC₂ hb ↦ ?_
  have hback := hb time b b' (D * A * star D)
  have hphase := hs b b' η A
  have hMs (c) :
      ContinuousLinearMap.adjoint (sliceMagneticOp (k := 0) hr c hN₀' hNC₀') =
        sliceMagneticOpStar (k := 0) hr c hN₀ hNC₀ ∘L D := by
    exact (congrArg (fun Z : H →L[ℂ] H ↦ ContinuousLinearMap.adjoint Z) (hM c)).trans
      ((ContinuousLinearMap.adjoint_comp _ _).trans
        (congrArg₂ (fun X Y : H →L[ℂ] H ↦ X ∘L Y)
          (adjoint_sliceMagneticOp hr c hN₀ hNC₀)
          (ContinuousLinearMap.adjoint_adjoint D)))
  have hassoc (X D A E Y : H →L[ℂ] H) :
      X ∘L (D * A * E) ∘L Y = (X ∘L D) ∘L A ∘L (E ∘L Y) := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hmiddle :
      sliceMagneticOpStar (k := 0) hr b' hN₀ hNC₀ ∘L (D * A * star D) ∘L
        sliceMagneticOp (k := 0) hr b hN₀ hNC₀ =
      ContinuousLinearMap.adjoint (sliceMagneticOp (k := 0) hr b' hN₀' hNC₀') ∘L A ∘L
        sliceMagneticOp (k := 0) hr b hN₀' hNC₀' := by
    exact (hassoc _ _ _ _ _).trans
      (congrArg₂ (fun X Y : H →L[ℂ] H ↦ X ∘L A ∘L Y) (hMs b') (hM b)).symm
  have htransport := hphase.symm.trans hback
  refine htransport.trans ?_
  apply ContinuousLinearMap.ext
  intro f
  simp only [conj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  exact congrArg (fun g ↦ V g) (DFunLike.congr_fun hmiddle (V.symm f))

end AbelianGauge
