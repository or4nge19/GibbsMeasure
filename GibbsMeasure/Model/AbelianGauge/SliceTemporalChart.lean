/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceSourceRealisation

/-!
# Constant temporal charts in crossing coordinates

The source temporal seam has spatially constant phase. Its gradient vanishes in the
actual finite electric sum, while the spin conversion and electric character remain.
The complete source traces are still owed in C10-MT.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra Complex
  BoundedContinuousFunction
open scoped InnerProductSpace

namespace AbelianGauge

open AffineSignedPerm in
/-- In a spatially constant temporal chart, the actual crossing-spin finite sum realises
the original local operator between the two translated heat factors. -/
theorem sum_slicePhase_fibreMatrix_regularized_eq_source_chart
    {n : ℕ} {Y spin J S κ : Type*} [AddCommGroup Y] [Fintype Y] [Fintype spin]
    [Fintype J] [Fintype S] [DecidableEq S] [Fintype κ]
    [LinearOrder (J × Fin 2 × spin)]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (e' : Fin n → Y) {r q : ℝ} (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ) (L : S → (Fin n → ℤ) × Fin n)
    (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    {t : ℝ} (ht : 0 < t) (Q : κ → Matrix S S ℝ) (hQ : ∀ z, (Q z).PosSemidef)
    (lam : κ → S → ℂ) (a : κ → ℂ) (δ : κ → EuclideanSpace ℝ S)
    (M : κ → Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (hM : ∀ z, Matrix.toEuclideanCLM (𝕜 := ℂ) (M z) ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ z))
    (hδ : ∀ z, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) (δ z))
    (u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × spin))))
    (hu : ∀ z ξ, u z ξ = (a z * EuclideanSpace.scaledGaussian (Q z) (lam z) ξ) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M z))
    {x : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L σ)))
    (hrep : x = ∑ z, Lp.weyl _ (δ z) * Lp.fourierMultiplierStarAlgHom _ (u z))
    (ev : spin → ℝ) (bph : AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ) :
    letI : Fact (0 < r) := ⟨hr⟩
    let φ := Fintype.linearCombination ℤ e'
    let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    let Hlocal := ↥(Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
      (volume : Measure (EuclideanSpace ℝ S)))
    let d := fun m : J × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ)
    let U : Hlocal →L[ℂ] Hlocal :=
      Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)))
      (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d)))
    let R : (Hlocal →L[ℂ] Hlocal) → H →L[ℂ] H := fun v ↦
      sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) hr φ
      (fun σ ↦ linkEquiv (L σ)) (revLinkModeEmb cl) q
      (Lp.weyl _ (linkRead 1 (fun σ ↦ linkEquiv (L σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩) *
        v * Lp.weyl _ (-linkRead 1 (fun σ ↦ linkEquiv (L σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let heat : Hlocal →L[ℂ] Hlocal :=
      Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)))
      (Lp.heatSymbol (V := EuclideanSpace ℝ S)
        (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) t ht.le)
    let term : κ → Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ →
        H →L[ℂ] H := fun z Z ↦
      slicePhase (k := 0) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr φ
        (fun σ ↦ linkEquiv (L σ)) (δ z) *
      Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e' r (0 + 1))))
        (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb cl) Z) *
      Lp.twistedOp volume (Lp.regularizedDensity t (Q z) (lam z) (a z) (δ z))
        (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
          (linkExtension φ fun σ ↦ linkEquiv (L σ)))
        (-(2 * Real.pi)⁻¹ • linkRead 1 (fun σ ↦ linkEquiv (L σ))
          fun b ↦ β ⟨φ b.site, b.dirs⟩)
    (∑ z, cexp ((inner ℝ (δ z) (linkRead 1 (fun σ ↦ linkEquiv (L σ)) fun b ↦
      coboundary e' 0 (fun _ ↦ (AddCircle.equivIco r 0 bph : ℝ))
        ⟨φ b.site, b.dirs⟩) : ℝ) * I) •
      term z (fockWeight d * M z *
        fockWeight (fun m : J × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)))) =
      R heat * R (U * x * star U) * R heat := by
  intro φ H Hlocal d U R heat term
  have : Fact (0 < r) := ⟨hr⟩
  have hφ (v : Fin n → ℤ) (i : Fin n) : φ (v + Pi.single i 1) = φ v + e' i := by
    simp [φ, map_add]
  have hstar : (fockWeight d)ᴴ =
      fockWeight (fun m : J × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)) := by
    rw [conjTranspose_fockWeight]
    congr 1
    funext m
    simp only [Pi.star_apply, d, star_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    exact mul_comm _ _
  have hph (z : κ) : cexp ((inner ℝ (δ z)
      (linkRead 1 (fun σ ↦ linkEquiv (L σ)) fun b ↦
        coboundary e' 0 (fun _ ↦ (AddCircle.equivIco r 0 bph : ℝ))
          ⟨φ b.site, b.dirs⟩) : ℝ) * I) = 1 := by
    have hz : (linkRead 1 (fun σ ↦ linkEquiv (L σ)) fun b ↦
        coboundary e' 0 (fun _ ↦ (AddCircle.equivIco r 0 bph : ℝ))
          ⟨φ b.site, b.dirs⟩) = 0 := by
      ext σ
      change coboundary e' 0 (fun _ ↦ (AddCircle.equivIco r 0 bph : ℝ))
        (linkEquiv (φ (L σ).1, (L σ).2)) = 0
      simp only [coboundary_zero_apply, sub_self]
    exact (congrArg (fun v : EuclideanSpace ℝ S ↦
      cexp ((inner ℝ (δ z) v : ℝ) * I)) hz).trans (by simp)
  have hj := sum_slicePhase_fibreMatrix_regularized_eq_crossing (revLinkModeEmb cl)
    (e := e') (k := 0) (φ := φ) (s := fun σ ↦ linkEquiv (L σ))
    (site := fun m : J × Fin 2 × spin ↦ vertexEquiv (yJ m.1)) (c := modeCharge)
    (x := x)
    hr hφ hL hrq ht Q hQ lam a δ M hM hδ u hu hx hrep d
    (linkRead 1 (fun σ ↦ linkEquiv (L σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩)
  refine Eq.trans ?_ hj
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let Z := fockWeight d * M z *
    fockWeight (fun m : J × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ))
  have hscale := congrArg (fun c : ℂ ↦ (c • term z Z : H →L[ℂ] H)) (hph z)
  have hmatrix := congrArg (fun V : Matrix (Finset (J × Fin 2 × spin))
    (Finset (J × Fin 2 × spin)) ℂ ↦ fockWeight d * M z * V) hstar.symm
  exact hscale.trans ((one_smul ℂ _).trans (congrArg (term z) hmatrix))

end AbelianGauge
