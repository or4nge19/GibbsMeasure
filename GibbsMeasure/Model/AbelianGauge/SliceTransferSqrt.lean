/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceSourceProduct
public import GibbsMeasure.Model.AbelianGauge.SliceSourceTransferBasis
public import GibbsMeasure.Model.AbelianGauge.SliceRealisationMagneticSandwich

/-!
# Local Weyl kernels with normalized transfer square roots

For arbitrary magnetic matrix data and local sector lifts, the original local operators
construct finite kernels whose whole transfer is the native CFC root sandwich. The
magnetic basis conversion, norm bounds and exact gauge/Fourier constants are retained.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction
open scoped InnerProductSpace

universe u

namespace AbelianGauge

/-- Any fixed finite Gaussian presentation of the original local Weyl operators gives
the normalized CFC-root transfer in the common crossing basis. Its kernels are reused
verbatim; no presentation is selected by this theorem. -/
theorem transferOp_eq_sqrt_crossing_of_sum
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type u} [Fintype S'] [DecidableEq S']
    {r q : ℝ} [Fact (0 < r)] (e' : Fin n → Y) (hrq : r * q = 2 * Real.pi)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    {ev : spin → ℝ} (hev : ∀ σ, ev σ ^ 2 = 1) (cl : ∀ j, J j ↪ SlabLabel n Y)
    (hdcl : l.Pairwise fun i j ↦ ∀ a b, cl i a ≠ cl j b)
    (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j x, (cl j x).1 = Fintype.linearCombination ℤ e' (yJ j x))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e' (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    (t : α → ℝ) (ht : ∀ j, 0 < t j)
    (x : ∀ j, Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))))
    (hx : ∀ j, x j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)))
    (lo hi : α → Fin n → ℤ)
    (hs : ∀ j σ, linkEquiv (L j σ) ∈ boxCells coordFrame (lo j) (hi j) 1)
    (Ā : α → Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ)
    (η : Configuration e' r (0 + 1))
    (hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ)
    (count : α → ℕ) (δ : ∀ j, Fin (count j) → EuclideanSpace ℝ (S j))
    (Q : ∀ j, Fin (count j) → Matrix (S j) (S j) ℝ)
    (lam : ∀ j, Fin (count j) → S j → ℂ) (a : ∀ j, Fin (count j) → ℂ)
    (M : ∀ j, Fin (count j) →
      Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
    (u : ∀ j, Fin (count j) → EuclideanSpace ℝ (S j) →ᵇ
      (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)) →L[ℂ]
        EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))))
    (hQ : ∀ j z, (Q j z).PosSemidef)
    (hδ : ∀ j z, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L j σ)) (δ j z))
    (hM : ∀ j z, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z) ∈ gaugeGrading
        (fockGauge q (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge)
        (linkCoboundary 0 fun σ ↦ linkEquiv (L j σ)).toAddMonoidHom (δ j z))
    (hu : ∀ j z ξ, u j z ξ = (a j z * EuclideanSpace.scaledGaussian (Q j z) (lam j z) ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z))
    (heqx : ∀ j, x j = ∑ z, Lp.weyl _ (δ j z) * Lp.fourierMultiplierStarAlgHom _ (u j z)) :
    let d := fun m : SlabIndex spin n Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex m).1).2 : ℂ)
    let N' := fun c : Configuration e' r (0 + 1) ↦ (fockWeight d)ᴴ * N c
    ∃ (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤ CN),
    let φ := Fintype.linearCombination ℤ e'
    let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R : ∀ j,
      (Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S j)))) → H →L[ℂ] H :=
      fun j z ↦ sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) Fact.out
      φ (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
        (linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩) *
        z * Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
          (-linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (x j)).prod
    let heat := fun j ↦ Lp.fourierMultiplierStarAlgHom
      (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
        (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (t j) (ht j).le)
    let F : H →L[ℂ] H := (l.map fun j ↦ R j (heat j)).prod
    let T' : H →L[ℂ] H := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
      (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
        (linkExtension φ s'))
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let P : H →L[ℂ] H := sliceGaugeProjection e' r 0
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out (slabCharge spin)
    let c : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ)
    let rootVolume : ℂ := ((r ^ ((Fintype.card
      (CubicalCell Y (Fin n) 0) : ℝ) / 2) : ℝ) : ℂ)
    let E : H →L[ℂ] H := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel ((1 / 4 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
      (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
        (linkExtension φ s'))
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let K : H →L[ℂ] H := c • (((l.map fun j ↦ R j
      (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
        (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
          (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (2 * t j)
          (mul_pos two_pos (ht j)).le))).prod * T') ∘L P)
    let kr := fun j (v w : S j → ℝ) ↦ ∑ z,
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Lp.regularizedKernel (t j) (Q j z)
        (lam j z) (a j z) (δ j z) (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z))
        (WithLp.toLp 2 v) (WithLp.toLp 2 w))
    let h := fun (p : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ))
            (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) E ↦
          (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
            ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (kr j)
              (Ā j p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph) : ℝ))
              0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i i'
    CFC.sqrt K = rootVolume • ((F * E) ∘L P) ∧ Commute B P ∧
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (volume : Measure (Configuration e' r (0 + 1)))
      (sliceInsIntegrand e' r N b b' fun z ξ z' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (z, ξ) i i')
          (z' - z - realShift e' r 1 (coboundary e' 0 ξ))) =
      ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) •
        sliceInsertionSandwich (k := 0) Fact.out b b' hN' hNC' η
          (CFC.sqrt K * B * CFC.sqrt K) := by
  intro d N'
  let z : ℂ := ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)
  refine (exists_sliceInsertionSandwich_sqrt_crossing_transfer
    (N := N) (η := η) (e' := e') (hrq := hrq) (l := l) (hl := hl) (hev := hev)
    (cl := cl) (yJ := yJ) (hcl := hcl) (L := L) (s' := s') (hg := hg)
    (t := t) (ht := ht) (x := x) (hx := hx) (β := β) (hN := hN) (hNC := hNC)
    (b := b) (b' := b') (z := z)).elim fun hN' hd ↦ ?_
  refine hd.elim fun hNC' hEquations ↦ ?_
  refine ⟨hN', hNC', ?_⟩
  obtain ⟨hroot, hBP, hcombined, _hB⟩ := hEquations
  have htransfer := transferOp_eq_sliceRealisation_of_sum e' hrq l hl hev cl hdcl yJ hcl
    L s' hg t ht x hx lo hi hs Ā η hĀ bph β N hN hNC b b'
    count δ Q lam a M u hQ hδ hM hu heqx
  with_reducible exact ⟨hroot, hBP, htransfer.trans hcombined⟩

/-- Original local Weyl operators construct the full normalized root transfer for
arbitrary bounded measurable magnetic matrix data and local lifts. This operator theorem
is instantiated by the source sectors; the printed cyclic traces remain in C10-MT. -/
theorem exists_kernels_transferOp_eq_sqrt_crossing
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type u} [Fintype S'] [DecidableEq S']
    {r q : ℝ} [Fact (0 < r)] (e' : Fin n → Y) (hrq : r * q = 2 * Real.pi)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    {ev : spin → ℝ} (hev : ∀ σ, ev σ ^ 2 = 1) (cl : ∀ j, J j ↪ SlabLabel n Y)
    (hdcl : l.Pairwise fun i j ↦ ∀ a b, cl i a ≠ cl j b)
    (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j x, (cl j x).1 = Fintype.linearCombination ℤ e' (yJ j x))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e' (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e' (s' σ).site, (s' σ).dirs⟩))
    (t : α → ℝ) (ht : ∀ j, 0 < t j)
    (x : ∀ j, Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))))
    (hx : ∀ j, x j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)))
    (lo hi : α → Fin n → ℤ)
    (hs : ∀ j σ, linkEquiv (L j σ) ∈ boxCells coordFrame (lo j) (hi j) 1)
    (Ā : α → Configuration e' r (0 + 1) → CubicalCell Y (Fin n) 1 → ℝ)
    (η : Configuration e' r (0 + 1))
    (hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ e') (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩))
    (bph : AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    let d := fun m : SlabIndex spin n Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex m).1).2 : ℂ)
    let N' := fun c : Configuration e' r (0 + 1) ↦ (fockWeight d)ᴴ * N c
    ∃ (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤ CN),
    let φ := Fintype.linearCombination ℤ e'
    let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R : ∀ j,
      (Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S j)))) → H →L[ℂ] H :=
      fun j z ↦ sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) Fact.out
      φ (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
        (linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩) *
        z * Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
          (-linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (x j)).prod
    let heat := fun j ↦ Lp.fourierMultiplierStarAlgHom
      (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
        (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (t j) (ht j).le)
    let F : H →L[ℂ] H := (l.map fun j ↦ R j (heat j)).prod
    let T' : H →L[ℂ] H := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
      (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
        (linkExtension φ s'))
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let P : H →L[ℂ] H := sliceGaugeProjection e' r 0
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out (slabCharge spin)
    let c : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ)
    let rootVolume : ℂ := ((r ^ ((Fintype.card
      (CubicalCell Y (Fin n) 0) : ℝ) / 2) : ℝ) : ℂ)
    let E : H →L[ℂ] H := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel ((1 / 4 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
      (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
        (linkExtension φ s'))
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let K : H →L[ℂ] H := c • (((l.map fun j ↦ R j
      (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
        (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
          (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (2 * t j)
          (mul_pos two_pos (ht j)).le))).prod * T') ∘L P)
    ∃ (count : α → ℕ) (δ : ∀ j, Fin (count j) → EuclideanSpace ℝ (S j))
      (Q : ∀ j, Fin (count j) → Matrix (S j) (S j) ℝ)
      (lam : ∀ j, Fin (count j) → S j → ℂ) (a : ∀ j, Fin (count j) → ℂ)
      (M : ∀ j, Fin (count j) →
        Matrix (Finset (J j × Fin 2 × spin)) (Finset (J j × Fin 2 × spin)) ℂ)
      (u : ∀ j, Fin (count j) → EuclideanSpace ℝ (S j) →ᵇ
        (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)) →L[ℂ]
          EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))),
      (∀ j z, (Q j z).PosSemidef) ∧
      (∀ j z, HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L j σ)) (δ j z)) ∧
      (∀ j z, Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z) ∈ gaugeGrading
        (fockGauge q (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge)
        (linkCoboundary 0 fun σ ↦ linkEquiv (L j σ)).toAddMonoidHom (δ j z)) ∧
      (∀ j z ξ, u j z ξ = (a j z * EuclideanSpace.scaledGaussian (Q j z) (lam j z) ξ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z)) ∧
      (∀ j, x j = ∑ z,
        Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (δ j z) *
          Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (u j z)) ∧
      (let kr := fun j (v w : S j → ℝ) ↦ ∑ z,
         (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Lp.regularizedKernel (t j) (Q j z)
           (lam j z) (a j z) (δ j z) (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z))
           (WithLp.toLp 2 v) (WithLp.toLp 2 w))
      ‖B‖ ≤ (l.map fun j ↦ ‖x j‖).prod ∧
      ∃ (C : α → ℝ) (ε : ℝ), 0 < ε ∧
        (∀ j a a' i i', ‖kr j a a' i i'‖ ≤
          C j * Real.exp (-(ε * ∑ σ, (a σ - a' σ) ^ 2))) ∧
        CFC.sqrt K = rootVolume • ((F * E) ∘L P) ∧ Commute B P ∧
        (let h := fun (p : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ))
            (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2)) E ↦
          (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
            ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (kr j)
              (Ā j p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph) : ℝ))
              0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i i'
         transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
           (volume : Measure (Configuration e' r (0 + 1)))
           (sliceInsIntegrand e' r N b b' fun z ξ z' ↦ Matrix.of fun i i' ↦
             cfibreDensity e' r 1 (h (z, ξ) i i')
               (z' - z - realShift e' r 1 (coboundary e' 0 ξ))) =
           ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ) •
             sliceInsertionSandwich (k := 0) Fact.out b b' hN' hNC' η
               (CFC.sqrt K * B * CFC.sqrt K))) := by
  intro d N'
  let z : ℂ := ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)
  refine (exists_sliceInsertionSandwich_sqrt_crossing_transfer
    (N := N) (η := η) (e' := e') (hrq := hrq) (l := l) (hl := hl) (hev := hev)
    (cl := cl) (yJ := yJ) (hcl := hcl) (L := L) (s' := s') (hg := hg)
    (t := t) (ht := ht) (x := x) (hx := hx) (β := β) (hN := hN) (hNC := hNC)
    (b := b) (b' := b') (z := z)).elim fun hN' hd ↦ ?_
  refine hd.elim fun hNC' hEquations ↦ ?_
  refine ⟨hN', hNC', ?_⟩
  obtain ⟨hroot, hBP, hcombined, hB⟩ := hEquations
  have hd := exists_kernels_transferOp_eq_sliceRealisation e' hrq l hl hev cl hdcl yJ hcl
    L s' hg t ht x hx lo hi hs Ā η hĀ bph β N hN hNC b b'
  refine hd.imp fun count hd ↦ ?_
  refine hd.imp fun δ hd ↦ ?_
  refine hd.imp fun Q hd ↦ ?_
  refine hd.imp fun lam hd ↦ ?_
  refine hd.imp fun a hd ↦ ?_
  refine hd.imp fun M hd ↦ ?_
  refine hd.imp fun u hd ↦ ?_
  refine And.imp id (fun hd ↦ ?_) hd
  refine And.imp id (fun hd ↦ ?_) hd
  refine And.imp id (fun hd ↦ ?_) hd
  refine And.imp id (fun hd ↦ ?_) hd
  refine And.imp id (fun hd ↦ ?_) hd
  refine And.imp (fun _ ↦ hB) (fun hd ↦ ?_) hd
  refine hd.imp fun C hd ↦ ?_
  refine hd.imp fun ε hd ↦ ?_
  refine And.imp id (fun hd ↦ ?_) hd
  refine And.imp id (fun htransfer ↦ ?_) hd
  with_reducible exact ⟨hroot, hBP, htransfer.trans hcombined⟩

end AbelianGauge
