/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceSourceSector
public import GibbsMeasure.Model.AbelianGauge.SliceTransferSqrt

/-!
# Normalized square roots in the source transfer

The original source sectors, local kernels and magnetic basis give the whole transfer
with two native CFC roots. Both gauge-volume square roots and all kernel bounds remain.
The mixed and variance functional identities in `QED3.tex` (31a47c5):3169–3184 and
3198–3205 remain the C10-MT obligation.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction
open scoped InnerProductSpace

universe u

namespace AbelianGauge

/-- The constructed source sectors and original kernel sums give the full transfer
with two normalized CFC roots, preserving both magnetic multipliers and the exact Fourier
constant. One flat background works for independently varying local families, electric
characters and free plaquettes at every time. This is the operator identity; the printed
cyclic traces remain owed in C10-MT. -/
theorem exists_kernels_transferOp_eq_sqrt_slabBackground_crossing
    {T spin : Type*} [AddCommGroup T] [DecidableEq T]
    [Fintype spin] [DecidableEq spin]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r q : ℝ} [Fact (0 < r)]
    (hrq : r * q = 2 * Real.pi) (t₀ : T)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (γ : Fin 3 → Matrix spin spin ℂ) (w : Fin 4 → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))] :
    ∃ β₀ : Configuration (timeSteps τ (torusSteps m)) r 1,
      fieldStrength (timeSteps τ (torusSteps m)) r 1 β₀ = 0 ∧
      linkField β₀ = slabBackground (cubicBackground m χ) t₀ ∧
      (∀ time v, temporalPhase τ (torusSteps m) r time β₀ v =
        if time = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0) ∧
      ∀ (time : T)
        {α : Type*} [Fintype α]
        {J : α → Type*} {S : α → Type u}
        [∀ j, Fintype (J j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
        [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type u} [Fintype S'] [DecidableEq S']
        (lo hi : α → Fin 2 → ℤ)
        (hfree : ∃ σ₀ : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2, ∀ j,
          ∀ σ ∈ boxCells coordFrame (lo j) (hi j) 2,
            (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
              CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2) ≠ σ₀)
        (l : List α) (hl : l.Perm Finset.univ.toList)
        (hev : ∀ σ, ev σ ^ 2 = 1) (cl : ∀ j, J j ↪ SlabLabel 2 (∀ i : Fin 2, ZMod (m i)))
        (hdcl : l.Pairwise fun i j ↦ ∀ a b, cl i a ≠ cl j b)
        (yJ : ∀ j, J j → Fin 2 → ℤ)
        (hcl : ∀ j x, (cl j x).1 = Fintype.linearCombination ℤ (torusSteps m) (yJ j x))
        (L : ∀ j, S j → (Fin 2 → ℤ) × Fin 2)
        (s' : S' → CubicalCell (Fin 2 → ℤ) (Fin 2) 1)
        (hg : Function.Bijective (Sum.elim
          (fun σ : Sigma S ↦ (linkEquiv
            (Fintype.linearCombination ℤ (torusSteps m) (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
              CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1))
          fun σ ↦ ⟨Fintype.linearCombination ℤ (torusSteps m) (s' σ).site, (s' σ).dirs⟩))
        (t : α → ℝ) (ht : ∀ j, 0 < t j)
        (x : ∀ j, Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
            (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
          Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
            (volume : Measure (EuclideanSpace ℝ (S j))))
        (hx : ∀ j, x j ∈ localWeylAlgebra 0 q
          (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
          (fun σ ↦ linkEquiv (L j σ)))
        (hs : ∀ j σ, linkEquiv (L j σ) ∈ boxCells coordFrame (lo j) (hi j) 1)
        (β : CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1 → ℝ)
        (b b' : CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 2 → ℝ),
      let η := configurationSlice τ (torusSteps m) r 1 time β₀
      let σ₀ := Classical.choose hfree
      let sec := cellSection m (by simp : Fintype.card (Fin 2) = 1 + 1) σ₀
      let hsec := periods_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1) σ₀
      let Ā := fun (_ : α) c ↦ sectorRep r sec hsec (c + η)
      let N := slabMatrix τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ)
      let bph : AddCircle r := if time = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0
      let d := fun m : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 ↦
        I * (ev (slabLabel (ofLex m).1).2 : ℂ)
      let N' := fun c : Configuration (torusSteps m) r (0 + 1) ↦ (fockWeight d)ᴴ * N c
      ∃ (CN : ℝ) (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
        (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
        (hNC' : ∀ c i j, ‖N' c i j‖ ≤ CN),
    let φ := Fintype.linearCombination ℤ (torusSteps m)
    let H := ↥(Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) (Finset (SlabIndex spin 2 (∀ i : Fin
      2, ZMod (m i)) ×ₗ Fin 2))))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R := fun j (z :
        Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
            (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
          Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
            (volume : Measure (EuclideanSpace ℝ (S j)))) ↦
      sliceRealisation (k := 0) (torusSteps m) (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin
        2) Fact.out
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
      (sliceElectric (k := 0 + 1) (torusSteps m) (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m
        i)) ×ₗ Fin 2)) Fact.out
        (linkExtension φ s'))
      (-(2 * Real.pi)⁻¹ • linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    let P : H →L[ℂ] H := sliceGaugeProjection (torusSteps m) r 0
      (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2)) Fact.out (slabCharge spin)
    let c : ℂ := ((r ^ Fintype.card (CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 0) : ℝ) : ℂ)
    let rootVolume : ℂ := ((r ^ ((Fintype.card
      (CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 0) : ℝ) / 2) : ℝ) : ℂ)
    let E : H →L[ℂ] H := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel ((1 / 4 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
      (sliceElectric (k := 0 + 1) (torusSteps m)
        (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2)) Fact.out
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
        (let h := fun (p : Configuration (torusSteps m) r (0 + 1) × (CubicalCell (∀ i : Fin 2,
          ZMod (m i)) (Fin 2) 0 → ℝ))
            (i i' : Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2)) E ↦
          (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
            ((l.map fun j ↦ insStepMatrix (r := r) (torusSteps m) spin ev (cl j) (L j) (kr j)
              (Ā j p.1)
              (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph) : ℝ))
              0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i i'
         transferOp (Measure.pi fun _ : CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 0 ↦
           boxMeasure₁ r)
           (volume : Measure (Configuration (torusSteps m) r (0 + 1)))
           (sliceInsIntegrand (torusSteps m) r N b b' fun z ξ z' ↦ Matrix.of fun i i' ↦
             cfibreDensity (torusSteps m) r 1 (h (z, ξ) i i')
               (z' - z - realShift (torusSteps m) r 1 (coboundary (torusSteps m) 0 ξ))) =
           ((√(2 * Real.pi) ^ Fintype.card
             (CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1) : ℝ) : ℂ) •
             sliceInsertionSandwich (k := 0) Fact.out b b' hN' hNC' η
               (CFC.sqrt K * B * CFC.sqrt K))) := by
  have hr : 0 < r := Fact.out
  refine (exists_linkField_eq_slabBackground_cubicBackground τ m hr.ne' t₀ χ).imp
    fun β₀ hβ₀ ↦ ?_
  rcases hβ₀ with ⟨hflat, hbg⟩
  refine ⟨hflat, hbg,
    temporalPhase_eq_of_linkField_eq_slabBackground τ (torusSteps m) hr.ne' hbg, ?_⟩
  intro time α _ J S _ _ _ _ S' _ _ lo hi hfree l hl hev cl hdcl yJ hcl L s' hg
    t ht x hx hs β b b' η σ₀ sec hsec Ā N bph d N'
  refine (exists_norm_slabMatrix_le (r := r) τ (torusSteps m) γ w ρ mass ev
    (cubicBackground m χ)).elim fun CN hNC ↦ ?_
  refine ⟨CN, hNC, ?_⟩
  have hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ (torusSteps m)) (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ (torusSteps m) b.site, b.dirs⟩) := by
    intro j c
    exact isLiftOn_sectorRep_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1)
      (Classical.choose hfree) (Classical.choose_spec hfree j) (c + η)
  with_reducible
    exact exists_kernels_transferOp_eq_sqrt_crossing
      (n := 2) (Y := ∀ i : Fin 2, ZMod (m i)) (spin := spin) (α := α)
      (J := J) (S := S) (S' := S') (r := r) (q := q) (ev := ev) (CN := CN)
      (e' := torusSteps m) (N := N) (η := η)
      (hN := measurable_slabMatrix_apply τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ))
      (hNC := hNC) (hrq := hrq) (l := l) (hl := hl) (hev := hev)
      (cl := cl) (hdcl := hdcl) (yJ := yJ) (hcl := hcl) (L := L) (s' := s') (hg := hg)
      (t := t) (ht := ht) (x := x) (hx := hx) (lo := lo) (hi := hi) (hs := hs)
      (Ā := Ā) (hĀ := hĀ) (bph := bph) (β := β) (b := b) (b' := b')

end AbelianGauge
