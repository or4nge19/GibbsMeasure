/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceSourceBackground

/-!
# Local Weyl kernels in the source boundary sectors

The free plaquette constructs the flat boundary configuration and the separate local
lifts. The actual slab matrix supplies both magnetic multipliers of the once-periodised
whole electric transfer. The printed source traces remain the C10-MT obligation.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction
open scoped InnerProductSpace

universe u

namespace AbelianGauge

/-- Every source spatial boundary character and temporal seam construct the whole-slice
kernel identity for the original local operators. The lifts and actual half-slab matrix
are constructed, and their spatial background is retained in the magnetic sandwich.
This is an operator identity; the printed cyclic mixed trace remains owed in C10-MT. -/
theorem exists_kernels_transferOp_eq_sliceRealisation_slabBackground
    {T spin α : Type*} [AddCommGroup T] [Finite T] [DecidableEq T]
    [Fintype spin] [DecidableEq spin] [Fintype α]
    {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type u} [Fintype S'] [DecidableEq S']
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r q : ℝ} [Fact (0 < r)]
    (hrq : r * q = 2 * Real.pi) (t₀ : T)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (lo hi : α → Fin 2 → ℤ)
    (hfree : ∃ σ₀ : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2, ∀ j,
      ∀ σ ∈ boxCells coordFrame (lo j) (hi j) 2,
        (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
          CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2) ≠ σ₀)
    (γ : Fin 3 → Matrix spin spin ℂ) (w : Fin 4 → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ)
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
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    (b b' : CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 2 → ℝ) :
    ∃ β₀ : Configuration (timeSteps τ (torusSteps m)) r 1,
      fieldStrength (timeSteps τ (torusSteps m)) r 1 β₀ = 0 ∧
      linkField β₀ = slabBackground (cubicBackground m χ) t₀ ∧
      (∀ time v, temporalPhase τ (torusSteps m) r time β₀ v =
        if time = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0) ∧
      ∀ time,
      let η := configurationSlice τ (torusSteps m) r 1 time β₀
      let σ₀ := Classical.choose hfree
      let sec := cellSection m (by simp : Fintype.card (Fin 2) = 1 + 1) σ₀
      let hsec := periods_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1) σ₀
      let Ā := fun (_ : α) c ↦ sectorRep r sec hsec (c + η)
      let N := slabMatrix τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ)
      let hN := measurable_slabMatrix_apply τ (torusSteps m) γ w ρ mass ev (cubicBackground m χ)
      let bph : AddCircle r := if time = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0
      ∃ (CN : ℝ) (hNC : ∀ c i j, ‖N c i j‖ ≤ CN),
    let φ := Fintype.linearCombination ℤ (torusSteps m)
    let H := ↥(Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) (Finset (SlabIndex spin 2 (∀ i : Fin
      2, ZMod (m i)) ×ₗ Fin 2))))
    let U := fun j ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (const (EuclideanSpace ℝ (S j)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fockWeight fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ))))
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
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (U j * x j * star (U j))).prod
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
           (((r ^ Fintype.card (CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 0) : ℝ) : ℂ) *
             ((√(2 * Real.pi) ^ Fintype.card (CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1) :
               ℝ) : ℂ)) •
             sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
               (((F * B * F) ∘L T') ∘L sliceGaugeProjection (torusSteps m) r 0
                 (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2)) Fact.out
                   (slabCharge spin)))) := by
  have hr : 0 < r := Fact.out
  let D := fun (_ : T) j ↦ boxCells coordFrame (lo j) (hi j) 2
  refine (exists_flat_slabBackground_local_lifts τ m hr.ne' t₀ χ D (fun _ ↦ hfree)).imp
    fun β₀ hβ₀ ↦ ?_
  rcases hβ₀ with ⟨hflat, hbg, _⟩
  refine ⟨hflat, hbg,
    temporalPhase_eq_of_linkField_eq_slabBackground τ (torusSteps m) hr.ne' hbg, ?_⟩
  intro time η σ₀ sec hsec Ā N hN bph
  refine (exists_norm_slabMatrix_le (r := r) τ (torusSteps m) γ w ρ mass ev
    (cubicBackground m χ)).imp fun CN hNC ↦ ?_
  refine ⟨hNC, ?_⟩
  have hĀ : ∀ j c, IsLiftOn (Fintype.linearCombination ℤ (torusSteps m)) (c + η)
      (boxCells coordFrame (lo j) (hi j) 1) (boxCells coordFrame (lo j) (hi j) 2)
      (fun b ↦ Ā j c ⟨Fintype.linearCombination ℤ (torusSteps m) b.site, b.dirs⟩) := by
    intro j c
    exact isLiftOn_sectorRep_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1)
      (Classical.choose hfree) (Classical.choose_spec hfree j) (c + η)
  exact exists_kernels_transferOp_eq_sliceRealisation (torusSteps m) hrq l hl hev cl hdcl yJ hcl L
    s'
    hg t ht x hx lo hi hs Ā η hĀ
    (if time = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0) β N hN hNC b b'

end AbelianGauge
