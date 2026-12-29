/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceTemporalChart

/-!
# Whole slice transfers of the original local Weyl operators

Finite Gaussian presentations are constructed from the original local algebra elements.
Their once-periodised transfer is the common heat sandwich around the ordered product
of their crossing-coordinate quotient realisations. Separate local lifts, the spatial
background, both magnetic weights and the exact scalar normalisation are retained.
The printed source traces remain the C10-MT obligation.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction
open scoped InnerProductSpace

universe u

namespace AbelianGauge

/-- Finite regularized source sums collect around the original ordered local product.
The local families need only be pairwise disjoint; no complementary family or full-link
partition is used in this algebraic identity. -/
theorem list_prod_sum_regularized_eq_sliceRealisation
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y]
    [Fintype spin] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)]
    {r q : ℝ} [Fact (0 < r)] (e' : Fin n → Y) (hrq : r * q = 2 * Real.pi)
    (l : List α)
    {ev : spin → ℝ} (hev : ∀ σ, ev σ ^ 2 = 1) (cl : ∀ j, J j ↪ SlabLabel n Y)
    (hdcl : l.Pairwise fun i j ↦ ∀ a b, cl i a ≠ cl j b)
    (yJ : ∀ j, J j → Fin n → ℤ)
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (hL : ∀ j, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ e' (L j σ).1, (L j σ).2) :
        CubicalCell Y (Fin n) 1))
    (hdL : l.Pairwise fun i j ↦ ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) :
        CubicalCell Y (Fin n) 1) ≠
        linkEquiv (Fintype.linearCombination ℤ e' (L j υ).1, (L j υ).2))
    (t : α → ℝ) (ht : ∀ j, 0 < t j)
    (x : ∀ j, Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))))
    (hx : ∀ j, x j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)))
    (bph : AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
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
    let φ := Fintype.linearCombination ℤ e'
    let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    let U := fun j ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (const (EuclideanSpace ℝ (S j)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fockWeight fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ))))
    let R := fun j (z :
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S j)))) ↦
      sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) Fact.out
        φ (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
      (Lp.weyl _ (linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩) *
        z * Lp.weyl _ (-linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (U j * x j * star (U j))).prod
    let heat := fun j ↦ Lp.fourierMultiplierStarAlgHom
      (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
        (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (t j) (ht j).le)
    let F : H →L[ℂ] H := (l.map fun j ↦ R j (heat j)).prod
    let A : ∀ j, Fin (count j) → H →L[ℂ] H := fun j z ↦
      cexp ((inner ℝ (δ j z) (linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦
        coboundary e' 0 (fun _ ↦ (AddCircle.equivIco r 0 bph : ℝ))
          ⟨φ b.site, b.dirs⟩) : ℝ) * I) •
      (slicePhase (k := 0) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out φ
        (fun σ ↦ linkEquiv (L j σ)) (δ j z) *
      Lp.fibreMatrix (E := ℂ) (μ := (volume : Measure (Configuration e' r (0 + 1))))
        (fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2) (revLinkModeEmb (cl j))
          (fockWeight (fun v : J j × Fin 2 × spin ↦ I * (ev v.2.2 : ℂ)) * M j z *
            fockWeight (fun m : J j × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)))) *
      Lp.twistedOp volume (Lp.regularizedDensity (t j) (Q j z) (lam j z) (a j z) (δ j z))
        (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out
          (linkExtension φ fun σ ↦ linkEquiv (L j σ)))
        (-(2 * Real.pi)⁻¹ • linkRead 1 (fun σ ↦ linkEquiv (L j σ))
          fun b ↦ β ⟨φ b.site, b.dirs⟩))
    (l.map fun j ↦ ∑ z, A j z).prod = F * B * F := by
  intro φ H U R B heat F A
  classical
  have hr : 0 < r := Fact.out
  have hφ (v : Fin n → ℤ) (i : Fin n) : φ (v + Pi.single i 1) = φ v + e' i := by
    simp [φ, map_add]
  let d := fun j (m : J j × Fin 2 × spin) ↦ I * (ev m.2.2 : ℂ)
  have hdunit : ∀ j m, d j m ∈ unitary ℂ := fun j m ↦ crossingPhase_mem_unitary hev _
  have hmem (j) : U j * x j * star (U j) ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)) :=
    (fourierMultiplier_fockWeight_conj_mem_norm (d j) (hdunit j) (hx j)).1
  have hlocal (j : α) : (∑ z, A j z) =
      R j (heat j) * R j (U j * x j * star (U j)) * R j (heat j) :=
    sum_slicePhase_fibreMatrix_regularized_eq_source_chart e' hr hrq (cl j) (yJ j) (L j)
      (hL j) (ht j) (Q j) (hQ j) (lam j) (a j) (δ j) (M j) (hM j) (hδ j)
      (u j) (hu j) (hx j) (heqx j) ev bph β
  have hheat (j) : heat j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)) :=
    fourierMultiplier_heatSymbol_mem_localWeylAlgebra q _ _ (ht j).le
  have hreg (j) : R j (heat j * (U j * x j * star (U j)) * heat j) =
      R j (heat j) * R j (U j * x j * star (U j)) * R j (heat j) := by
    exact sliceRealisation_conj_mul_mul (revLinkModeEmb (cl j)) hr hφ (hL j) hrq
      (e := e') (k := 0) (φ := φ) (s := fun σ ↦ linkEquiv (L j σ))
      (site := fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) (c := modeCharge)
      (x := heat j) (y := U j * x j * star (U j)) (z := heat j)
      (hheat j) (hmem j) (hheat j)
      (linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩)
  have hcollect := list_prod_sliceRealisation_conj_heat_mul_mul_heat hr hrq l L yJ
    (fun j ↦ revLinkModeEmb (cl j)) hL hdL
    (hdcl.imp fun {_ _} h ↦ disjoint_revLinkModeEmb _ _ h)
    (fun j ↦ U j * x j * star (U j)) hmem
    (fun j ↦ linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩)
    t (fun j ↦ (ht j).le)
  have hprod : (l.map fun j ↦ ∑ z, A j z).prod = F * B * F := by
    refine (congrArg List.prod (List.map_congr_left fun j _ ↦
      (hlocal j).trans (hreg j).symm)).trans hcollect
  exact hprod

/-- A fixed Gaussian presentation of the original local Weyl operators gives their
whole transfer. The presentation is arbitrary and is not chosen again when the slab or
its complementary link family varies. -/
theorem transferOp_eq_sliceRealisation_of_sum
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
    {Kout : Type*} [Fintype Kout] [MeasurableSpace Kout] [MeasurableSingletonClass Kout]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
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
    let φ := Fintype.linearCombination ℤ e'
    let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    let U := fun j ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (const (EuclideanSpace ℝ (S j)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fockWeight fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ))))
    let R := fun j (z :
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S j)))) ↦
      sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) Fact.out
        φ (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
      (Lp.weyl _ (linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩) *
        z * Lp.weyl _ (-linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (U j * x j * star (U j))).prod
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
    let kr := fun j (v w : S j → ℝ) ↦ ∑ z,
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Lp.regularizedKernel (t j) (Q j z)
        (lam j z) (a j z) (δ j z) (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z))
        (WithLp.toLp 2 v) (WithLp.toLp 2 w))
    let h := fun (p : Configuration e' r (0 + 1) × (CubicalCell Y (Fin n) 0 → ℝ))
        (i i' : Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (E : CubicalCell Y (Fin n) 1 → ℝ) ↦
      (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) * cexp ((∑ σ, β σ * E σ : ℝ) * I) *
        ((l.map fun j ↦ insStepMatrix (r := r) e' spin ev (cl j) (L j) (kr j)
          (Ā j p.1) (fun v ↦ (AddCircle.equivIco r 0 ((p.2 v : AddCircle r) + bph) : ℝ))
          0 E).prod * fockWeight (slabModePhase spin fun v ↦ (p.2 v : AddCircle r))) i i'
    transferOp (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
      (volume : Measure (Configuration e' r (0 + 1)))
      (sliceInsIntegrand e' r N b b' fun z ξ z' ↦ Matrix.of fun i i' ↦
        cfibreDensity e' r 1 (h (z, ξ) i i')
          (z' - z - realShift e' r 1 (coboundary e' 0 ξ))) =
      (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
        ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)) •
        sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
          (((F * B * F) ∘L T') ∘L sliceGaugeProjection e' r 0
            (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out (slabCharge spin)) := by
  intro φ H U R B heat F T' kr h
  classical
  have hr : 0 < r := Fact.out
  have hφ (v : Fin n → ℤ) (i : Fin n) : φ (v + Pi.single i 1) = φ v + e' i := by
    simp [φ, map_add]
  have hL (j : α) : Function.Injective fun σ ↦
      (linkEquiv (φ (L j σ).1, (L j σ).2) : CubicalCell Y (Fin n) 1) := by
    intro v w hvw
    have he := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨j, v⟩)
      (a₂ := Sum.inl ⟨j, w⟩) hvw)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (φ (L i σ).1, (L i σ).2) : CubicalCell Y (Fin n) 1) ≠
        linkEquiv (φ (L j τ).1, (L j τ).2) := by
    refine (hl.nodup_iff.mpr (Finset.nodup_toList _)).pairwise_of_forall_ne ?_
    intro i _ j _ hij σ τ heq
    exact hij (congrArg Sigma.fst (Sum.inl_injective
      (hg.injective (a₁ := Sum.inl ⟨i, σ⟩) (a₂ := Sum.inl ⟨j, τ⟩) heq)))
  have hev1 (σ : spin) : |ev σ| ≤ 1 := by
    rcases (sq_eq_one_iff.mp (hev σ)) with h | h <;> simp [h]
  have htrans := transferOp_sliceInsIntegrand_list_prod_sum_regularizedKernel
    e' hrq l hl hev1 cl yJ hcl L s' hg t ht Q hQ lam a δ hδ M hM lo hi hs Ā η hĀ
    (fun _ ↦ bph) β N hN hNC b b'
  dsimp only at htrans
  have hprod := list_prod_sum_regularized_eq_sliceRealisation e' hrq l hev cl hdcl
    yJ L hL hd t ht x hx bph β count δ Q lam a M u hQ hδ hM hu heqx
  let Hout := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) Kout))
  let sandwich : (H →L[ℂ] H) → Hout →L[ℂ] Hout := fun v ↦
    sliceInsertionSandwich (e := e') (k := 0) (N := N) hr b b' hN hNC η v
  let P : H →L[ℂ] H := sliceGaugeProjection e' r 0
    (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin)
  let z₀ : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
    ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)
  have hfinal := congrArg (fun v : H →L[ℂ] H ↦ z₀ • sandwich ((v ∘L T') ∘L P)) hprod
  exact htrans.trans hfinal


/-- Original local Weyl elements construct the local kernels of the whole slice transfer.
The middle factor is their ordered quotient product in crossing coordinates, with its
original norm bound. The scalar temporal chart includes both source seam values. -/
theorem exists_kernels_transferOp_eq_sliceRealisation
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
    {Kout : Type*} [Fintype Kout] [MeasurableSpace Kout] [MeasurableSingletonClass Kout]
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Kout ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ) :
    let φ := Fintype.linearCombination ℤ e'
    let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    let U := fun j ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (const (EuclideanSpace ℝ (S j)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fockWeight fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ))))
    let R := fun j z ↦ sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) Fact.out
      φ (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
      (Lp.weyl _ (linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩) *
        z * Lp.weyl _ (-linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩))
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (U j * x j * star (U j))).prod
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
      (∀ j, x j = ∑ z, Lp.weyl _ (δ j z) * Lp.fourierMultiplierStarAlgHom _ (u j z)) ∧
      (let kr := fun j (v w : S j → ℝ) ↦ ∑ z,
         (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Lp.regularizedKernel (t j) (Q j z)
           (lam j z) (a j z) (δ j z) (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z))
           (WithLp.toLp 2 v) (WithLp.toLp 2 w))
      ‖B‖ ≤ (l.map fun j ↦ ‖x j‖).prod ∧
      ∃ (C : α → ℝ) (ε : ℝ), 0 < ε ∧
        (∀ j a a' i i', ‖kr j a a' i i'‖ ≤
          C j * Real.exp (-(ε * ∑ σ, (a σ - a' σ) ^ 2))) ∧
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
           (((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ) *
             ((√(2 * Real.pi) ^ Fintype.card (CubicalCell Y (Fin n) 1) : ℝ) : ℂ)) •
             sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
               (((F * B * F) ∘L T') ∘L sliceGaugeProjection e' r 0
                 (Finset (SlabIndex spin n Y ×ₗ Fin 2)) Fact.out (slabCharge spin)))) := by
  intro φ H U R B heat F T'
  classical
  let (j : α) : DecidableEq (J j × Fin 2 × spin) :=
    (inferInstance : LinearOrder (J j × Fin 2 × spin)).toDecidableEq
  have hr : 0 < r := Fact.out
  choose count δ Q lam a M u hQ hδ hM hu heqx using fun j ↦
    exists_sum_weyl_mul_gaussian_hasIntegerCharge (hx j)
  let k := fun j (z : Fin (count j)) (v w : S j → ℝ) ↦
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Lp.regularizedKernel (t j) (Q j z)
      (lam j z) (a j z) (δ j z) (Matrix.toEuclideanCLM (𝕜 := ℂ) (M j z))
      (WithLp.toLp 2 v) (WithLp.toLp 2 w))
  let kr := fun j v w ↦ ∑ z, k j z v w
  have hφ (v : Fin n → ℤ) (i : Fin n) : φ (v + Pi.single i 1) = φ v + e' i := by
    simp [φ, map_add]
  have hL (j : α) : Function.Injective fun σ ↦
      (linkEquiv (φ (L j σ).1, (L j σ).2) : CubicalCell Y (Fin n) 1) := by
    intro v w hvw
    have he := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨j, v⟩)
      (a₂ := Sum.inl ⟨j, w⟩) hvw)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hd : l.Pairwise fun i j ↦ ∀ σ τ,
      (linkEquiv (φ (L i σ).1, (L i σ).2) : CubicalCell Y (Fin n) 1) ≠
        linkEquiv (φ (L j τ).1, (L j τ).2) := by
    refine (hl.nodup_iff.mpr (Finset.nodup_toList _)).pairwise_of_forall_ne ?_
    intro i _ j _ hij σ τ heq
    exact hij (congrArg Sigma.fst (Sum.inl_injective
      (hg.injective (a₁ := Sum.inl ⟨i, σ⟩) (a₂ := Sum.inl ⟨j, τ⟩) heq)))
  let d := fun j (m : J j × Fin 2 × spin) ↦ I * (ev m.2.2 : ℂ)
  have hdunit : ∀ j m, d j m ∈ unitary ℂ := fun j m ↦ crossingPhase_mem_unitary hev _
  have hmem (j) : U j * x j * star (U j) ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)) :=
    (fourierMultiplier_fockWeight_conj_mem_norm (d j) (hdunit j) (hx j)).1
  have hnorm : ‖B‖ ≤ (l.map fun j ↦ ‖x j‖).prod :=
    norm_list_prod_sliceRealisation_fockWeight_conj_le hr φ hφ hrq
      (fun j σ ↦ linkEquiv (L j σ)) hL (fun j ↦ revLinkModeEmb (cl j))
      (fun j m ↦ vertexEquiv (yJ j m.1)) (fun _ ↦ modeCharge) d hdunit x hx
      (fun j ↦ linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩) l
  choose C ε hε hb using fun j ↦ Lp.exists_norm_sum_regularizedKernel_entry_le
    (ht j) (hQ j) (lam j) (a j) (δ j) (M j)
  let ε₀ := Finset.univ.inf' Finset.univ_nonempty
    (fun j : Option α ↦ j.elim 1 ε)
  have hε₀ : 0 < ε₀ := by
    rw [Finset.lt_inf'_iff]
    intro j _
    cases j with
    | none => exact zero_lt_one
    | some j => exact hε j
  have hkb (j : α) (v w : S j → ℝ) (i i') :
      ‖kr j v w i i'‖ ≤ max (C j) 0 * Real.exp (-(ε₀ * ∑ σ, (v σ - w σ) ^ 2)) := by
    have hbound := hb j (WithLp.toLp 2 v) (WithLp.toLp 2 w) i i'
    change ‖(∑ z, k j z v w) i i'‖ ≤ _
    rw [Matrix.sum_apply]
    refine hbound.trans ?_
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (le_max_right _ _)
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun j : Option α ↦ j.elim 1 ε) (Finset.mem_univ (some j)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine ⟨count, δ, Q, lam, a, M, u, hQ, hδ, hM, hu, heqx, hnorm,
    (fun j ↦ max (C j) 0), ε₀, hε₀, hkb, ?_⟩
  exact transferOp_eq_sliceRealisation_of_sum e' hrq l hl hev cl hdcl yJ hcl
    L s' hg t ht x hx lo hi hs Ā η hĀ bph β N hN hNC b b'
    count δ Q lam a M u hQ hδ hM hu heqx

end AbelianGauge
