/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryHeat
public import GibbsMeasure.Model.AbelianGauge.SliceMagneticBasis

/-!
# The full electric transfer in the source boundary basis

The common crossing unitary passes through local heat, complementary heat and gauge
projection. The entire transfer block therefore uses the original local operators in
the transformed magnetic basis. The printed trace displays remain owed in C10-MT.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm
  BoundedContinuousFunction

namespace AbelianGauge

/-- The complete crossing-basis transfer for arbitrary bounded measurable magnetic
matrices. The source slab matrix is an instance on the same slice carrier. -/
theorem exists_sliceInsertionSandwich_crossing_transfer
    {Y spin α : Type*} [AddCommGroup Y]
    [DecidableEq Y] [Fintype Y] [Fintype spin]
    {n : ℕ} {J S : α → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
    [∀ i, LinearOrder (J i × Fin 2 × spin)]
    {S' : Type*} [Fintype S'] [DecidableEq S']
    (e' : Fin n → Y) {r q : ℝ} (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (ev : spin → ℝ) (hev : ∀ σ, ev σ ^ 2 = 1)
    (cl : ∀ i, J i ↪ SlabLabel n Y) (yJ : ∀ i, J i → Fin n → ℤ)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (hL : ∀ i, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) : CubicalCell Y (Fin n) 1))
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (t : α → ℝ) (ht : ∀ i, 0 < t i)
    (x : ∀ i, Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))))
    (hx : ∀ i, x i ∈ localWeylAlgebra 0 q
      (fun m : J i × Fin 2 × spin ↦ vertexEquiv (yJ i m.1)) modeCharge
      (fun σ ↦ linkEquiv (L i σ))) (l : List α)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    {N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    let d := fun m : SlabIndex spin n Y ×ₗ Fin 2 ↦
      Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)
    let N' := fun c : Configuration e' r (0 + 1) ↦ (fockWeight d)ᴴ * N c
    ∃ (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤ C),
      ∀ (β : ∀ i, EuclideanSpace ℝ (S i)) (β' : EuclideanSpace ℝ S')
        (η : Configuration e' r (0 + 1)) (b b' : CubicalCell Y (Fin n) 2 → ℝ),
      let U := fun i ↦ Lp.fourierMultiplierStarAlgHom
        (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin)))
        (const (EuclideanSpace ℝ (S i)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (fockWeight fun m : J i × Fin 2 × spin ↦ Complex.I * (ev m.2.2 : ℂ))))
      let R := fun i (z : Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S i)))) ↦
        sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) hr
        (Fintype.linearCombination ℤ e') (fun σ ↦ linkEquiv (L i σ))
        (revLinkModeEmb (cl i)) q
          (Lp.weyl (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (β i) * z *
            Lp.weyl (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (-β i))
      let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1)
        (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
      let B : H →L[ℂ] H := (l.map fun i ↦ R i (x i)).prod
      let Bcross : H →L[ℂ] H := (l.map fun i ↦ R i (U i * x i * star (U i))).prod
      let heat := fun i ↦ Lp.fourierMultiplierStarAlgHom
        (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin)))
        (Lp.heatSymbol (V := EuclideanSpace ℝ (S i))
          (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (t i) (ht i).le)
      let F : H →L[ℂ] H := (l.map fun i ↦ R i (heat i)).prod
      let T' : H →L[ℂ] H := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
        Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
        (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
          (linkExtension (Fintype.linearCombination ℤ e') s')) (-(2 * Real.pi)⁻¹ • β')
      let P : H →L[ℂ] H := sliceGaugeProjection e' r 0
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin)
      sliceInsertionSandwich (k := 0) hr b b' hN hNC η
          (((F * Bcross * F) ∘L T') ∘L P) =
        sliceInsertionSandwich (k := 0) hr b b' hN' hNC' η
          (((F * B * F) ∘L T') ∘L P) := by
  classical
  intro d N'
  have hd : ∀ m, d m ∈ unitary ℂ := fun m ↦ crossingPhase_mem_unitary hev _
  have hφ (v : Fin n → ℤ) (i : Fin n) :
      Fintype.linearCombination ℤ e' (v + Pi.single i 1) =
        Fintype.linearCombination ℤ e' v + e' i := by simp [map_add]
  have heq (i : α) : d ∘ revLinkModeEmb (cl i) =
      fun m : J i × Fin 2 × spin ↦ Complex.I * (ev m.2.2 : ℂ) := by
    funext m
    simp only [Function.comp_apply, d, revLinkModeEmb, Function.Embedding.coeFn_mk,
      ofLex_toLex, Equiv.apply_symm_apply]
  refine (exists_sliceInsertionSandwich_conj_fockWeight (k := 0)
    (N := N) hr hN hNC d hd).elim fun hN' hex ↦ ?_
  refine hex.elim fun hNC' hsand ↦ ?_
  refine ⟨hN', hNC', fun β β' η b b' ↦ ?_⟩
  intro U R H B Bcross heat F T' P
  let D : H →L[ℂ] H := Lp.fibreMatrix (E := ℂ)
    (μ := (volume : Measure (Configuration e' r (0 + 1)))) (fockWeight d)
  have hD : D ∈ unitary (H →L[ℂ] H) :=
    Lp.fibreMatrix_mem_unitary _ (fockWeight_mem_unitaryGroup hd)
  have hp := list_prod_sliceRealisation_conj_global_fockWeight (k := 0) hr
    (Fintype.linearCombination ℤ e') hφ hrq (fun i σ ↦ linkEquiv (L i σ)) hL
    (fun i ↦ revLinkModeEmb (cl i))
    (fun i m ↦ vertexEquiv (yJ i m.1)) (fun _ ↦ modeCharge) d hd x hx β l
  simp only [heq] at hp
  have hlocal (i : α) : Commute (R i (heat i)) D :=
    sliceRealisation_conj_heat_comp_fibreMatrix (revLinkModeEmb (cl i)) hr hφ (hL i)
      hrq (ht i) (β i) (fockWeight d)
  have hF : Commute F D := Commute.list_prod_left _ D fun A hA ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
    exact hlocal i
  have hT : Commute T' D := twistedOp_sliceElectric_comp_fibreMatrix hr
    (EuclideanSpace.integrable_gaussianKernel
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)) 0).comp_neg _ (fockWeight d)
  have hP : Commute P D := (fibreMatrix_diagonal_comp_sliceGaugeProjection hr
    (fun A ↦ ∏ m ∈ A, d m) (slabCharge spin)).symm
  have halg (A B B' T P D : H →L[ℂ] H) (hD : D ∈ unitary _)
      (hA : Commute A D) (hT : Commute T D) (hP : Commute P D)
      (hB : B' = D * B * star D) :
      A * B' * A * T * P = D * (A * B * A * T * P) * star D := by
    let C := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) ⟨D, hD⟩
    have hC (Z : H →L[ℂ] H) (hZ : Commute Z D) : C Z = Z := by
      change D * Z * star D = Z
      rw [← hZ.eq, mul_assoc, Unitary.mul_star_self_of_mem hD, mul_one]
    calc
      _ = A * (D * B * star D) * A * T * P :=
        congrArg (fun Z ↦ A * Z * A * T * P) hB
      _ = C (A * B * A * T * P) := by
        simp only [map_mul, hC A hA, hC T hT, hC P hP]
        rfl
      _ = _ := rfl
  have hblock := halg F B Bcross T' P D hD hF hT hP hp
  exact (congrArg (sliceInsertionSandwich (k := 0) hr b b' hN hNC η) hblock).trans
    (hsand b b' η (((F * B * F) ∘L T') ∘L P))

/-- The complete electric transfer block passes through one source crossing basis.
Both magnetic factors, all local heat factors, complementary heat and the actual gauge
projection are retained, for every background and ordered family of original operators. -/
theorem exists_sliceInsertionSandwich_slabMatrix_crossing_transfer
    {T Y spin α : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T]
    [DecidableEq Y] [Fintype Y] [Fintype spin] [DecidableEq spin]
    {n : ℕ} {J S : α → Type*} [∀ i, Fintype (J i)] [∀ i, Fintype (S i)]
    [∀ i, LinearOrder (J i × Fin 2 × spin)]
    {S' : Type*} [Fintype S'] [DecidableEq S']
    (τ : T) (e' : Fin n → Y) {r q : ℝ} (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ) (hev : ∀ σ, ev σ ^ 2 = 1)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (cl : ∀ i, J i ↪ SlabLabel n Y) (yJ : ∀ i, J i → Fin n → ℤ)
    (L : ∀ i, S i → (Fin n → ℤ) × Fin n)
    (hL : ∀ i, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ e' (L i σ).1, (L i σ).2) : CubicalCell Y (Fin n) 1))
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (t : α → ℝ) (ht : ∀ i, 0 < t i)
    (x : ∀ i, Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))))
    (hx : ∀ i, x i ∈ localWeylAlgebra 0 q
      (fun m : J i × Fin 2 × spin ↦ vertexEquiv (yJ i m.1)) modeCharge
      (fun σ ↦ linkEquiv (L i σ))) (l : List α)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))] :
    let N := slabMatrix τ e' γ w ρ mass ev bgs
    let d := fun m : SlabIndex spin n Y ×ₗ Fin 2 ↦
      Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)
    let N' := fun c : Configuration e' r (0 + 1) ↦ (fockWeight d)ᴴ * N c
    let hN := measurable_slabMatrix_apply τ e' γ w ρ mass ev bgs
    ∃ (C : ℝ) (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
      (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
      (hNC' : ∀ c i j, ‖N' c i j‖ ≤ C),
      ∀ (β : ∀ i, EuclideanSpace ℝ (S i)) (β' : EuclideanSpace ℝ S')
        (η : Configuration e' r (0 + 1)) (b b' : CubicalCell Y (Fin n) 2 → ℝ),
      let U := fun i ↦ Lp.fourierMultiplierStarAlgHom
        (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin)))
        (const (EuclideanSpace ℝ (S i)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (fockWeight fun m : J i × Fin 2 × spin ↦ Complex.I * (ev m.2.2 : ℂ))))
      let R := fun i (z : Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) 2
          (volume : Measure (EuclideanSpace ℝ (S i)))) ↦
        sliceRealisation (k := 0) e' (SlabIndex spin n Y ×ₗ Fin 2) hr
        (Fintype.linearCombination ℤ e') (fun σ ↦ linkEquiv (L i σ))
        (revLinkModeEmb (cl i)) q
          (Lp.weyl (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (β i) * z *
            Lp.weyl (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (-β i))
      let H := ↥(Lp ℂ 2 (sliceMeasure e' r (0 + 1)
        (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
      let B : H →L[ℂ] H := (l.map fun i ↦ R i (x i)).prod
      let Bcross : H →L[ℂ] H := (l.map fun i ↦ R i (U i * x i * star (U i))).prod
      let heat := fun i ↦ Lp.fourierMultiplierStarAlgHom
        (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin)))
        (Lp.heatSymbol (V := EuclideanSpace ℝ (S i))
          (EuclideanSpace ℂ (Finset (J i × Fin 2 × spin))) (t i) (ht i).le)
      let F : H →L[ℂ] H := (l.map fun i ↦ R i (heat i)).prod
      let T' : H →L[ℂ] H := Lp.twistedOp volume (fun v : EuclideanSpace ℝ S' ↦
        Matrix.gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix S' S' ℝ)) 0 (-v).ofLp)
        (sliceElectric (k := 0 + 1) e' (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
          (linkExtension (Fintype.linearCombination ℤ e') s')) (-(2 * Real.pi)⁻¹ • β')
      let P : H →L[ℂ] H := sliceGaugeProjection e' r 0
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin)
      sliceInsertionSandwich (k := 0) hr b b' hN hNC η
          (((F * Bcross * F) ∘L T') ∘L P) =
        sliceInsertionSandwich (k := 0) hr b b' hN' hNC' η
          (((F * B * F) ∘L T') ∘L P) := by
  intro N d N' hN
  refine (exists_norm_slabMatrix_le (r := r) τ e' γ w ρ mass ev bgs).elim fun C hNC ↦ ?_
  refine ⟨C, hNC, ?_⟩
  exact exists_sliceInsertionSandwich_crossing_transfer (N := N) e' hr hrq ev hev
    cl yJ L hL s' t ht x hx l hN hNC

/-- The transformed source half-slab matrix retains both crossing square roots. Its
boundary phase acts on the upper Berezin monomial and preserves the spatial background. -/
theorem conjTranspose_fockWeight_mul_slabMatrix
    {T Y spin : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T]
    [DecidableEq Y] [Fintype Y] [Fintype spin] [DecidableEq spin] {n : ℕ}
    (τ : T) (e' : Fin n → Y) {r : ℝ}
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ)
    (ρ mass : ℝ) (ev : spin → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (d : SlabIndex spin n Y ×ₗ Fin 2 → ℂ) (c : Configuration e' r (0 + 1)) :
    (fockWeight d)ᴴ * slabMatrix τ e' γ w ρ mass ev bgs c =
      fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) *
        (Matrix.of fun I I' ↦ berezin (Pi.basisFun ℂ (SlabIndex spin n Y ×ₗ Fin 2))
          (((∏ m ∈ I, star (d m)) • upMonomial I) *
            IsNilpotent.exp (gaussianForm
              (spatialBlock τ e' γ w ρ mass (bgs * linkField c))) *
            CliffordAlgebra.reverse (loMonomial I'))) *
        fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ)) := by
  simpa only [conjTranspose_fockWeight, fockWeight_one, conjTranspose_one, mul_one,
    Finset.prod_const_one, star_one, one_smul, Pi.star_apply] using
    fockWeight_mul_slabMatrix_mul_conjTranspose τ e' γ w ρ mass ev bgs
      (star d) (fun _ ↦ 1) c

end AbelianGauge
