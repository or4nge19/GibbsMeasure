/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceRealisationHeatSandwich
public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel
public import GibbsMeasure.Model.AbelianGauge.SliceSourceTransferBasis

/-!
# Normalized electric roots in a magnetic sandwich

Arbitrary bounded measurable magnetic matrices and sector translations preserve the
complete electric root sandwich. The scalar normalization is stated before source sectors
are instantiated, so large source expressions need not drive operator unification.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction
open scoped InnerProductSpace

universe u

namespace AbelianGauge

/-- The full electric root sandwich, gauge commutation and scalar normalization for
arbitrary magnetic data on the original slice carrier. Both roots retain r^(v/2). -/
theorem sqrt_sliceInsertionSandwich_list_prod_sliceRealisation_conj_heat
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)]
    {S' : Type u} [Fintype S'] [DecidableEq S'] {e : Fin n → Y} {r q : ℝ}
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (cl : ∀ j, J j ↪ SlabLabel n Y) (yJ : ∀ j, J j → Fin n → ℤ)
    (hcl : ∀ j z, (cl j z).1 = Fintype.linearCombination ℤ e (yJ j z))
    (L : ∀ j, S j → (Fin n → ℤ) × Fin n)
    (s' : S' → CubicalCell (Fin n → ℤ) (Fin n) 1)
    (hg : Function.Bijective (Sum.elim
      (fun σ : Sigma S ↦ (linkEquiv
        (Fintype.linearCombination ℤ e (L σ.1 σ.2).1, (L σ.1 σ.2).2) :
          CubicalCell Y (Fin n) 1))
      fun σ ↦ ⟨Fintype.linearCombination ℤ e (s' σ).site, (s' σ).dirs⟩))
    {x : ∀ j, Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S j)))}
    (hx : ∀ j, x j ∈ localWeylAlgebra 0 q
      (fun m : J j × Fin 2 × spin ↦ vertexEquiv (yJ j m.1)) modeCharge
      (fun σ ↦ linkEquiv (L j σ)))
    (β : ∀ j, EuclideanSpace ℝ (S j)) (β' : EuclideanSpace ℝ S')
    (l : List α) (hl : l.Perm Finset.univ.toList)
    (t : α → ℝ) (ht : ∀ j, 0 < t j)
    {N : Configuration e r (0 + 1) →
      Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
        (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN)
    (eta : Configuration e r (0 + 1))
    (b b' : CubicalCell Y (Fin n) 2 → ℝ) (z : ℂ) :
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (0 + 1) (Finset (SlabIndex spin n Y ×ₗ Fin 2))))
    letI : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
    letI : Module ℝ (H →L[ℂ] H) :=
      (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
    letI : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
    letI : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
      IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
    let R := fun j z ↦ sliceRealisation (k := 0) e (SlabIndex spin n Y ×ₗ Fin 2) hr
      (Fintype.linearCombination ℤ e) (fun σ ↦ linkEquiv (L j σ)) (revLinkModeEmb (cl j)) q
      (Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (β j) * z *
        Lp.weyl (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (-β j))
    let F := fun (u : α → ℝ) (hu : ∀ j, 0 < u j) ↦ (l.map fun j ↦ R j
      (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
        (Lp.heatSymbol (V := EuclideanSpace ℝ (S j))
          (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin))) (u j) (hu j).le))).prod
    let E := fun v : ℝ ↦ Lp.twistedOp volume (fun w : EuclideanSpace ℝ S' ↦
      Matrix.gaussianKernel (v • 1) 0 (-w).ofLp)
      (sliceElectric (k := 0 + 1) e (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr
        (linkExtension (Fintype.linearCombination ℤ e) s')) (-(2 * Real.pi)⁻¹ • β')
    let B : H →L[ℂ] H := (l.map fun j ↦ R j (x j)).prod
    let P : H →L[ℂ] H := sliceGaugeProjection e r 0
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) hr (slabCharge spin)
    let c : ℂ := ((r ^ Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) : ℂ)
    let d : ℂ := ((r ^ ((Fintype.card (CubicalCell Y (Fin n) 0) : ℝ) / 2) : ℝ) : ℂ)
    let K : H →L[ℂ] H := c • ((F (fun j ↦ 2 * t j)
      (fun j ↦ mul_pos two_pos (ht j)) * E (1 / 2)) ∘L P)
    CFC.sqrt K = d • ((F t ht * E (1 / 4)) ∘L P) ∧ Commute B P ∧
      z • sliceInsertionSandwich (k := 0) hr b b' hN hNC eta
          (CFC.sqrt K * B * CFC.sqrt K) =
        (c * z) • sliceInsertionSandwich (k := 0) hr b b' hN hNC eta
          (((F t ht * B * F t ht) ∘L E (1 / 2)) ∘L P) := by
  intro H R F E B P c d K
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  have hpart := sqrt_list_prod_sliceRealisation_conj_heat_sandwich_quarter
    hr hrq cl yJ hcl L s' hg hx β β' l hl t ht
  have hsand : CFC.sqrt K * B * CFC.sqrt K =
      c • (((F t ht * B * F t ht) ∘L E (1 / 2)) ∘L P) := hpart.2
  have hL (j : α) : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e (L j σ).1, (L j σ).2) :
        CubicalCell Y (Fin n) 1) := by
    intro v w hvw
    have he := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨j, v⟩)
      (a₂ := Sum.inl ⟨j, w⟩) hvw)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hBP : Commute B P := list_prod_sliceRealisation_conj_comp_sliceGaugeProjection
    hr hrq cl yJ hcl L hL hx β l
  refine ⟨hpart.1, hBP, ?_⟩
  have hscalar (Z : H →L[ℂ] H) :
      z • sliceInsertionSandwich (k := 0) hr b b' hN hNC eta (c • Z) =
        (c * z) • sliceInsertionSandwich (k := 0) hr b b' hN hNC eta Z :=
    (congrArg (fun U : H →L[ℂ] H ↦ z • U)
      (sliceInsertionSandwich_smul hr b b' hN hNC eta c Z)).trans
        ((smul_smul z c _).trans (congrArg
          (fun w : ℂ ↦ w • sliceInsertionSandwich (k := 0) hr b b' hN hNC eta Z)
          (mul_comm z c)))
  exact (congrArg (fun Z : H →L[ℂ] H ↦ z •
    sliceInsertionSandwich (k := 0) hr b b' hN hNC eta Z) hsand).trans (hscalar _)

/-- The complete crossing-basis root equations for arbitrary magnetic data.
The product-norm bound is assembled separately from the general realisation bound. -/
theorem exists_sliceInsertionSandwich_sqrt_crossing_transfer_eq
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type u} [Fintype S'] [DecidableEq S']
    {r q : ℝ} [Fact (0 < r)] (e' : Fin n → Y) (hrq : r * q = 2 * Real.pi)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    {ev : spin → ℝ} (hev : ∀ σ, ev σ ^ 2 = 1) (cl : ∀ j, J j ↪ SlabLabel n Y)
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
    (η : Configuration e' r (0 + 1)) (β : CubicalCell Y (Fin n) 1 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ) (z : ℂ) :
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
    let U := fun j ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (const (EuclideanSpace ℝ (S j)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fockWeight fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ))))
    let Bcross : H →L[ℂ] H := (l.map fun j ↦ R j (U j * x j * star (U j))).prod
    CFC.sqrt K = rootVolume • ((F * E) ∘L P) ∧ Commute B P ∧
      (c * z) • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
          (((F * Bcross * F) ∘L T') ∘L P) =
        z • sliceInsertionSandwich (k := 0) Fact.out b b' hN' hNC' η
          (CFC.sqrt K * B * CFC.sqrt K) := by
  have hr : 0 < r := Fact.out
  intro d N'
  let φ := Fintype.linearCombination ℤ e'
  have hL (j : α) : Function.Injective fun σ ↦
      (linkEquiv (φ (L j σ).1, (L j σ).2) : CubicalCell Y (Fin n) 1) := by
    intro v w hvw
    have he := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨j, v⟩)
      (a₂ := Sum.inl ⟨j, w⟩) hvw)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  refine (exists_sliceInsertionSandwich_crossing_transfer (N := N)
    e' hr hrq ev hev cl yJ L hL s' t ht x hx l hN hNC).elim fun hN' hd ↦ ?_
  refine hd.elim fun hNC' hBasis ↦ ?_
  refine ⟨hN', hNC', ?_⟩
  intro φ H R B heat F T' P c rootVolume E K U Bcross
  let : Algebra ℝ (H →L[ℂ] H) := Algebra.restrictScalars ℝ ℂ _
  let : Module ℝ (H →L[ℂ] H) :=
    (Algebra.restrictScalars ℝ ℂ (H →L[ℂ] H)).toModule
  let : IsScalarTower ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.right (R := ℝ) (A := (H →L[ℂ] H))
  let : SMulCommClass ℝ (H →L[ℂ] H) (H →L[ℂ] H) :=
    IsScalarTower.to_smulCommClass (R := ℝ) (A := (H →L[ℂ] H)) (M := (H →L[ℂ] H))
  have hpart := sqrt_sliceInsertionSandwich_list_prod_sliceRealisation_conj_heat
    (e := e') (spin := spin) (J := J) (S := S) (S' := S') (x := x)
    (N := N') (eta := η) (hN := hN') (hNC := hNC')
    (hr := hr) (hrq := hrq) (cl := cl) (yJ := yJ) (hcl := hcl)
    (L := L) (s' := s') (hg := hg) (hx := hx)
    (β := fun j ↦ linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩)
    (β' := linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩)
    (l := l) (hl := hl) (t := t) (ht := ht) (b := b) (b' := b') (z := z)
  obtain ⟨hroot, hBP, hnorm⟩ := hpart
  with_reducible
    change CFC.sqrt K = rootVolume • ((F * E) ∘L P) at hroot
    change Commute B P at hBP
    change z • sliceInsertionSandwich (k := 0) hr b b' hN' hNC' η
        (CFC.sqrt K * B * CFC.sqrt K) =
        (c * z) • sliceInsertionSandwich (k := 0) hr b b' hN' hNC' η
          (((F * B * F) ∘L T') ∘L P) at hnorm
  have hcross := hBasis
    (fun j ↦ linkRead 1 (fun σ ↦ linkEquiv (L j σ)) fun b ↦ β ⟨φ b.site, b.dirs⟩)
    (linkRead 1 s' fun b ↦ β ⟨φ b.site, b.dirs⟩) η b b'
  with_reducible
    change sliceInsertionSandwich (k := 0) hr b b' hN hNC η
        (((F * Bcross * F) ∘L T') ∘L P) =
        sliceInsertionSandwich (k := 0) hr b b' hN' hNC' η
          (((F * B * F) ∘L T') ∘L P) at hcross
  have hscaled := congrArg (fun Z : H →L[ℂ] H ↦ (c * z) • Z) hcross
  have hcombined : (c * z) • sliceInsertionSandwich (k := 0) hr b b' hN hNC η
      (((F * Bcross * F) ∘L T') ∘L P) =
      z • sliceInsertionSandwich (k := 0) hr b b' hN' hNC' η
        (CFC.sqrt K * B * CFC.sqrt K) := by
    with_reducible exact hscaled.trans hnorm.symm
  with_reducible exact ⟨hroot, hBP, hcombined⟩


/-- The crossing-basis conversion and normalized roots for arbitrary magnetic data.
The operator identity is assembled before any local kernel witnesses are introduced. -/
theorem exists_sliceInsertionSandwich_sqrt_crossing_transfer
    {n : ℕ} {Y spin α : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    [Fintype spin] [Fintype α] {J : α → Type*} {S : α → Type u}
    [∀ j, Fintype (J j)] [∀ j, Fintype (S j)]
    [∀ j, LinearOrder (J j × Fin 2 × spin)] {S' : Type u} [Fintype S'] [DecidableEq S']
    {r q : ℝ} [Fact (0 < r)] (e' : Fin n → Y) (hrq : r * q = 2 * Real.pi)
    (l : List α) (hl : l.Perm Finset.univ.toList)
    {ev : spin → ℝ} (hev : ∀ σ, ev σ ^ 2 = 1) (cl : ∀ j, J j ↪ SlabLabel n Y)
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
    (η : Configuration e' r (0 + 1)) (β : CubicalCell Y (Fin n) 1 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex spin n Y ×ₗ Fin 2))]
    (N : Configuration e' r (0 + 1) → Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {CN : ℝ}
    (hNC : ∀ c i j, ‖N c i j‖ ≤ CN) (b b' : CubicalCell Y (Fin n) 2 → ℝ) (z : ℂ) :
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
    let U := fun j ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (J j × Fin 2 × spin)))
      (const (EuclideanSpace ℝ (S j)) (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (fockWeight fun m : J j × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ))))
    let Bcross : H →L[ℂ] H := (l.map fun j ↦ R j (U j * x j * star (U j))).prod
    CFC.sqrt K = rootVolume • ((F * E) ∘L P) ∧ Commute B P ∧
      (c * z) • sliceInsertionSandwich (k := 0) Fact.out b b' hN hNC η
          (((F * Bcross * F) ∘L T') ∘L P) =
        z • sliceInsertionSandwich (k := 0) Fact.out b b' hN' hNC' η
          (CFC.sqrt K * B * CFC.sqrt K) ∧ ‖B‖ ≤ (l.map fun j ↦ ‖x j‖).prod := by
  intro d N'
  have hL (j : α) : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L j σ).1, (L j σ).2) :
        CubicalCell Y (Fin n) 1) := by
    intro v w hvw
    have he := Sum.inl_injective (hg.injective (a₁ := Sum.inl ⟨j, v⟩)
      (a₂ := Sum.inl ⟨j, w⟩) hvw)
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hsnorm (j : α) : Function.Injective fun σ : S j ↦
      (⟨Fintype.linearCombination ℤ e' (linkEquiv (L j σ)).site,
        (linkEquiv (L j σ)).dirs⟩ : CubicalCell Y (Fin n) 1) := hL j
  have hB := norm_list_prod_sliceRealisation_conj_le (e := e') (k := 0) Fact.out
    (Fintype.linearCombination ℤ e') (fun v i ↦ by simp [map_add]) hrq
    (fun j σ ↦ linkEquiv (L j σ)) hsnorm (fun j ↦ revLinkModeEmb (cl j))
    (fun j m ↦ vertexEquiv (yJ j m.1)) (fun _ ↦ modeCharge) x hx
    (fun j ↦ linkRead 1 (fun σ ↦ linkEquiv (L j σ))
      fun b ↦ β ⟨Fintype.linearCombination ℤ e' b.site, b.dirs⟩) l
  refine (exists_sliceInsertionSandwich_sqrt_crossing_transfer_eq
    (N := N) (η := η) (e' := e') (hrq := hrq) (l := l) (hl := hl) (hev := hev)
    (cl := cl) (yJ := yJ) (hcl := hcl) (L := L) (s' := s') (hg := hg)
    (t := t) (ht := ht) (x := x) (hx := hx) (β := β) (hN := hN) (hNC := hNC)
    (b := b) (b' := b') (z := z)).elim fun hN' hd ↦ ?_
  refine hd.elim fun hNC' hEquations ↦ ?_
  refine ⟨hN', hNC', ?_⟩
  obtain ⟨hroot, hBP, hcombined⟩ := hEquations
  with_reducible exact ⟨hroot, hBP, hcombined, hB⟩

end AbelianGauge
